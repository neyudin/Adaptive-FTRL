// selfplay.cpp -- self-play with bandit feedback on an extensive-form game.
//
//   selfplay <game> <method> <T> <seed> [key=value ...]
//
// games:    kuhn, leduc, liars<sides>
// methods:  da (depth-adaptive FTRL, terminal payoff), adaptive, ixomd, balanced
// keys:     delta, eta_mult, gamma_mult, kappa, beta, rho, shift, tol, unit_prior, per_decade, header
//           eta_mult and gamma_mult multiply the prescribed learning rate and the prescribed
//           exploration offset of a method (for DA-FTRL: all rates eta_t(e) and all offsets g_t(e))
//
// Both players run the same rule and see only their own trajectories. The
// program prints the Nash gap of the average plans at log-spaced checkpoints.
#include <chrono>
#include <cstring>
#include <map>
#include "learners.hpp"

static double getd(std::map<std::string, double>& kv, const char* k, double def) {
  auto it = kv.find(k); return it == kv.end() ? def : it->second;
}
int main(int argc, char** argv) {
  if (argc < 5) { std::fprintf(stderr, "usage: selfplay game method T seed [key=value ...]\n"); return 1; }
  std::string gname = argv[1], method = argv[2];
  long Tb = std::atol(argv[3]); uint64_t seed = std::strtoull(argv[4], nullptr, 10);
  std::map<std::string, double> kv;
  for (int i = 5; i < argc; i++) {
    char* eq = std::strchr(argv[i], '=');
    if (!eq) { std::fprintf(stderr, "bad option %s\n", argv[i]); return 1; }
    kv[std::string(argv[i], eq - argv[i])] = std::atof(eq + 1);
  }
  double delta = getd(kv, "delta", 0.05);
  double etaMult = getd(kv, "eta_mult", 1.0), gammaMult = getd(kv, "gamma_mult", 1.0);
  int perDecade = (int)getd(kv, "per_decade", 4);
  bool header = getd(kv, "header", 0) != 0;

  Game g = makeGame(gname);
  Learner* L[2];
  for (int p = 0; p < 2; p++) {
    const PlayerTree* t = &g.P[p];
    if (method == "da") {
      DAParams par; par.T = Tb; par.delta = delta;
      par.kappa = getd(kv, "kappa", 1.0); par.beta = getd(kv, "beta", -1.0);
      par.rho = getd(kv, "rho", 1.0) * etaMult; par.omega = gammaMult;   // The offset uses the scaled rate.
      par.shift = getd(kv, "shift", -1.0); par.tol = getd(kv, "tol", 1e-7);
      par.unitPrior = (int)getd(kv, "unit_prior", 0);
      L[p] = new DAFTRL(t, par);
    } else if (method == "adaptive") L[p] = AdaptiveFTRL::prescribed(t, Tb, delta, etaMult, gammaMult);
    else if (method == "ixomd") L[p] = IXOMD::prescribed(t, Tb, delta, etaMult, gammaMult);
    else if (method == "balanced") L[p] = BalancedFTRL::prescribed(t, Tb, delta, etaMult, gammaMult, getd(kv, "tol", 1e-7));
    else { std::fprintf(stderr, "unknown method %s\n", method.c_str()); return 1; }
  }
  // independent random streams: chance moves, action draws
  Rng chanceRng(seed * 2654435761ULL + 11), actRng(seed * 40503ULL + 7919);
  std::vector<double> acc[2], tmp[2], avg[2];
  for (int p = 0; p < 2; p++) acc[p].assign(g.P[p].nS, 0.0);
  int maxLen = std::max(g.P[0].maxDepth, g.P[1].maxDepth) + 1;
  std::vector<int> xs[2], as[2]; std::vector<double> reach[2], losses[2];
  for (int p = 0; p < 2; p++) { xs[p].resize(maxLen); as[p].resize(maxLen); reach[p].resize(maxLen); losses[p].resize(maxLen); }
  std::vector<double> buf(std::max(g.P[0].maxAct, g.P[1].maxAct));

  // checkpoints
  std::vector<long> cps;
  for (int k = 0;; k++) {
    long t = (long)std::llround(std::pow(10.0, (double)k / perDecade));
    if (t >= Tb) break;
    if (cps.empty() || t > cps.back()) cps.push_back(t);
  }
  cps.push_back(Tb);
  size_t ci = 0;
  if (header) std::printf("game,method,T,seed,t,gap,gap_util,train_sec,residual,solver_steps,eta_mult,gamma_mult,kappa,rho\n");
  double trainSec = 0;
  for (long t = 1; t <= Tb; t++) {
    for (int p = 0; p < 2; p++) {
      L[p]->plan(tmp[p]);
      double* A = acc[p].data(); const double* Q = tmp[p].data(); int nS = g.P[p].nS;
      for (int s = 0; s < nS; s++) A[s] += Q[s];
    }
    auto t0 = std::chrono::steady_clock::now();
    int node = 0, len[2] = {0, 0}; double rp[2] = {1, 1};
    while (g.kind[node] != 3) {
      int b = g.cbeg[node], n = g.ccnt[node], pick = n - 1;
      if (g.kind[node] == 0) {
        double u = chanceRng.uni(), cum = 0;
        for (int k = 0; k < n; k++) { cum += g.cprob[b + k]; if (u < cum) { pick = k; break; } }
      } else {
        int p = g.kind[node] - 1, x = g.iset[node];
        L[p]->policy(x, buf.data());
        double u = actRng.uni(), cum = 0;
        for (int k = 0; k < n; k++) { cum += buf[k]; if (u < cum) { pick = k; break; } }
        while (buf[pick] <= 0 && pick > 0) pick--;  // guard against round-off at the last action
        rp[p] *= buf[pick];
        xs[p][len[p]] = x; as[p][len[p]] = pick; reach[p][len[p]] = rp[p]; losses[p][len[p]] = 0; len[p]++;
      }
      node = g.childList[b + pick];
    }
    double u01 = g.pay[node];
    if (len[0] > 0) losses[0][len[0] - 1] = 1.0 - u01;
    if (len[1] > 0) losses[1][len[1] - 1] = u01;
    for (int p = 0; p < 2; p++) L[p]->update(xs[p].data(), as[p].data(), reach[p].data(), losses[p].data(), len[p]);
    trainSec += std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (t == cps[ci]) {
      for (int p = 0; p < 2; p++) { avg[p] = acc[p]; for (double& v : avg[p]) v /= (double)t; }
      double gap = nashGap(g, avg[0], avg[1]);
      std::printf("%s,%s,%ld,%llu,%ld,%.10g,%.10g,%.6g,%.3g,%ld,%g,%g,%g,%g\n", gname.c_str(), method.c_str(), Tb,
                  (unsigned long long)seed, t, gap, gap * (g.utilHi - g.utilLo), trainSec,
                  std::max(L[0]->residual(), L[1]->residual()), L[0]->solverSteps() + L[1]->solverSteps(),
                  etaMult, gammaMult, getd(kv, "kappa", 1.0), getd(kv, "rho", 1.0));
      std::fflush(stdout);
      ci++;
    }
  }
  return 0;
}
