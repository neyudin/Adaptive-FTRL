// layered.cpp -- one learner in a layered game of H stages (forced moves included).
//
//   layered <game> <H> <method> <T> <seed> [key=value ...]
//
// games
//   comb      continue-or-exit: exiting at any stage costs `loss` at stage H (deterministic)
//   rootrep   two arms at stage 1, one Bernoulli draw paid at every stage
//   rootterm  two arms at stage 1, one Bernoulli draw paid at stage H only
//   late      H-1 forced moves, then H+1 arms, Bernoulli payoff at stage H
//   pool      two arms, then one of `signals` private signals and a forced move (H = 2)
// methods
//   da        depth-adaptive FTRL, all stages
//   daterm    depth-adaptive FTRL on the terminal stage only (terminal payoff)
//   adaptive  Adaptive FTRL (Fiegel et al., 2023), ixomd (Kozuno et al., 2021),
//   balanced  Balanced FTRL (known tree)
// keys: delta, eps, loss, signals, pooled, eta_mult, gamma_mult (multipliers of the prescribed rate and
//       exploration offset), kappa, beta, rho, unit_prior, tol, per_decade,
//       audit (1: print the quantities of the regret analysis for DA-FTRL; see verification/numeric)
#include <chrono>
#include <cstring>
#include <map>
#include "learners.hpp"

struct Env {
  PlayerTree T; int H = 1;
  std::vector<std::pair<int, double>> gapCoef; double gapConst = 0;  // gap = const + sum coef * qbar(s)
  std::vector<double> reachProb, bestPlan;  // per sequence: reach p(e) and the optimal pure plan (for audit=1)
  void initAudit() { reachProb.assign(T.nS, 1.0); bestPlan.assign(T.nS, 0.0); bestPlan[0] = 1.0; }
  virtual ~Env() {}
  virtual void begin(Rng&) {}
  virtual int first(Rng& r) = 0;
  // plays action a at information set x of stage h (0-based); returns the next
  // information set (-1 after the last stage) and writes the stage loss
  virtual int next(int h, int x, int a, Rng& r, double& loss) = 0;
  int addSet(int nA, int parSeq) {
    int x = T.nI++;
    T.nAct.push_back(nA); T.seq0.push_back(T.nS); T.par.push_back(parSeq);
    int d = parSeq == 0 ? 1 : T.depth[T.seqInfo[parSeq]] + 1;
    T.depth.push_back(d); T.maxDepth = std::max(T.maxDepth, d); T.maxAct = std::max(T.maxAct, nA);
    T.kids[parSeq].push_back(x);
    for (int k = 0; k < nA; k++) { T.seqInfo.push_back(x); T.kids.emplace_back(); }
    T.nS += nA;
    return x;
  }
};
// ---- continue-or-exit ("comb") game
struct Comb : Env {
  double lossExit; std::vector<int> dec; std::vector<std::vector<int>> forced;  // forced[j][h]
  int exitedAt = -1;
  Comb(int H_, double lossExit_) : lossExit(lossExit_) {
    H = H_; dec.assign(H, -1); forced.assign(H, std::vector<int>(H, -1));
    for (int h = 0; h < H; h++) {
      dec[h] = addSet(2, h == 0 ? 0 : T.seq0[dec[h - 1]]);            // action 0 continues, 1 exits
      for (int j = 0; j < h; j++)
        forced[j][h] = addSet(1, j == h - 1 ? T.seq0[dec[j]] + 1 : T.seq0[forced[j][h - 1]]);
    }
    gapConst = lossExit; gapCoef.push_back({T.seq0[dec[H - 1]], -lossExit});
    initAudit();
    for (int h = 0; h < H; h++) bestPlan[T.seq0[dec[h]]] = 1.0;   // always continue
  }
  void begin(Rng&) override { exitedAt = -1; }
  int first(Rng&) override { return dec[0]; }
  int next(int h, int x, int a, Rng&, double& loss) override {
    (void)x;
    if (exitedAt < 0 && a == 1) exitedAt = h;
    loss = (h == H - 1 && exitedAt >= 0) ? lossExit : 0.0;
    if (h == H - 1) return -1;
    return exitedAt < 0 ? dec[h + 1] : forced[exitedAt][h + 1];
  }
};
// ---- one decision among K arms at stage h0, forced moves elsewhere
struct OneChoice : Env {
  int h0, K, best; double meanBest, meanRest; int paidFrom;  // the draw is paid at stages >= paidFrom
  std::vector<int> pre; std::vector<std::vector<int>> post; int arm = -1; double outcome = 0;
  OneChoice(int H_, int h0_, int K_, int paidFrom_, double eps, uint64_t seed) : h0(h0_), K(K_), paidFrom(paidFrom_) {
    H = H_;
    int d = H - paidFrom;                         // number of stages paying the draw
    meanRest = 0.5; meanBest = 0.5 + 4.0 * eps / d;
    Rng r(seed * 7919ULL + 13); best = (int)(r.uni() * K);
    pre.assign(h0 + 1, -1);
    for (int h = 0; h <= h0; h++) pre[h] = addSet(h == h0 ? K : 1, h == 0 ? 0 : T.seq0[pre[h - 1]]);
    post.assign(K, std::vector<int>(H, -1));
    for (int h = h0 + 1; h < H; h++)
      for (int k = 0; k < K; k++) post[k][h] = addSet(1, h == h0 + 1 ? T.seq0[pre[h0]] + k : T.seq0[post[k][h - 1]]);
    gapConst = 4.0 * eps; gapCoef.push_back({T.seq0[pre[h0]] + best, -4.0 * eps});
    initAudit();
    for (int h = 0; h < h0; h++) bestPlan[T.seq0[pre[h]]] = 1.0;
    bestPlan[T.seq0[pre[h0]] + best] = 1.0;
    for (int h = h0 + 1; h < H; h++) bestPlan[T.seq0[post[best][h]]] = 1.0;
  }
  int first(Rng&) override { arm = -1; return pre[0]; }
  int next(int h, int x, int a, Rng& r, double& loss) override {
    (void)x;
    if (h == h0) { arm = a; outcome = r.uni() < (a == best ? meanBest : meanRest) ? 1.0 : 0.0; }
    loss = (h >= paidFrom && arm >= 0) ? 1.0 - outcome : 0.0;
    if (h == H - 1) return -1;
    return h < h0 ? pre[h + 1] : post[arm][h + 1];
  }
};
// ---- two arms, a private signal, a forced move
struct Pool : Env {
  int m; int root; std::vector<std::vector<int>> leaf; int arm = 0;
  explicit Pool(int signals) : m(signals) {
    H = 2; root = addSet(2, 0); leaf.assign(2, std::vector<int>(m));
    for (int k = 0; k < 2; k++) for (int j = 0; j < m; j++) leaf[k][j] = addSet(1, T.seq0[root] + k);
    gapConst = 0; gapCoef.push_back({T.seq0[root] + 1, 0.25});
    initAudit();
    bestPlan[T.seq0[root]] = 1.0;
    for (int k = 0; k < 2; k++) for (int j = 0; j < m; j++) {
      reachProb[T.seq0[leaf[k][j]]] = 1.0 / m;
      if (k == 0) bestPlan[T.seq0[leaf[k][j]]] = 1.0;   // a forced move repeats the mass of its arm
    }
  }
  int first(Rng&) override { return root; }
  int next(int h, int x, int a, Rng& r, double& loss) override {
    (void)x;
    if (h == 0) { arm = a; loss = 0; int j = (int)(r.uni() * m); if (j >= m) j = m - 1; return leaf[a][j]; }
    loss = r.uni() < (arm == 0 ? 0.375 : 0.625) ? 1.0 : 0.0;
    return -1;
  }
};

static double getd(std::map<std::string, double>& kv, const char* k, double def) {
  auto it = kv.find(k); return it == kv.end() ? def : it->second;
}
int main(int argc, char** argv) {
  if (argc < 6) { std::fprintf(stderr, "usage: layered game H method T seed [key=value ...]\n"); return 1; }
  std::string gname = argv[1], method = argv[3];
  int H = std::atoi(argv[2]); long Tb = std::atol(argv[4]); uint64_t seed = std::strtoull(argv[5], nullptr, 10);
  std::map<std::string, double> kv;
  for (int i = 6; i < argc; i++) {
    char* eq = std::strchr(argv[i], '=');
    if (!eq) { std::fprintf(stderr, "bad option %s\n", argv[i]); return 1; }
    kv[std::string(argv[i], eq - argv[i])] = std::atof(eq + 1);
  }
  double delta = getd(kv, "delta", 0.05), eps = getd(kv, "eps", 1.0 / 16);
  double etaMult = getd(kv, "eta_mult", 1.0), gammaMult = getd(kv, "gamma_mult", 1.0);
  int perDecade = (int)getd(kv, "per_decade", 4);
  Env* env = nullptr;
  if (gname == "comb") env = new Comb(H, getd(kv, "loss", 0.5));
  else if (gname == "rootrep") env = new OneChoice(H, 0, 2, 0, eps, seed);
  else if (gname == "rootterm") env = new OneChoice(H, 0, 2, H - 1, eps, seed);
  else if (gname == "late") env = new OneChoice(H, H - 1, H + 1, H - 1, eps, seed);
  else if (gname == "pool") { env = new Pool((int)getd(kv, "signals", 4)); H = 2; }
  else { std::fprintf(stderr, "unknown game %s\n", gname.c_str()); return 1; }
  const PlayerTree* t = &env->T;
  Learner* L = nullptr; DAFTRL* audited = nullptr;
  if (method == "da" || method == "daterm") {
    DAParams par; par.T = Tb; par.delta = delta;
    par.kappa = getd(kv, "kappa", 1.0); par.beta = getd(kv, "beta", -1.0);
    par.rho = getd(kv, "rho", 1.0) * etaMult; par.omega = gammaMult;   // The offset uses the scaled rate.
    par.shift = getd(kv, "shift", -1.0); par.tol = getd(kv, "tol", 1e-7); par.unitPrior = (int)getd(kv, "unit_prior", 0);
    DAFTRL* da = new DAFTRL(t, par, method == "da", getd(kv, "pooled", 1) != 0);
    if (getd(kv, "audit", 0) != 0) { da->enableAudit(env->reachProb, &env->bestPlan); audited = da; }
    L = da;
  } else if (method == "adaptive") L = AdaptiveFTRL::prescribed(t, Tb, delta, etaMult, gammaMult);
  else if (method == "ixomd") L = IXOMD::prescribed(t, Tb, delta, etaMult, gammaMult);
  else if (method == "balanced") L = BalancedFTRL::prescribed(t, Tb, delta, etaMult, gammaMult, getd(kv, "tol", 1e-7));
  else { std::fprintf(stderr, "unknown method %s\n", method.c_str()); return 1; }

  Rng envRng(seed * 2654435761ULL + 11), actRng(seed * 40503ULL + 7919);
  std::vector<int> xs(H), as(H); std::vector<double> reach(H), losses(H), buf(std::max(1, t->maxAct));
  std::vector<long> cps;
  for (int k = 0;; k++) {
    long c = (long)std::llround(std::pow(10.0, (double)k / perDecade));
    if (c >= Tb) break;
    if (cps.empty() || c > cps.back()) cps.push_back(c);
  }
  cps.push_back(Tb);
  size_t ci = 0; double acc = 0, sec = 0;
  if (getd(kv, "header", 0) != 0)
    std::printf("game,H,method,T,seed,t,gap,train_sec,residual,solver_steps,sequences,eta_mult,gamma_mult,kappa,rho,pooled,unit_prior,signals,eps\n");
  for (long ep = 1; ep <= Tb; ep++) {
    double g = env->gapConst;
    for (auto& pc : env->gapCoef) g += pc.second * L->mass(pc.first);
    acc += g;
    auto t0 = std::chrono::steady_clock::now();
    env->begin(envRng);
    int x = env->first(envRng); double rp = 1; int len = 0;
    for (int h = 0; h < H; h++) {
      int n = t->nAct[x], pick = n - 1;
      if (n > 1) {
        L->policy(x, buf.data());
        double u = actRng.uni(), cum = 0;
        for (int k = 0; k < n; k++) { cum += buf[k]; if (u < cum) { pick = k; break; } }
        while (buf[pick] <= 0 && pick > 0) pick--;
        rp *= buf[pick];
      } else pick = 0;
      xs[len] = x; as[len] = pick; reach[len] = rp;
      x = env->next(h, x, pick, envRng, losses[len]); len++;
    }
    L->update(xs.data(), as.data(), reach.data(), losses.data(), len);
    sec += std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (ep == cps[ci]) {
      std::printf("%s,%d,%s,%ld,%llu,%ld,%.10g,%.6g,%.3g,%ld,%d,%g,%g,%g,%g,%d,%d,%d,%g\n", gname.c_str(), H, method.c_str(), Tb,
                  (unsigned long long)seed, ep, acc / ep, sec, L->residual(), L->solverSteps(), t->nS - 1, etaMult, gammaMult,
                  getd(kv, "kappa", 1.0), getd(kv, "rho", 1.0), (int)getd(kv, "pooled", 1), (int)getd(kv, "unit_prior", 0),
                  (int)getd(kv, "signals", gname == "pool" ? 4 : 0), eps);
      std::fflush(stdout); ci++;
    }
  }
  if (audited) {
    // Quantities of Appendix B on this run. On the event of Lemma 8, count_margin <= 0.
    // Lemma 9 states est_regret <= stability + penalty (up to the solver residuals).
    const LabelCore& C = audited->C;
    double I = C.I, kap = C.kappa, c = C.c, bound = 0;
    double Lc = std::log(1.0 + 1.0 / c);
    // As in the strategic-stage corollary, count only the suffix starting
    // at the first menu with a genuine choice. The audit knows the tree.
    int firstChoice = t->maxDepth + 1;
    for (int x = 0; x < t->nI; ++x)
      if (t->nAct[x] >= 2) firstChoice = std::min(firstChoice, t->depth[x]);
    for (int k = 0; k < C.par.classes; ++k) {
      int V = C.V[k];
      if (V == 0 || (audited->stagewise ? k + 1 : t->maxDepth) < firstChoice) continue;
      double LV = std::log(4.5 + 3.5 * V);
      double C1 = (2 * (1 + c) + 2 * std::sqrt(2.0)) * Lc + (1 + 3 * std::sqrt(2.0) * kap) * LV + std::sqrt(3 * std::sqrt(2.0) * I * LV)
                  + (2 + (2 + 2 * std::sqrt(2.0)) * I) / kap + std::sqrt(I / 2) + 2 + 3 * std::sqrt(2.0);
      double C2 = 4 * std::sqrt(2.0) * (1 + I) / kap * (Lc + 1) + 14 * std::sqrt(2.0) / 9 * I * Lc + 4 * std::sqrt(2.0) * I * (1 + I) / (kap * kap);
      bound += C1 * std::sqrt((double)Tb * V) + C2 * V;
    }
    std::printf("audit,%s,%d,%s,%ld,%llu,regret=%.6g,bound=%.6g,est_regret=%.6g,stability=%.6g,penalty=%.6g,count_margin=%.6g,min_offset_over_shift=%.6g,max_residual=%.3g\n",
                gname.c_str(), H, method.c_str(), Tb, (unsigned long long)seed, acc, bound, C.audEst, C.audStab, C.audPen,
                C.audCount, C.audOffset, L->residual());
  }
  return 0;
}
