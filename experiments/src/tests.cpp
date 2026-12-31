// tests.cpp -- sanity checks for the game builders, the best-response evaluator
// and the tree solver. A failed check gives a nonzero exit status.
#include "learners.hpp"

static int failures = 0;
static void check(bool ok, const char* what) {
  std::printf("%s  %s\n", ok ? "ok  " : "FAIL", what);
  if (!ok) failures++;
}
// Vanilla counterfactual regret minimization on the full tree; used only to
// validate game values against published numbers.
struct CFR {
  const Game& g; std::vector<double> reg[2], str[2], cur[2];
  explicit CFR(const Game& game) : g(game) {
    for (int p = 0; p < 2; p++) { reg[p].assign(g.P[p].nS, 0); str[p].assign(g.P[p].nS, 0); cur[p].assign(g.P[p].nS, 0); }
  }
  void strategy(int p) {
    const PlayerTree& T = g.P[p];
    for (int x = 0; x < T.nI; x++) {
      double tot = 0; for (int a = 0; a < T.nAct[x]; a++) tot += std::max(0.0, reg[p][T.seq0[x] + a]);
      for (int a = 0; a < T.nAct[x]; a++)
        cur[p][T.seq0[x] + a] = tot > 0 ? std::max(0.0, reg[p][T.seq0[x] + a]) / tot : 1.0 / T.nAct[x];
    }
  }
  double walk(int node, double r0, double r1, double rc) {
    if (g.kind[node] == 3) return g.pay[node];
    int b = g.cbeg[node], n = g.ccnt[node];
    if (g.kind[node] == 0) {
      double v = 0; for (int k = 0; k < n; k++) v += g.cprob[b + k] * walk(g.childList[b + k], r0, r1, rc * g.cprob[b + k]);
      return v;
    }
    int p = g.kind[node] - 1, x = g.iset[node], s0 = g.P[p].seq0[x];
    std::vector<double> u(n); double v = 0;
    for (int k = 0; k < n; k++) {
      double pk = cur[p][s0 + k];
      u[k] = walk(g.childList[b + k], p == 0 ? r0 * pk : r0, p == 1 ? r1 * pk : r1, rc);
      v += pk * u[k];
    }
    double opp = (p == 0 ? r1 : r0) * rc, own = p == 0 ? r0 : r1, sign = p == 0 ? 1.0 : -1.0;
    for (int k = 0; k < n; k++) { reg[p][s0 + k] += opp * sign * (u[k] - v); str[p][s0 + k] += own * cur[p][s0 + k]; }
    return v;
  }
  std::vector<double> average(int p) {
    const PlayerTree& T = g.P[p]; std::vector<double> q(T.nS, 0.0); q[0] = 1;
    for (int x = 0; x < T.nI; x++) {
      double tot = 0; for (int a = 0; a < T.nAct[x]; a++) tot += str[p][T.seq0[x] + a];
      for (int a = 0; a < T.nAct[x]; a++)
        q[T.seq0[x] + a] = q[T.par[x]] * (tot > 0 ? str[p][T.seq0[x] + a] / tot : 1.0 / T.nAct[x]);
    }
    return q;
  }
};
// Linear minimization by reverse order of creation, independently of the
// solver's recorded child lists and component cache.
static double linearMinimum(const PlayerTree& T, const std::vector<double>& cost) {
  std::vector<double> val(T.nS);
  for (int s = 0; s < T.nS; s++) val[s] = cost[s];
  for (int x = T.nI - 1; x >= 0; --x) {
    double best = val[T.seq0[x]];
    for (int a = 1; a < T.nAct[x]; a++) best = std::min(best, val[T.seq0[x] + a]);
    val[T.par[x]] += best;
  }
  return val[0] - cost[0];
}
// At any profile the two best responses give lower and upper bounds on
// the value. Convert both back to chips before comparing to a reference.
static bool bracketsValue(const Game& g, const std::vector<double>& x,
                          const std::vector<double>& y, double reference) {
  double scale = g.utilHi - g.utilLo;
  double lo = g.utilLo + scale * bestResponse(g, 1, x);
  double hi = g.utilLo + scale * bestResponse(g, 0, y);
  std::printf("      best-response interval [%.8f, %.8f] chips\n", lo, hi);
  return lo <= reference + 1e-9 && reference <= hi + 1e-9;
}

// Optional argument: number of CFR iterations for the value of Leduc poker (default 3000).
int main(int argc, char** argv) {
  int leducIters = argc > 1 ? std::atoi(argv[1]) : 3000;
  if (argc > 2 || leducIters <= 0) {
    std::fprintf(stderr, "Usage: tests [positive Leduc iteration count]\n");
    return 2;
  }
  {
    // One curved action and two flat actions whose costs are within the
    // solver's tie tolerance. They share their new masses, not their steps.
    Game g;
    g.infoset(0, "prices", 3, 0);
    TreeSolver solver;
    solver.init(&g.P[0], 1e-3);
    solver.bq = {0.2, 0.3, 0.5};
    solver.bh = {0., 0., 1.};
    solver.bmu = {0., 8e-13, 2.};
    double price, curvature;
    solver.waterfill(3, 0., true, price, curvature);
    const auto& d = solver.bd;
    double each = (0.5 + solver.shrink * (0.5 + solver.c)) / 2;
    check(price == 0 && curvature == 0 && std::abs(d[0] + 0.2 - each) < 1e-14 &&
          std::abs(d[1] + 0.3 - each) < 1e-14 && std::abs(d[0] + d[1] + d[2]) < 1e-14,
          "Water filling: equal new masses and conserved flow at a near tie");
    solver.bh = {0., 0., 0.};
    solver.bmu = {1., 0., 1.};
    solver.waterfill(3, -0.4, true, price, curvature);
    check(std::abs(d[0] + 0.2) < 1e-14 && std::abs(d[1] - 0.3) < 1e-14 &&
          std::abs(d[2] + 0.5) < 1e-14, "Water filling: flat menu with decreasing mass");
  }
  for (bool first : {false, true}) {
    // Chance can expose a forced menu or a choice at the very same depth.
    Game g;
    int forced = g.infoset(0, "forced", 1, 0), choice = g.infoset(0, "choice", 2, 0);
    DAParams p;
    p.T = 10;
    DAFTRL da(&g.P[0], p, true, true);
    auto play = [&](int x) {
      int a = 0;
      double reach = 1., loss = 0.5;
      da.update(&x, &a, &reach, &loss, 1);
    };
    play(first ? forced : choice);
    play(first ? choice : forced);
    play(forced);
    check(da.C.V[0] == 2 && da.C.seenIn[0].size() == 1 && da.C.rank.at(0) == (first ? 2 : 1),
          "Pooled FTRL: count the constant label once in either order");
    check(std::abs(da.C.lam[0] - da.C.weight(0, std::sqrt(3.0 / p.T))) < 1e-14
          && da.S.a[0] == 0 && da.S.w[0] == 0,
          "Pooled FTRL: mixed stages use the updated scale without a constant cost");
  }
  {
    Game g = kuhn::make();
    check(g.P[0].nI == 6 && g.P[1].nI == 6, "Kuhn: 6 information sets per player");
    check(g.P[0].totalActions() == 12 && g.P[1].totalActions() == 12, "Kuhn: 12 actions per player");
    auto u0 = uniformPlan(g.P[0]), u1 = uniformPlan(g.P[1]);
    double gap = nashGap(g, u0, u1);
    std::printf("      uniform gap %.12f (11/48 = %.12f)\n", gap, 11.0 / 48);
    check(std::fabs(gap - 11.0 / 48) < 1e-12, "Kuhn: uniform play has normalized gap 11/48");
    // Two equal log penalties of 2500 leave a binary menu uniform. In
    // ordinary arithmetic both weights would underflow to zero.
    IXOMD extreme(&g.P[0], 1.0, 0.0002);
    int x = 0, a = 0;
    double reach = 0.0002, loss = 1;
    extreme.update(&x, &a, &reach, &loss, 1);
    a = 1;
    extreme.update(&x, &a, &reach, &loss, 1);
    double pi[2];
    extreme.policy(x, pi);
    check(std::abs(pi[0] - 0.5) < 1e-12 && std::abs(pi[1] - 0.5) < 1e-12,
          "IXOMD: a menu recovers after two extreme updates");
    CFR cfr(g);
    for (int it = 0; it < 20000; it++) { cfr.strategy(0); cfr.strategy(1); cfr.walk(0, 1, 1, 1); }
    auto a0 = cfr.average(0), a1 = cfr.average(1);
    double v = expectedPayoff(g, a0, a1) * 4 - 2;
    std::printf("      CFR value %.5f chips (-1/18 = %.5f), gap %.2e\n", v, -1.0 / 18, nashGap(g, a0, a1));
    check(std::fabs(v + 1.0 / 18) < 2e-3, "Kuhn: game value -1/18 chips");
    check(bracketsValue(g, a0, a1, -1.0 / 18), "Kuhn: best responses bracket -1/18");
  }
  {
    Game g = leduc::make();
    std::printf("      Leduc: %d/%d information sets, %d/%d actions, %zu terminal histories, %zu nodes\n",
                g.P[0].nI, g.P[1].nI, g.P[0].totalActions(), g.P[1].totalActions(), g.terms.size(), g.kind.size());
    check(g.P[0].nI == 468 && g.P[1].nI == 468, "Leduc: 468 information sets per player");
    check(g.P[0].totalActions() == 1092 && g.P[1].totalActions() == 1092, "Leduc: 1092 actions per player");
    CFR cfr(g);
    for (int it = 0; it < leducIters; it++) { cfr.strategy(0); cfr.strategy(1); cfr.walk(0, 1, 1, 1); }
    auto a0 = cfr.average(0), a1 = cfr.average(1);
    double v = expectedPayoff(g, a0, a1) * 26 - 13, gp = nashGap(g, a0, a1) * 26;
    std::printf("      CFR value %.4f chips after %d iterations (OpenSpiel sequence-form value -0.0856), gap %.4f chips\n", v, leducIters, gp);
    check(std::fabs(v + 0.0856) < 0.01, "Leduc: game value close to -0.0856 chips");
    check(bracketsValue(g, a0, a1, -0.085606424078), "Leduc: best responses bracket the OpenSpiel value");
  }
  {
    Game small = liars::make(4);
    check(small.P[0].nI == 512 && small.P[1].nI == 512 &&
          small.P[0].totalActions() == 1020 && small.P[1].totalActions() == 1020,
          "Four-sided Liar's dice: 512 information sets and 1020 actions per player");
    Game g = liars::make(6);
    std::printf("      Liar's dice (6 sides): %d/%d information sets, %d/%d actions\n",
                g.P[0].nI, g.P[1].nI, g.P[0].totalActions(), g.P[1].totalActions());
    check(g.P[0].totalActions() == 24570 && g.P[1].totalActions() == 24570,
          "Six-sided Liar's dice: 24570 actions per player (Fiegel et al., 2023)");
  }
  {
    // Tree solver: optimality certificate versus an independent linear minimization,
    // and agreement between cold and warm starts on random instances.
    Game g = leduc::make(); const PlayerTree& T = g.P[0];
    Rng rng(123); double worst = 0, worstDiff = 0, worstFlow = 0, discrepancy = 0;
    bool valid = true;
    for (int rep = 0; rep < 20; rep++) {
      TreeSolver S; S.init(&T, rep % 2 ? 1e-3 : 1e-6);
      for (int x = 0; x < T.nI; x++) if (rng.uni() < 0.7 && (T.par[x] == 0 || S.disc[T.seqInfo[T.par[x]]])) S.discover(x);
      for (const auto& ord : S.order) for (int x : ord) for (int k = 0; k < T.nAct[x]; k++) if (rng.uni() < 0.8) {
        int s = T.seq0[x] + k; S.w[s] = 0.5 + 50 * rng.uni(); S.a[s] = 40 * rng.uni() - 10;
      }
      double gap = S.solve(1e-10, 500);
      // independent certificate
      std::vector<double> grad(T.nS, 0.0); double gq = 0;
      for (int s = 1; s < T.nS; s++) if (S.w[s] > 0 && S.disc[T.seqInfo[s]]) { grad[s] = S.a[s] + S.w[s] * std::log(S.q[s] + S.c); gq += grad[s] * S.q[s]; }
      double indep = gq - linearMinimum(T, grad);
      valid &= std::isfinite(gap) && std::isfinite(indep) && gap >= -1e-10 && indep >= -1e-10;
      discrepancy = std::max(discrepancy, std::fabs(gap - indep));
      // flow constraints
      double flow = 0;
      for (const auto& ord : S.order) for (int x : ord) {
        double sum = 0;
        for (int k = 0; k < T.nAct[x]; k++) {
          const double value = S.q[T.seq0[x] + k];
          valid &= std::isfinite(value) && value >= 0;
          sum += value;
        }
        flow = std::max(flow, std::fabs(sum - S.q[T.par[x]]));
      }
      worstFlow = std::max(worstFlow, flow);
      // re-solve from a random interior starting plan and compare the optimal values
      double f1 = S.objective();
      S.q[0] = 1;
      for (int x = 0; x < T.nI; x++) {
        double tot = 0; std::vector<double> u(T.nAct[x]);
        for (int k = 0; k < T.nAct[x]; k++) { u[k] = 0.05 + rng.uni(); tot += u[k]; }
        for (int k = 0; k < T.nAct[x]; k++) S.q[T.seq0[x] + k] = S.q[T.par[x]] * u[k] / tot;
      }
      double second = S.solve(1e-10, 500), f2 = S.objective();
      valid &= std::isfinite(f1) && std::isfinite(f2) && std::isfinite(second) && second >= -1e-10;
      worst = std::max(worst, second);
      worst = std::max(worst, std::max(gap, std::max(indep, flow)));
      worstDiff = std::max(worstDiff, std::fabs(f1 - f2) / (1 + std::fabs(f1)));
    }
    std::printf("      solver: worst gap/flow %.2e, cold-vs-warm objective difference %.2e\n", worst, worstDiff);
    std::printf("      solver: worst flow error %.2e, largest certificate difference %.2e\n", worstFlow, discrepancy);
    check(valid && worstFlow < 1e-10 && discrepancy < 1e-10, "feasible plans and independent certificates");
    check(worst < 1e-8 && worstDiff < 1e-9, "tree solver reaches certified optimality on random instances");
  }
  std::printf(failures ? "\n%d check(s) FAILED\n" : "\nall checks passed\n", failures);
  return failures ? 1 : 0;
}
