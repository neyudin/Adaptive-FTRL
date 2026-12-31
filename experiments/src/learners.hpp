// learners.hpp -- learning rules for one player with bandit (trajectory) feedback.
//
//   DAFTRL        depth-adaptive FTRL (this paper); global entropic objective
//   AdaptiveFTRL  Algorithm 2 of Fiegel et al. (2023), uniform reference, update (U2)
//   IXOMD         Kozuno et al. (2021)
//   BalancedFTRL  Algorithm 1 of Fiegel et al. (2023), Shannon entropy, needs the tree
//
// Every rule sees only its own information sets, the menu at each visited
// information set, its own actions and the stage losses of the episode.
#pragma once
#include "solver.hpp"

struct Learner {
  const PlayerTree* T = nullptr;
  virtual ~Learner() {}
  virtual void policy(int x, double* out) = 0;                    // behavior at information set x
  // xs, as: visited information sets and chosen actions; reach[h]: own realization
  // probability of the played prefix through step h; losses[h]: stage loss in [0,1].
  virtual void update(const int* xs, const int* as, const double* reach, const double* losses, int len) = 0;
  virtual void plan(std::vector<double>& out) = 0;                // realization plan, all sequences
  virtual double mass(int s) = 0;                                 // realization mass of one sequence
  virtual double residual() const { return 0; }
  virtual long solverSteps() const { return 0; }
};

// ------------------------------------------------------------------ behavioral base
struct BehavioralLearner : Learner {
  std::vector<double> prob;  // per sequence (index 0 unused): behavioral probability
  void initUniform() {
    prob.assign(T->nS, 0.0);
    for (int x = 0; x < T->nI; x++)
      for (int a = 0; a < T->nAct[x]; a++) prob[T->seq0[x] + a] = 1.0 / T->nAct[x];
  }
  void policy(int x, double* out) override {
    for (int a = 0; a < T->nAct[x]; a++) out[a] = prob[T->seq0[x] + a];
  }
  void plan(std::vector<double>& out) override {
    out.resize(T->nS); out[0] = 1;
    for (int x = 0; x < T->nI; x++) {
      double m = out[T->par[x]];
      for (int a = 0; a < T->nAct[x]; a++) out[T->seq0[x] + a] = m * prob[T->seq0[x] + a];
    }
  }
  double mass(int s) override {
    double m = 1;
    while (s != 0) { m *= prob[s]; s = T->par[T->seqInfo[s]]; }
    return m;
  }
};

// ------------------------------------------------------------------ IXOMD
struct IXOMD : BehavioralLearner {
  double eta, gamma;
  std::vector<char> logMenu;
  std::vector<double> logProb;
  IXOMD(const PlayerTree* t, double eta_, double gamma_) : eta(eta_), gamma(gamma_) {
    T = t; initUniform();
    logMenu.assign(t->nI, 0);
    logProb.resize(t->nS);
  }
  // Tuning of Kozuno et al. (2021, Theorem 3): eta = sqrt(log A / (T H A)),
  // gamma = sqrt(iota / (2 T A)), iota = log(3 X A / delta); X, A and H are supplied.
  static IXOMD* prescribed(const PlayerTree* t, long Tb, double delta, double etaMult, double gammaMult) {
    double A = std::max(2, t->maxAct), H = t->maxDepth, X = t->nI;
    double iota = std::log(3.0 * X * A / delta);
    double eta = std::sqrt(std::log(A) / (Tb * H * A));
    double gamma = std::sqrt(iota / (2.0 * Tb * A));
    return new IXOMD(t, etaMult * eta, gammaMult * gamma);
  }
  void update(const int* xs, const int* as, const double* reach, const double* losses, int len) override {
    double logZ = 0;
    for (int h = len - 1; h >= 0; --h) {
      int x = xs[h], s = T->seq0[x] + as[h];
      double lt = losses[h] / (reach[h] + gamma);
      const int start = T->seq0[x], end = start + T->nAct[x];
      const double change = -eta * lt + logZ;
      if (!logMenu[x]) {
        const double updated = prob[s] * std::exp(change);
        const double Z = 1.0 - prob[s] + updated;
        // Use the original arithmetic while the probabilities are well resolved.
        if (updated >= std::numeric_limits<double>::min() && Z > 1e-12) {
          prob[s] = updated;
          double tot = 0;
          for (int k = start; k < end; k++) tot += prob[k];
          for (int k = start; k < end; k++) prob[k] /= tot;
          logZ = std::log(Z);
          continue;
        }
        // An extreme rate can make all the weights round to zero. Retain log
        // probabilities from now on so that a suppressed action can recover.
        logMenu[x] = 1;
        for (int k = start; k < end; k++) logProb[k] = std::log(prob[k]);
      }
      logProb[s] += change;
      const double peak = *std::max_element(logProb.begin() + start, logProb.begin() + end);
      double sum = 0;
      for (int k = start; k < end; k++) {
        prob[k] = std::exp(logProb[k] - peak);
        sum += prob[k];
      }
      logZ = peak + std::log(sum);
      for (int k = start; k < end; k++) {
        logProb[k] -= logZ;
        prob[k] /= sum;
      }
    }
  }
};

// ------------------------------------------------------------------ Adaptive FTRL
struct AdaptiveFTRL : BehavioralLearner {
  double eta, gamma;
  std::vector<double> P, L, succ;    // per sequence: reach estimate, estimated loss, successor values
  std::vector<double> value, sub;    // per information set: subtree value, max descendant mean reach
  AdaptiveFTRL(const PlayerTree* t, double eta_, double gamma_) : eta(eta_), gamma(gamma_) {
    T = t; initUniform();
    P.assign(T->nS, 0); L.assign(T->nS, 0); succ.assign(T->nS, 0);
    value.assign(T->nI, 0); sub.assign(T->nI, 0);
  }
  // Tuning of Fiegel et al. (2023, Theorem 5.1); A_X and H are supplied.
  static AdaptiveFTRL* prescribed(const PlayerTree* t, long Tb, double delta, double etaMult, double gammaMult) {
    double A = t->totalActions(), H = t->maxDepth;
    double iota = std::log(3.0 * A * Tb / delta), ups = 1.0 + std::log2(1.0 + Tb);
    double eta = 2.0 * std::sqrt(iota * Tb / (ups * A));
    double gamma = std::sqrt(2.0 * iota * H * Tb / (ups * A));
    return new AdaptiveFTRL(t, etaMult * eta, gammaMult * gamma);
  }
  void update(const int* xs, const int* as, const double* reach, const double* losses, int len) override {
    for (int h = 0; h < len; h++) {
      int s = T->seq0[xs[h]] + as[h];
      double inc = 1.0 / (reach[h] + gamma / (1.0 + P[s]));
      P[s] += inc; L[s] += inc * losses[h];
    }
    double below = 0;
    for (int h = len - 1; h >= 0; --h) {
      int x = xs[h], s0 = T->seq0[x], n = T->nAct[x];
      double mean = 0; for (int k = 0; k < n; k++) mean += P[s0 + k];
      mean /= n;
      sub[x] = std::max(sub[x], std::max(mean, below)); below = sub[x];
      double temp = (1.0 + sub[x]) / eta, mn = L[s0] + succ[s0];
      for (int k = 1; k < n; k++) mn = std::min(mn, L[s0 + k] + succ[s0 + k]);
      double tot = 0;
      for (int k = 0; k < n; k++) { double wv = std::exp(-(L[s0 + k] + succ[s0 + k] - mn) / temp); prob[s0 + k] = wv; tot += wv; }
      for (int k = 0; k < n; k++) prob[s0 + k] /= tot;
      double v = mn - temp * std::log(tot / n);
      if (T->par[x] != 0) succ[T->par[x]] += v - value[x];
      value[x] = v;
    }
  }
};

// ------------------------------------------------------------------ Balanced FTRL (known tree)
struct BalancedFTRL : Learner {
  TreeSolver S; double eta, gamma, tol;
  std::vector<double> pstar, Lcum;   // per information set / per sequence
  BalancedFTRL(const PlayerTree* t, double eta_, double gamma_, double tol_ = 1e-7) : eta(eta_), gamma(gamma_), tol(tol_) {
    T = t; S.init(T, 1e-14); S.discoverAll();
    std::vector<double> sizeSet(T->nI, 0.0);
    for (int x = T->nI - 1; x >= 0; --x) {
      sizeSet[x] += T->nAct[x];
      if (T->par[x] != 0) sizeSet[T->seqInfo[T->par[x]]] += sizeSet[x];
    }
    pstar.assign(T->nI, 0.0); Lcum.assign(T->nS, 0.0);
    std::vector<double> denom(T->nS, 0.0);
    for (int x = 0; x < T->nI; x++) denom[T->par[x]] += sizeSet[x];
    for (int x = 0; x < T->nI; x++) {
      double up = T->par[x] == 0 ? 1.0 : pstar[T->seqInfo[T->par[x]]];
      pstar[x] = up * sizeSet[x] / denom[T->par[x]];
    }
    for (int s = 1; s < T->nS; s++) {
      double ps = pstar[T->seqInfo[s]];
      S.w[s] = ps / eta; S.a[s] = S.w[s] * (std::log(ps) + 1.0);
    }
    S.solve(tol);
  }
  // Tuning of Fiegel et al. (2023, Theorem 4.1, Shannon entropy).
  static BalancedFTRL* prescribed(const PlayerTree* t, long Tb, double delta, double etaMult, double gammaMult,
                                  double tol = 1e-7) {
    double A = t->totalActions(), H = t->maxDepth;
    double iota = std::log(3.0 * A / delta);
    double eta = std::sqrt(2.0 * H * std::log(A) / (A * Tb));
    double gamma = std::sqrt(H * iota / (2.0 * A * Tb));
    return new BalancedFTRL(t, etaMult * eta, gammaMult * gamma, tol);
  }
  void policy(int x, double* out) override {
    double m = S.q[T->par[x]]; int n = T->nAct[x];
    for (int a = 0; a < n; a++) out[a] = m > 0 ? S.q[T->seq0[x] + a] / m : 1.0 / n;
  }
  void plan(std::vector<double>& out) override { out = S.q; }
  double mass(int s) override { return S.q[s]; }
  void update(const int* xs, const int* as, const double* reach, const double* losses, int len) override {
    for (int h = 0; h < len; h++) if (losses[h] != 0) {
      int x = xs[h], s = T->seq0[x] + as[h];
      double lt = losses[h] / (reach[h] + gamma / pstar[x]);
      Lcum[s] += lt; S.a[s] += lt;
    }
    if (len > 0) S.solveOne(S.comp[xs[0]], tol);
  }
  double residual() const override { return S.maxGap; }
  long solverSteps() const override { return S.newtonSteps + S.fwSteps; }
};

// ------------------------------------------------------------------ depth-adaptive FTRL (this paper)
// Statistics are kept per label. A label belongs to a class (a depth of the
// game, or the single terminal class) and is attached to one sequence whose
// realization mass it uses. With one label per sequence and one class this is
// the terminal-payoff rule; with labels (depth, last strategic sequence) it is
// the stagewise rule with pooled forced moves.
struct DAParams {
  long T = 1; double delta = 0.05;
  double kappa = 1.0;    // exploration parameter; negative: sqrt(I)
  double beta = -1.0;    // confidence offset; negative: 2*I as in the analysis
  double rho = 1.0;      // rate multiplier (1 in the analysis)
  double omega = 1.0;    // offset multiplier (1 in the analysis)
  double shift = -1.0;   // entropy shift c; negative: 4I/(9T) as in the analysis
  double tol = 1e-7;     // first-order (Frank-Wolfe) tolerance of the solver
  int classes = 1;       // number of label classes (depths) in the union bound
  int unitPrior = 0;     // 1: ablation with unit prior count (weights r(1+n), offset (4I'+kappa/r)/(1+n))
};
// The logarithmic factor I = log(4 H T log2(8 + 28 T) / delta) of the analysis;
// `classes` is the number of stages that are updated (1 for a terminal payoff).
inline double daLogFactor(const DAParams& p) {
  if (p.unitPrior) return std::log(16.0 * p.classes * std::pow((double)p.T + 1.0, 4.0) / p.delta);
  return std::log(4.0 * p.classes * (double)p.T * std::log2(8.0 + 28.0 * (double)p.T) / p.delta);
}
struct LabelCore {
  DAParams par; double I, beta, kappa, c;
  TreeSolver* S = nullptr;
  std::vector<int> seq, cls;                 // per label
  std::vector<double> n, G, lam, lin;        // per label
  std::vector<char> seen;
  std::vector<std::vector<int>> seenIn;      // sampled labels with nonconstant mass
  std::vector<int> V;                        // per class: number of sampled labels
  // Optional audit of the regret analysis (Appendix B of the paper). It needs the
  // true reach of every label and a comparator plan, which only a simulator has.
  bool audit = false; long episode = 0;
  std::vector<double> labReach; std::vector<int> rank;   // per label: reach p(b), rank j of the first visit
  const std::vector<double>* comparator = nullptr;       // plan u, per sequence
  double audStab = 0, audPen = 0, audEst = 0;            // stability, penalty, estimated regret against u
  double audCount = -1e300, audOffset = 1e300;           // worst margin of the count bound; min g/c
  static double resolveKappa(const DAParams& p) { return p.kappa > 0 ? p.kappa : std::sqrt(daLogFactor(p)); }
  static double resolveBeta(const DAParams& p) {
    if (p.beta >= 0) return p.beta;
    return (p.unitPrior ? 4.0 : 2.0) * daLogFactor(p);
  }
  static double resolveShift(const DAParams& p) {
    if (p.shift > 0) return p.shift;
    if (p.unitPrior) return 1.0 / (3.0 + 2.0 * p.T);
    double beta = resolveBeta(p);
    if (beta > 0) return beta / (4.5 * p.T);
    return resolveKappa(p) / (std::sqrt((double)p.T) + 3.5 * p.T);
  }
  void init(const DAParams& p, TreeSolver* solver) {
    par = p; S = solver; I = daLogFactor(p);
    beta = resolveBeta(p); kappa = resolveKappa(p); c = resolveShift(p);
    V.assign(p.classes, 0); seenIn.assign(p.classes, {});
  }
  int addLabel(int sequence, int klass) {
    seq.push_back(sequence); cls.push_back(klass);
    n.push_back(0); G.push_back(0); lam.push_back(0); lin.push_back(0); seen.push_back(0);
    labReach.push_back(0); rank.push_back(0);
    return (int)seq.size() - 1;
  }
  double scale(int klass) const { return std::sqrt((1.0 + V[klass]) / (double)par.T); }
  // weight of a sampled label at scale r
  double weight(int l, double r) const {
    return (par.unitPrior ? r * (1.0 + n[l]) : 1.0 / r + r * n[l]) / par.rho;
  }
  void setWeight(int l, double r) {
    double nl = weight(l, r), d = nl - lam[l];
    if (audit && d > 0) {   // positive part of the increment times B_c(u, q_t)
      double u = (*comparator)[seq[l]], v = S->q[seq[l]];
      audPen += d * ((u + c) * std::log((u + c) / (v + c)) - u + v);
    }
    double dl = d * std::log(S->q[seq[l]] + c);
    lin[l] += dl; lam[l] = nl;
    S->w[seq[l]] += d; S->a[seq[l]] -= dl;
  }
  // One observation: label l was sampled with stage loss z; S->q is the plan just played.
  // Returns true if a new label was sampled, in which case the scale of its class
  // and hence every weight of that class changed.
  bool observe(int l, double z) {
    int k = cls[l], s = seq[l];
    double r = scale(k);
    double g = par.unitPrior ? (beta + kappa / r) / (1.0 + n[l])
                             : (kappa + beta * r) / ((1.0 / r + r * n[l]) / par.rho);
    g *= par.omega;
    double phat = 1.0 / (S->q[s] + g);
    n[l] += phat; G[l] += z * phat; S->a[s] += z * phat;
    bool fresh = !seen[l];
    if (fresh) {
      seen[l] = 1; seenIn[k].push_back(l); V[k]++; rank[l] = V[k];
      double r2 = scale(k);
      for (int u : seenIn[k]) setWeight(u, r2);
    } else setWeight(l, r);
    if (audit) {
      double qt = S->q[s], lt = z * phat;
      audOffset = std::min(audOffset, g / c);
      audEst += (qt - (*comparator)[s]) * lt;
      audStab += (qt + c) * lt * lt / (2.0 * lam[l]);
      double varsigma = 2.0 * (1.0 + I) / kappa * std::sqrt((double)par.T / rank[l]);
      audCount = std::max(audCount, n[l] - 2.0 * episode * labReach[l] - std::min(varsigma, 1.5 * par.T));
    }
    return fresh;
  }
};

struct DAFTRL : Learner {
  // stagewise = false: only the last observation of an episode is used (terminal payoff).
  // pooled = true: forced moves share the statistics of the last strategic action.
  TreeSolver S; LabelCore C; bool stagewise, pooled;
  std::vector<char> constantSeen;          // per class: observed before any strategic move
  std::vector<int> anchor;                  // per sequence: last strategic sequence (0: none)
  std::vector<std::vector<int>> labelOf;    // per class: label id per (anchor) sequence
  DAFTRL(const PlayerTree* t, DAParams p, bool stagewise_ = false, bool pooled_ = false)
      : stagewise(stagewise_), pooled(pooled_) {
    T = t; p.classes = stagewise ? T->maxDepth : 1;
    S.init(T, LabelCore::resolveShift(p)); C.init(p, &S);
    anchor.assign(T->nS, 0);
    for (int x = 0; x < T->nI; x++)
      for (int a = 0; a < T->nAct[x]; a++) {
        int s = T->seq0[x] + a;
        anchor[s] = (!pooled || T->nAct[x] >= 2) ? s : anchor[T->par[x]];
      }
    labelOf.assign(p.classes, std::vector<int>());
    constantSeen.assign(p.classes, 0);
  }
  void policy(int x, double* out) override {
    double m = S.q[T->par[x]]; int n = T->nAct[x];
    for (int a = 0; a < n; a++) out[a] = m > 0 ? S.q[T->seq0[x] + a] / m : 1.0 / n;
  }
  void plan(std::vector<double>& out) override { out = S.q; }
  double mass(int s) override { return S.q[s]; }
  bool see(int klass, int s, double z) {
    int an = anchor[s];
    if (an == 0) {
      // A constant term cancels in plan comparisons. Its first observation
      // still changes the scale of any other labels at this stage.
      if (constantSeen[klass]) return false;
      constantSeen[klass] = 1;
      ++C.V[klass];
      double r = C.scale(klass);
      for (int u : C.seenIn[klass]) C.setWeight(u, r);
      return !C.seenIn[klass].empty();
    }
    std::vector<int>& tab = labelOf[klass];
    if (tab.empty()) tab.assign(T->nS, -1);
    if (tab[an] < 0) {
      tab[an] = C.addLabel(an, klass);
      if (C.audit) C.labReach.back() = reachTab[klass][an];
    }
    return C.observe(tab[an], z);
  }
  // Turns on the audit: reach[s] is the probability of arriving at the information
  // set of sequence s when the player plays towards it; u is the comparator plan.
  void enableAudit(const std::vector<double>& reach, const std::vector<double>* u) {
    C.audit = true; C.comparator = u;
    reachTab.assign(C.par.classes, std::vector<double>(T->nS, 0.0));
    for (int s = 1; s < T->nS; s++) {
      int d = T->depth[T->seqInfo[s]];
      int k = stagewise ? d - 1 : (d == T->maxDepth ? 0 : -1);
      if (k >= 0 && anchor[s] != 0) reachTab[k][anchor[s]] += reach[s];
    }
  }
  std::vector<std::vector<double>> reachTab;
  void update(const int* xs, const int* as, const double* reach, const double* losses, int len) override {
    (void)reach;
    if (len == 0) return;
    C.episode++;
    for (int h = 0; h < len; h++) S.discover(xs[h]);
    bool rescaled = false;
    if (stagewise) for (int h = 0; h < len; h++) rescaled |= see(T->depth[xs[h]] - 1, T->seq0[xs[h]] + as[h], losses[h]);
    else rescaled = see(0, T->seq0[xs[len - 1]] + as[len - 1], losses[len - 1]);
    // Only the component of the sampled path changed, unless a class was rescaled.
    if (rescaled) S.solve(C.par.tol); else S.solveOne(S.comp[xs[0]], C.par.tol);
    S.fillUnrecorded();
  }
  double residual() const override { return S.maxGap; }
  long solverSteps() const override { return S.newtonSteps + S.fwSteps; }
};
