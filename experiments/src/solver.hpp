// solver.hpp -- separable entropic minimization over a recorded treeplex.
//
//   minimize   sum_s  a[s] q[s] + w[s] (q[s]+c) (log(q[s]+c) - 1)
//   subject to q in the sequence-form polytope of the recorded tree.
//
// Sequences with w[s] = 0 carry no cost of their own. The solver is an
// active-set Newton method. The Hessian is diagonal and the flow constraints
// form a forest of actions and information sets. With positive effective
// curvatures and no active bounds, a leaf-to-root pass and a root-to-leaf
// pass solve the equality-constrained system. Otherwise they give a trial
// direction. Clipping can scan a menu once per action, so the cost is
// linear in the number of recorded sequences for bounded menu sizes.
// We certify the current plan with the
// Frank-Wolfe gap  <grad F(q), q> - min_v <grad F(q), v>.
//
// The objective separates over the information sets whose parent is the empty
// sequence ("root sets"), because their incoming mass is fixed to one. Each
// such component is solved on its own; after an episode that changes the
// coefficients of a single component only that component is re-solved.
#pragma once
#include "efg.hpp"

struct TreeSolver {
  const PlayerTree* T = nullptr;
  double c = 0;
  // For positive effective curvature the local bound limits the decrease
  // to this fraction of q+c, provided the requested change is feasible.
  double shrink = 0.6321205588285577;  // 1 - 1/e
  std::vector<double> q, a, w;           // per sequence
  std::vector<char> disc;                // per information set: recorded?
  std::vector<int> comp;                 // per information set: index of its root component
  std::vector<int> rootSets;             // recorded root sets (one per component)
  std::vector<std::vector<int>> order;   // per component: recorded sets, parents first
  std::vector<int> firstKid, nextSib;    // recorded child sets of a sequence (linked lists)
  std::vector<double> mu, hh, gr, dq, nu, kap, val, qSave;
  std::vector<double> bq, blb, bmu, bh, bd; std::vector<char> bclip;
  std::vector<double> compGap;           // last certified gap per component
  double maxGap = 0; long newtonSteps = 0, fwSteps = 0, solves = 0;

  void init(const PlayerTree* t, double shift) {
    T = t; c = shift;
    q = uniformPlan(*T);
    a.assign(T->nS, 0.0); w.assign(T->nS, 0.0);
    disc.assign(T->nI, 0); comp.assign(T->nI, -1); rootSets.clear(); order.clear(); compGap.clear();
    firstKid.assign(T->nS, -1); nextSib.assign(T->nI, -1);
    mu.assign(T->nS, 0); hh.assign(T->nS, 0); gr.assign(T->nS, 0); dq.assign(T->nS, 0); qSave.assign(T->nS, 0);
    nu.assign(T->nI, 0); kap.assign(T->nI, 0); val.assign(T->nI, 0);
    int m = std::max(1, T->maxAct);
    bq.assign(m, 0); blb.assign(m, 0); bmu.assign(m, 0); bh.assign(m, 0); bd.assign(m, 0); bclip.assign(m, 0);
  }
  // Record an information set (its ancestors must be recorded already).
  void discover(int x) {
    if (disc[x]) return;
    disc[x] = 1;
    int ps = T->par[x];
    if (ps == 0) { comp[x] = (int)rootSets.size(); rootSets.push_back(x); order.emplace_back(); compGap.push_back(0.0); }
    else { comp[x] = comp[T->seqInfo[ps]]; nextSib[x] = firstKid[ps]; firstKid[ps] = x; }
    order[comp[x]].push_back(x);
  }
  void discoverAll() { for (int x = 0; x < T->nI; x++) discover(x); }
  int componentOfSeq(int s) const { return comp[T->seqInfo[s]]; }
  // Uniform behavior on the part of the tree that has not been recorded.
  void fillUnrecorded() {
    for (int x = 0; x < T->nI; x++) if (!disc[x]) {
      double m = q[T->par[x]] / T->nAct[x];
      for (int k = 0; k < T->nAct[x]; k++) q[T->seq0[x] + k] = m;
    }
  }
  double objective() const {
    double f = 0;
    for (const auto& ord : order) for (int x : ord) for (int k = 0; k < T->nAct[x]; k++) {
      int s = T->seq0[x] + k;
      if (w[s] > 0) { double v = q[s] + c; f += a[s] * q[s] + w[s] * v * (std::log(v) - 1.0); }
    }
    return f;
  }
  // Local problem of one information set: actions k = 0..n-1 with masses bq,
  // marginal costs bmu and curvatures bh; the total mass changes by D.
  //   minimize sum_k bmu[k] d_k + bh[k] d_k^2 / 2,  sum_k d_k = D,  d_k >= -blb[k].
  // Actions with zero curvature have linear costs. The cheapest of them
  // share the unassigned new mass, with a tolerance for near ties. Return
  // the marginal price and curvature of the local model and, if requested,
  // write the candidate step to bd.
  void waterfill(int n, double D, bool wantStep, double& nuOut, double& kapOut) {
    double nuCap = std::numeric_limits<double>::infinity(); int nFree = 0;
    for (int k = 0; k < n; k++) {
      bclip[k] = 0;
      blb[k] = bh[k] > 0 ? std::min(bq[k], shrink * (bq[k] + c)) : bq[k];   // removable part of the mass
      if (bh[k] <= 0) { nFree++; nuCap = std::min(nuCap, bmu[k]); }
    }
    double nuv = 0, sinv = 0; bool solved = false;
    for (int it = 0; it <= n; it++) {
      double num = D; sinv = 0;
      for (int k = 0; k < n; k++) {
        if (bh[k] <= 0 || bclip[k]) num += blb[k];
        else { sinv += 1.0 / bh[k]; num += bmu[k] / bh[k]; }
      }
      if (sinv == 0) break;
      nuv = num / sinv; solved = true;
      bool viol = false;
      for (int k = 0; k < n; k++) if (bh[k] > 0 && !bclip[k] && (nuv - bmu[k]) / bh[k] < -blb[k]) {
        bclip[k] = 1; viol = true;
      }
      if (!viol) break;
      solved = false;
    }
    if (nFree > 0 && (!solved || nuv > nuCap)) {
      nuOut = nuCap; kapOut = 0;
      if (!wantStep) return;
      double tol = 1e-12 * (1.0 + std::fabs(nuCap)), used = 0, held = 0; int cnt = 0;
      for (int k = 0; k < n; k++) {
        if (bh[k] > 0) { bd[k] = std::max(-blb[k], (nuCap - bmu[k]) / bh[k]); used += bd[k]; }
        else if (bmu[k] <= nuCap + tol) { cnt++; held += bq[k]; }
        else { bd[k] = -bq[k]; used += bd[k]; }
      }
      double each = std::max(0.0, held + D - used) / cnt;
      for (int k = 0; k < n; k++) if (bh[k] <= 0 && bmu[k] <= nuCap + tol) bd[k] = each - bq[k];
    } else if (solved) {
      nuOut = nuv; kapOut = 1.0 / sinv;
      if (!wantStep) return;
      for (int k = 0; k < n; k++) bd[k] = (bh[k] <= 0 || bclip[k]) ? -blb[k] : (nuv - bmu[k]) / bh[k];
    } else {
      // every action is pinned at its bound: the cheapest one takes the change
      int best = 0; for (int k = 1; k < n; k++) if (bmu[k] < bmu[best]) best = k;
      nuOut = bmu[best]; kapOut = bh[best];
      if (!wantStep) return;
      double tot = 0; for (int k = 0; k < n; k++) { bd[k] = -blb[k]; tot += bd[k]; }
      bd[best] += D - tot;
    }
  }
  // Leaf-to-root pass on one component. Computes gradients, the quadratic model
  // (nu, kap) of every subtree as a function of its incoming mass, and the gap.
  double backward(int ci) {
    const std::vector<int>& ord = order[ci];
    double gq = 0;
    for (int i = (int)ord.size() - 1; i >= 0; --i) {
      int x = ord[i]; double m = q[T->par[x]];
      int s0 = T->seq0[x], n = T->nAct[x];
      double minMu = 0, hmin = 0, vmin = 0;
      for (int k = 0; k < n; k++) {
        int s = s0 + k;
        double g = 0, h = 0;
        if (w[s] > 0) { double v = q[s] + c; g = a[s] + w[s] * std::log(v); h = w[s] / v; }
        double m_s = g, v_s = g;
        for (int y = firstKid[s]; y >= 0; y = nextSib[y]) { m_s += nu[y]; h += kap[y]; v_s += val[y]; }
        gr[s] = g; mu[s] = m_s; hh[s] = h; gq += g * q[s];
        bq[k] = q[s]; bmu[k] = m_s; bh[k] = h;
        if (k == 0 || v_s < vmin) vmin = v_s;
        if (k == 0 || m_s < minMu) { minMu = m_s; hmin = h; }
      }
      val[x] = vmin;
      if (m <= 0) { nu[x] = minMu; kap[x] = hmin; }
      else waterfill(n, 0.0, false, nu[x], kap[x]);
    }
    return gq - val[rootSets[ci]];
  }
  // Water filling at the incoming mass assigned by the parent. A reduction
  // can exceed the removable mass. The trial plan is repaired in apply().
  void forward(int ci) {
    for (int x : order[ci]) {
      int n = T->nAct[x], s0 = T->seq0[x], ps = T->par[x];
      double m = q[ps], D = ps == 0 ? 0.0 : dq[ps], mnew = m + D;
      if (mnew <= 0) { for (int k = 0; k < n; k++) dq[s0 + k] = -q[s0 + k]; continue; }
      if (m <= 0 && D <= 0) { for (int k = 0; k < n; k++) dq[s0 + k] = 0; continue; }
      for (int k = 0; k < n; k++) { bq[k] = q[s0 + k]; bmu[k] = mu[s0 + k]; bh[k] = hh[s0 + k]; }
      double nuv, kv;
      waterfill(n, D, true, nuv, kv);
      for (int k = 0; k < n; k++) dq[s0 + k] = bd[k];
    }
  }
  // Frank-Wolfe direction (toward the pure plan minimizing the linearization).
  void fwDirection(int ci) {
    for (int x : order[ci]) {
      int n = T->nAct[x], s0 = T->seq0[x], ps = T->par[x];
      double mv = ps == 0 ? 1.0 : q[ps] + dq[ps];   // mass of the pure plan entering x
      int best = 0; double bv = 0;
      for (int k = 0; k < n; k++) {
        double vs = gr[s0 + k]; for (int y = firstKid[s0 + k]; y >= 0; y = nextSib[y]) vs += val[y];
        if (k == 0 || vs < bv) { bv = vs; best = k; }
      }
      for (int k = 0; k < n; k++) dq[s0 + k] = (k == best ? mv : 0.0) - q[s0 + k];
    }
  }
  double slopeHere(int ci) const {  // slope along dq from the stored gradients
    double sl = 0;
    for (int x : order[ci]) for (int k = 0; k < T->nAct[x]; k++) { int s = T->seq0[x] + k; sl += dq[s] * gr[s]; }
    return sl;
  }
  double slopeAt(int ci, double alpha) const {
    double sl = 0;
    for (int x : order[ci]) for (int k = 0; k < T->nAct[x]; k++) {
      int s = T->seq0[x] + k;
      if (w[s] > 0 && dq[s] != 0) sl += dq[s] * (a[s] + w[s] * std::log(std::max(0.0, q[s] + alpha * dq[s]) + c));
    }
    return sl;
  }
  void apply(int ci, double alpha) {
    for (int x : order[ci]) {
      int n = T->nAct[x], s0 = T->seq0[x]; double m = q[T->par[x]], sum = 0;
      for (int k = 0; k < n; k++) { double v = q[s0 + k] + alpha * dq[s0 + k]; if (v < 0) v = 0; q[s0 + k] = v; sum += v; }
      if (m <= 0) { for (int k = 0; k < n; k++) q[s0 + k] = 0; }
      else if (sum > 0) { double f = m / sum; for (int k = 0; k < n; k++) q[s0 + k] *= f; }
      else { for (int k = 0; k < n; k++) q[s0 + k] = m / n; }
    }
  }
  void save(int ci) { for (int x : order[ci]) for (int k = 0; k < T->nAct[x]; k++) { int s = T->seq0[x] + k; qSave[s] = q[s]; } }
  void restore(int ci) { for (int x : order[ci]) for (int k = 0; k < T->nAct[x]; k++) { int s = T->seq0[x] + k; q[s] = qSave[s]; } }
  // Minimizes one component from the current q (warm start); returns its gap.
  double solveComponent(int ci, double tol, int maxIter = 200) {
    double gap = backward(ci);
    for (int it = 0; it < maxIter && gap > tol; it++) {
      forward(ci);
      double s0 = slopeHere(ci);
      bool newton = true;
      if (!(s0 < 0) || it % 25 == 24) { fwDirection(ci); s0 = slopeHere(ci); newton = false; }
      if (!(s0 < 0)) break;
      save(ci);
      apply(ci, 1.0);
      double gapNew = backward(ci);
      if (slopeHere(ci) > -0.5 * s0) {  // overshoot: bisection on the slope of the convex restriction
        restore(ci);
        double lo = 0, hi = 1;
        for (int j = 0; j < 40; j++) { double mid = 0.5 * (lo + hi); if (slopeAt(ci, mid) > 0) hi = mid; else lo = mid; }
        apply(ci, lo > 0 ? lo : hi);
        gapNew = backward(ci);
      }
      gap = gapNew;
      if (newton) newtonSteps++; else fwSteps++;
    }
    compGap[ci] = gap;
    return gap;
  }
  double totalGap() const { double g = 0; for (double v : compGap) g += v; return g; }
  // Minimizes over the whole recorded tree; `tol` is the tolerance on the total gap.
  double solve(double tol, int maxIter = 200) {
    solves++;
    int nc = (int)rootSets.size();
    for (int ci = 0; ci < nc; ci++) solveComponent(ci, tol / std::max(1, nc), maxIter);
    double g = totalGap(); if (g > maxGap) maxGap = g;
    return g;
  }
  // Re-solves a single component (the others are unchanged since their last solve).
  double solveOne(int ci, double tol, int maxIter = 200) {
    solves++;
    solveComponent(ci, tol / std::max(1, (int)rootSets.size()), maxIter);
    double g = totalGap(); if (g > maxGap) maxGap = g;
    return g;
  }
};
