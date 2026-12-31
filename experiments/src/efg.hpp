// efg.hpp -- two-player zero-sum extensive-form games with terminal payoffs.
//
// The game is stored as an explicit tree. For every player we also keep the
// sequence-form description of its private decision tree (information sets,
// their parent sequence, and the sequences they own). Sequence 0 is the empty
// sequence. Information sets are numbered in creation order, so a parent
// information set always has a smaller index than its descendants.
#pragma once
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <string>
#include <unordered_map>
#include <vector>

// ---------------------------------------------------------------- random numbers
struct Rng {  // xoshiro256**, seeded by splitmix64
  uint64_t s[4];
  static uint64_t splitmix(uint64_t& x) {
    uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
  }
  explicit Rng(uint64_t seed) { for (int i = 0; i < 4; i++) s[i] = splitmix(seed); }
  static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
  inline uint64_t next() {
    uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
    s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
    return r;
  }
  inline double uni() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

// ---------------------------------------------------------------- game tree
struct PlayerTree {
  int nI = 0, nS = 1;                    // information sets, sequences (incl. empty)
  std::vector<int> nAct, seq0, par, depth;  // per information set
  std::vector<int> seqInfo;              // per sequence: owning information set (-1: empty)
  std::vector<std::vector<int>> kids;    // per sequence: child information sets
  int maxDepth = 0, maxAct = 0;
  PlayerTree() : seqInfo(1, -1), kids(1) {}
  int totalActions() const { return nS - 1; }
};

struct Game {
  std::string name;
  std::vector<int8_t> kind;              // 0 chance, 1 player 0 (max), 2 player 1 (min), 3 terminal
  std::vector<int> iset, cbeg, ccnt, childList;
  std::vector<double> cprob, pay;        // cprob aligned with childList; pay in [0,1] at terminals
  PlayerTree P[2];
  struct Term { int s0, s1; double w, pay; };
  std::vector<Term> terms;               // terminal histories: sequences, chance probability, payoff
  double utilLo = 0, utilHi = 1;         // range of the original utility (row player), for reporting
  std::unordered_map<std::string, int> key2iset[2];

  int addNode(int8_t k) {
    kind.push_back(k); iset.push_back(-1); cbeg.push_back(0); ccnt.push_back(0); pay.push_back(0);
    return (int)kind.size() - 1;
  }
  // Returns the information set with this key, creating it on first use.
  int infoset(int p, const std::string& key, int nA, int parSeq) {
    auto it = key2iset[p].find(key);
    PlayerTree& T = P[p];
    if (it != key2iset[p].end()) {
      int x = it->second;
      if (T.nAct[x] != nA || T.par[x] != parSeq) {
        std::fprintf(stderr, "perfect recall violated at %s\n", key.c_str()); std::exit(2);
      }
      return x;
    }
    int x = T.nI++;
    key2iset[p][key] = x;
    T.nAct.push_back(nA); T.seq0.push_back(T.nS); T.par.push_back(parSeq);
    int d = (parSeq == 0) ? 1 : T.depth[T.seqInfo[parSeq]] + 1;
    T.depth.push_back(d); T.maxDepth = std::max(T.maxDepth, d); T.maxAct = std::max(T.maxAct, nA);
    T.kids[parSeq].push_back(x);
    for (int a = 0; a < nA; a++) { T.seqInfo.push_back(x); T.kids.emplace_back(); }
    T.nS += nA;
    return x;
  }
  void setChildren(int node, const std::vector<int>& ch, const std::vector<double>* pr = nullptr) {
    cbeg[node] = (int)childList.size(); ccnt[node] = (int)ch.size();
    for (size_t i = 0; i < ch.size(); i++) {
      childList.push_back(ch[i]); cprob.push_back(pr ? (*pr)[i] : 0.0);
    }
  }
  int terminal(double payoff01, int s0, int s1, double chance) {
    int v = addNode(3); pay[v] = payoff01;
    terms.push_back({s0, s1, chance, payoff01});
    return v;
  }
};

// Value of the best response of player p against the opponent plan qo.
// Player 0 maximizes the expected payoff, player 1 minimizes it.
inline double bestResponse(const Game& g, int p, const std::vector<double>& qo) {
  const PlayerTree& T = g.P[p];
  std::vector<double> val(T.nS, 0.0);
  for (const auto& t : g.terms) {
    int s = p == 0 ? t.s0 : t.s1, so = p == 0 ? t.s1 : t.s0;
    val[s] += t.w * qo[so] * t.pay;
  }
  for (int x = T.nI - 1; x >= 0; --x) {
    double best = val[T.seq0[x]];
    for (int a = 1; a < T.nAct[x]; a++) {
      double v = val[T.seq0[x] + a];
      best = (p == 0) ? std::max(best, v) : std::min(best, v);
    }
    val[T.par[x]] += best;
  }
  return val[0];
}
inline double expectedPayoff(const Game& g, const std::vector<double>& q0, const std::vector<double>& q1) {
  double v = 0;
  for (const auto& t : g.terms) v += t.w * q0[t.s0] * q1[t.s1] * t.pay;
  return v;
}
// Nash gap (exploitability) in units of the normalized payoff in [0,1].
inline double nashGap(const Game& g, const std::vector<double>& q0, const std::vector<double>& q1) {
  return bestResponse(g, 0, q1) - bestResponse(g, 1, q0);
}
inline std::vector<double> uniformPlan(const PlayerTree& T) {
  std::vector<double> q(T.nS, 0.0); q[0] = 1;
  for (int x = 0; x < T.nI; x++)
    for (int a = 0; a < T.nAct[x]; a++) q[T.seq0[x] + a] = q[T.par[x]] / T.nAct[x];
  return q;
}

// ---------------------------------------------------------------- Kuhn poker
// Three cards, ante 1, one bet of size 1. Utilities in [-2,2] chips.
namespace kuhn {
inline int build(Game& g, int c0, int c1, const std::string& h, int s0, int s1, double w) {
  auto pay01 = [&](double chips) { return (chips + 2.0) / 4.0; };
  auto show = [&](double stake) { return c0 > c1 ? stake : -stake; };
  if (h == "pp") return g.terminal(pay01(show(1)), s0, s1, w);
  if (h == "bp") return g.terminal(pay01(1), s0, s1, w);
  if (h == "bb") return g.terminal(pay01(show(2)), s0, s1, w);
  if (h == "pbp") return g.terminal(pay01(-1), s0, s1, w);
  if (h == "pbb") return g.terminal(pay01(show(2)), s0, s1, w);
  int p = (h.size() == 1) ? 1 : 0;
  int card = p == 0 ? c0 : c1;
  int x = g.infoset(p, std::to_string(card) + ":" + h, 2, p == 0 ? s0 : s1);
  int v = g.addNode(p == 0 ? 1 : 2); g.iset[v] = x;
  std::vector<int> ch;
  for (int a = 0; a < 2; a++) {
    int s = g.P[p].seq0[x] + a;
    ch.push_back(build(g, c0, c1, h + (a == 0 ? "p" : "b"), p == 0 ? s : s0, p == 1 ? s : s1, w));
  }
  g.setChildren(v, ch);
  return v;
}
inline Game make() {
  Game g; g.name = "kuhn"; g.utilLo = -2; g.utilHi = 2;
  int root = g.addNode(0);
  std::vector<int> ch; std::vector<double> pr;
  for (int c0 = 0; c0 < 3; c0++)
    for (int c1 = 0; c1 < 3; c1++) if (c0 != c1) {
      ch.push_back(build(g, c0, c1, "", 0, 0, 1.0 / 6)); pr.push_back(1.0 / 6);
    }
  g.setChildren(root, ch, &pr);
  return g;
}
}  // namespace kuhn

// ---------------------------------------------------------------- Leduc poker
// Six cards (three ranks, two suits), ante 1, raises of 2 and 4, at most two
// raises per round. Same rules and information sets as OpenSpiel's leduc_poker:
// private cards are distinguished by suit, so each player has 468 information
// sets and 1092 actions. Utilities lie in [-13,13] chips.
namespace leduc {
struct St {
  int card[2]; int pub = -1; int round = 0; int raises = 0; int toCall = 0;
  int contrib[2] = {1, 1}; int acted = 0; int cur = 0; std::string h1, h2;
};
inline double pay01(double chips) { return (chips + 13.0) / 26.0; }
inline int build(Game& g, St st, int s0, int s1, double w);
inline int endRound(Game& g, St st, int s0, int s1, double w) {
  if (st.round == 0) {  // deal the public card
    int v = g.addNode(0);
    std::vector<int> ch; std::vector<double> pr;
    for (int c = 0; c < 6; c++) if (c != st.card[0] && c != st.card[1]) {
      St nx = st; nx.pub = c; nx.round = 1; nx.raises = 0; nx.toCall = 0; nx.acted = 0; nx.cur = 0;
      ch.push_back(build(g, nx, s0, s1, w * 0.25)); pr.push_back(0.25);
    }
    g.setChildren(v, ch, &pr);
    return v;
  }
  // showdown
  int r0 = st.card[0] / 2, r1 = st.card[1] / 2, rp = st.pub / 2;
  double chips;
  if (r0 == rp && r1 != rp) chips = st.contrib[1];
  else if (r1 == rp && r0 != rp) chips = -st.contrib[0];
  else if (r0 > r1) chips = st.contrib[1];
  else if (r1 > r0) chips = -st.contrib[0];
  else chips = 0;
  return g.terminal(pay01(chips), s0, s1, w);
}
inline int build(Game& g, St st, int s0, int s1, double w) {
  int p = st.cur;
  // legal actions: fold (only facing a bet), call/check, raise (if below the cap)
  std::vector<char> acts;
  if (st.toCall > 0) acts.push_back('f');
  acts.push_back('c');
  if (st.raises < 2) acts.push_back('r');
  std::string key = std::to_string(st.card[p]) + "|" + st.h1 + "|" +
                    (st.round == 1 ? std::to_string(st.pub) + "|" + st.h2 : std::string("-"));
  int x = g.infoset(p, key, (int)acts.size(), p == 0 ? s0 : s1);
  int v = g.addNode(p == 0 ? 1 : 2); g.iset[v] = x;
  std::vector<int> ch;
  for (size_t a = 0; a < acts.size(); a++) {
    int s = g.P[p].seq0[x] + (int)a;
    int n0 = p == 0 ? s : s0, n1 = p == 1 ? s : s1;
    St nx = st; (st.round == 0 ? nx.h1 : nx.h2) += acts[a];
    if (acts[a] == 'f') {
      double chips = (p == 0) ? -st.contrib[0] : st.contrib[1];
      ch.push_back(g.terminal(pay01(chips), n0, n1, w));
    } else if (acts[a] == 'c') {
      nx.contrib[p] += st.toCall; nx.toCall = 0; nx.acted++;
      bool closes = (st.toCall > 0) || (nx.acted == 2);
      if (closes) ch.push_back(endRound(g, nx, n0, n1, w));
      else { nx.cur = 1 - p; ch.push_back(build(g, nx, n0, n1, w)); }
    } else {  // raise
      int amount = st.round == 0 ? 2 : 4;
      nx.contrib[p] += st.toCall + amount; nx.toCall = amount; nx.raises++; nx.acted++;
      nx.cur = 1 - p; ch.push_back(build(g, nx, n0, n1, w));
    }
  }
  g.setChildren(v, ch);
  return v;
}
inline Game make() {
  Game g; g.name = "leduc"; g.utilLo = -13; g.utilHi = 13;
  int root = g.addNode(0);
  std::vector<int> ch; std::vector<double> pr;
  for (int c0 = 0; c0 < 6; c0++)
    for (int c1 = 0; c1 < 6; c1++) if (c0 != c1) {
      St st; st.card[0] = c0; st.card[1] = c1;
      ch.push_back(build(g, st, 0, 0, 1.0 / 30)); pr.push_back(1.0 / 30);
    }
  g.setChildren(root, ch, &pr);
  return g;
}
}  // namespace leduc

// ---------------------------------------------------------------- Liar's dice
// One die with `sides` faces per player. A bid (quantity, face) claims that at
// least `quantity` dice show `face`; bids must increase; "liar" ends the game.
// The highest face is wild, as in OpenSpiel's liars_dice. Utilities in {-1,+1}.
namespace liars {
inline int build(Game& g, int sides, int d0, int d1, int lastBid, int cur, bool any,
                 int s0, int s1, double w, const std::string& h) {
  int nBids = 2 * sides;  // bid id = (quantity-1)*sides + (face-1)
  int nA = nBids - (lastBid + 1) + (any ? 1 : 0);
  int die = cur == 0 ? d0 : d1;
  int x = g.infoset(cur, std::to_string(die) + ":" + h, nA, cur == 0 ? s0 : s1);
  int v = g.addNode(cur == 0 ? 1 : 2); g.iset[v] = x;
  std::vector<int> ch;
  for (int a = 0; a < nA; a++) {
    int s = g.P[cur].seq0[x] + a;
    int n0 = cur == 0 ? s : s0, n1 = cur == 1 ? s : s1;
    bool liar = any && a == nA - 1;
    if (liar) {
      int quantity = lastBid / sides + 1, face = lastBid % sides + 1;
      int count = 0;
      for (int d : {d0, d1}) if (d == face || d == sides) count++;
      bool bidTrue = count >= quantity;
      int bidder = 1 - cur;
      int winner = bidTrue ? bidder : cur;
      ch.push_back(g.terminal(winner == 0 ? 1.0 : 0.0, n0, n1, w));
    } else {
      int bid = lastBid + 1 + a;
      ch.push_back(build(g, sides, d0, d1, bid, 1 - cur, true, n0, n1, w, h + "," + std::to_string(bid)));
    }
  }
  g.setChildren(v, ch);
  return v;
}
inline Game make(int sides) {
  Game g; g.name = "liars" + std::to_string(sides); g.utilLo = -1; g.utilHi = 1;
  int root = g.addNode(0);
  std::vector<int> ch; std::vector<double> pr;
  double w = 1.0 / (sides * sides);
  for (int d0 = 1; d0 <= sides; d0++)
    for (int d1 = 1; d1 <= sides; d1++) {
      ch.push_back(build(g, sides, d0, d1, -1, 0, false, 0, 0, w, "")); pr.push_back(w);
    }
  g.setChildren(root, ch, &pr);
  return g;
}
}  // namespace liars

inline Game makeGame(const std::string& name) {
  if (name == "kuhn") return kuhn::make();
  if (name == "leduc") return leduc::make();
  if (name.rfind("liars", 0) == 0) return liars::make(std::atoi(name.c_str() + 5));
  std::fprintf(stderr, "unknown game %s\n", name.c_str()); std::exit(2);
}
