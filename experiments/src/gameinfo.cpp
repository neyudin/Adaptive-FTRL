// gameinfo.cpp -- sizes of the benchmark games: information sets, actions,
// terminal labels (sequences that can be a player's last action), depth,
// root components, and the Nash gap of uniform play.
#include <set>
#include "efg.hpp"
int main(int argc, char** argv) {
  std::printf("game,player,infosets,actions,terminal_labels,max_depth,max_menu,root_sets,terminal_histories,nodes,uniform_gap,util_range\n");
  for (int i = 1; i < argc; i++) {
    Game g = makeGame(argv[i]);
    double ug = nashGap(g, uniformPlan(g.P[0]), uniformPlan(g.P[1]));
    for (int p = 0; p < 2; p++) {
      std::set<int> last; for (auto& t : g.terms) last.insert(p == 0 ? t.s0 : t.s1);
      last.erase(0);
      int roots = 0; for (int x = 0; x < g.P[p].nI; x++) roots += g.P[p].par[x] == 0;
      std::printf("%s,%d,%d,%d,%zu,%d,%d,%d,%zu,%zu,%.6f,%g\n", argv[i], p, g.P[p].nI, g.P[p].totalActions(), last.size(),
                  g.P[p].maxDepth, g.P[p].maxAct, roots, g.terms.size(), g.kind.size(), ug, g.utilHi - g.utilLo);
    }
  }
}
