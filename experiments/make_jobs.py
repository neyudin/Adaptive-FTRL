#!/usr/bin/env python3
"""Write the job lists of all fixed-budget experiments to jobs/*.txt.

Every line is one run of bin/selfplay or bin/layered. Budgets are separate runs
because every method takes the number of episodes T as an input. The lists are
executed by protocol.py, which also runs the three adaptive budget searches.
"""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(HERE, "jobs"), exist_ok=True)
GAMES = ["kuhn", "leduc", "liars4"]
METHODS = ["da", "adaptive", "ixomd", "balanced"]


def write(name, lines):
    with open(os.path.join(HERE, "jobs", name), "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"{name}: {len(lines)} runs")


# --- benchmarks with the parameters prescribed by each method's theorem
bench = []
for T in (10**4, 10**5, 10**6):
    for game in GAMES:
        for seed in range(1, 6):
            for m in METHODS:
                bench.append(f"./bin/selfplay {game} {m} {T} {seed} per_decade=2")
for seed in range(1, 6):
    for m in METHODS:
        bench.append(f"./bin/selfplay kuhn {m} 10000000 {seed} per_decade=2")
write("bench.txt", bench)

# --- sensitivity to constant-factor changes of the prescribed parameters
# Every method has one rate and one exploration offset. eta_mult multiplies the
# learning rate. gamma_mult scales the resulting offset. For DA-FTRL that
# offset already includes eta_mult through eta_t(e). The offset grid is the
# same for all methods; the rate grids are centered where each method does best.
RATE = {
    "da": ["0.25", "1", "4", "16"],
    "adaptive": ["0.0625", "0.25", "1", "4", "16"],
    "ixomd": ["1", "4", "16", "64", "256"],
    "balanced": ["0.25", "1", "4", "16"],
}
OFFSET = ["0.000244140625", "0.00390625", "0.0625", "1"]   # 1/4096, 1/256, 1/16, 1
tune = []
for game in GAMES:
    for seed in range(1, 4):
        for m in METHODS:
            for e in RATE[m]:
                for g in OFFSET:
                    tune.append(f"./bin/selfplay {game} {m} 100000 {seed} per_decade=1 eta_mult={e} gamma_mult={g}")
write("tune.txt", tune)

# At 10^6 episodes: the full grids for the two path-update methods; for DA-FTRL,
# whose runs cost about a hundred times more, the full grid on Kuhn poker and a
# subgrid on the two larger games.
tune6 = []
for game in GAMES:
    for seed in range(1, 4):
        for m in ("adaptive", "ixomd"):
            for e in RATE[m]:
                for g in OFFSET:
                    tune6.append(f"./bin/selfplay {game} {m} 1000000 {seed} per_decade=1 eta_mult={e} gamma_mult={g}")
        rates = RATE["da"] if game == "kuhn" else ["1", "4"]
        offsets = OFFSET if game == "kuhn" else OFFSET[:3]
        for e in rates:
            for g in offsets:
                tune6.append(f"./bin/selfplay {game} da 1000000 {seed} per_decade=1 eta_mult={e} gamma_mult={g}")
write("tune_1e6.txt", tune6)

# --- ablations of depth-adaptive FTRL
abl = []
for game in GAMES:
    for seed in range(1, 6):
        abl.append(f"./bin/selfplay {game} da 100000 {seed} per_decade=1 unit_prior=1")
        abl.append(f"./bin/selfplay {game} da 100000 {seed} per_decade=1 kappa=-1")
for seed in range(1, 6):
    abl.append(f"./bin/selfplay kuhn da 1000000 {seed} per_decade=1 unit_prior=1")
    abl.append(f"./bin/selfplay kuhn da 1000000 {seed} per_decade=1 kappa=-1")
write("ablate.txt", abl)

pool = []
for signals in (1, 4, 16, 64, 256):
    for seed in range(1, 6):
        for pooled in (1, 0):
            pool.append(f"./bin/layered pool 2 da 20000 {seed} per_decade=1 signals={signals} pooled={pooled}")
write("pool.txt", pool)

# --- continue-or-exit game: fixed budgets at H = 16
comb = []
for T in (1000, 4000, 16000, 64000, 256000, 1024000):
    for seed in range(1, 6):
        for m in ("da", "daterm", "adaptive", "ixomd", "balanced"):
            comb.append(f"./bin/layered comb 16 {m} {T} {seed} per_decade=1")
write("comb_budgets.txt", comb)

# --- larger budgets on the two larger card games: the two path-update methods at 10^7 and
#     10^8 episodes (10^8 episodes cost them about as much computation as 10^6 episodes cost
#     DA-FTRL), and DA-FTRL at 10^7 episodes (about a quarter of an hour per run)
large = []
for T in (10**7, 10**8):
    for game in ("leduc", "liars4"):
        for seed in range(1, 6):
            for m in ("adaptive", "ixomd"):
                large.append(f"./bin/selfplay {game} {m} {T} {seed} per_decade=1")
for game in ("leduc", "liars4"):
    for seed in range(1, 6):
        large.append(f"./bin/selfplay {game} da {10**7} {seed} per_decade=1")
write("large_budgets.txt", large)

# --- per-episode cost on trees of increasing size
timing = []
for game in ("kuhn", "liars3", "leduc", "liars4", "liars5"):
    for m in METHODS:
        timing.append(f"./bin/selfplay {game} {m} 100000 1 per_decade=1")
write("timing.txt", timing)
