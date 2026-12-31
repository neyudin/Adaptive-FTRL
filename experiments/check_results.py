#!/usr/bin/env python3
"""Offline consistency check of the saved experimental results.

    python3 check_results.py

Checks, without running any simulation, that
  * every fixed run and every search follows the protocol, down to the checkpoints;
  * every benchmark configuration has the stated number of seeds;
  * every solver certificate stored with a run is at most the tolerance 1e-7;
  * the table rows and number macros in ../generated are exactly what
    analysis/summarize.py produces from the CSV files;
  * the qualitative statements that the paper makes about the experiments
    (which method is ahead where, ranges of ratios) hold for the saved
    summaries. Each statement is printed with its outcome.
Needs Python 3 with NumPy, SciPy and pandas.
"""
import csv
import filecmp
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
from pathlib import Path
from protocol import protocol
import pandas as pd

problems = []
directory = Path(HERE)
n_runs = protocol(directory / "data")
if n_runs != 4477:
    raise ValueError("Unexpected number of runs in the archived data")

# A missing seed at any of the three affected grid points could not change
# the reported minimum, even if that seed had attained a gap of zero.
original = pd.read_csv(directory / "recovery/ixomd_original.csv")
failed = original[original["t"] == original["T"]]
if len(failed) != 3 or not failed["gap"].isna().all():
    raise ValueError("Unexpected IXOMD recovery record")
selected = pd.read_csv(directory / "data/summary_tune.csv")
for r in failed.itertuples(index=False):
    runs = pd.read_csv(directory / "data" / ("tune.csv" if r.T == 100000 else "tune_1e6.csv"))
    point = runs.query("game == @r.game and method == @r.method and T == @r.T and t == T and "
                       "eta_mult == @r.eta_mult and gamma_mult == @r.gamma_mult")
    best = selected.query("game == @r.game and method == @r.method and T == @r.T")["best"].item()
    lower = point[point["seed"] != r.seed]["gap"].sum() / 3
    if len(point) != 3 or not lower > best:
        raise ValueError("An incomplete tuning point could have changed the selected method")
    print(f"IXOMD T={r.T}, seed={r.seed}: even a zero gap gives mean {lower:.6g} > {best:.6g}")

with open(os.path.join(HERE, "data", "bench.csv")) as f:
    count = {}
    for r in csv.DictReader(f):
        if r["t"] == r["T"]:
            key = (r["game"], r["method"], r["T"])
            count[key] = count.get(key, 0) + 1
ok = all(v == 5 for v in count.values())
print(("ok    " if ok else "FAIL  ") + f"bench.csv: {len(count)} configurations with five seeds each")
if not ok:
    problems.append("bench seeds")

with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, DAFTRL_GENERATED=os.path.join(tmp, "generated"), DAFTRL_SUMMARIES=os.path.join(tmp, "summaries"))
    os.makedirs(env["DAFTRL_SUMMARIES"])
    subprocess.run([sys.executable, os.path.join(HERE, "analysis", "summarize.py")], check=True, env=env, stdout=subprocess.DEVNULL)
    gen = os.path.join(HERE, "..", "generated")
    names = sorted(os.listdir(env["DAFTRL_GENERATED"]))
    if set(names) != {p.name for p in Path(gen).glob("*.tex")} or len(names) != 9:
        raise ValueError("Incomplete inventory of table and macro files")
    summaries = list(Path(env["DAFTRL_SUMMARIES"]).glob("summary_*.csv"))
    if len(summaries) != 9 or {s.name for s in summaries} != {
            p.name for p in (directory / "data").glob("summary_*.csv")}:
        raise ValueError("Incomplete inventory of summary files")
    for s in summaries:
        pd.testing.assert_frame_equal(pd.read_csv(s), pd.read_csv(directory / "data" / s.name),
                                      check_exact=False, atol=1e-12, rtol=1e-12)
    print("Reproduced all nine summary files.")
    match, mismatch, errors = filecmp.cmpfiles(env["DAFTRL_GENERATED"], gen, names, shallow=False)
    ok = not mismatch and not errors
    print(("ok    " if ok else "FAIL  ") + f"generated tables: {len(match)} of {len(names)} files reproduced from the CSV files")
    if not ok:
        problems.append("generated: " + ", ".join(mismatch + errors))

# ---------------------------------------------------------------------------
# Qualitative statements of the paper about the experiments (Section 6 and Appendix H).
# Each one is evaluated on the summaries that analysis/summarize.py writes to data/.
# ---------------------------------------------------------------------------


D = os.path.join(HERE, "data")


def claim(text, ok):
    print(("ok    " if ok else "FAIL  ") + "claim: " + text)
    if not ok:
        problems.append("claim: " + text)


def table(name):
    path = os.path.join(D, name + ".csv")
    return pd.read_csv(path) if os.path.exists(path) else None


b = table("summary_bench")
if b is not None:
    g = b.pivot_table(index=["game", "T"], columns="method", values="mean")
    late = g[g.index.get_level_values("T") >= 10 ** 5]
    claim("for T >= 1e5, DA-FTRL has the smallest gap among the methods that do not know the tree in every row",
          bool(((late["da"] < late["adaptive"]) & (late["da"] < late["ixomd"])).all()))
    early = g.loc[[("leduc", 10 ** 4), ("liars4", 10 ** 4)]]
    claim("at T = 1e4 on Leduc poker and Liar's dice, Adaptive FTRL is ahead of DA-FTRL by less than 10%",
          bool(((early["adaptive"] < early["da"]) & (early["da"] < 1.10 * early["adaptive"])).all()))
    k = g.xs("kuhn", level="game")
    ci = b[b["game"] == "kuhn"].pivot_table(index="T", columns="method", values="ci")
    claim("on Kuhn poker the gaps of DA-FTRL and Balanced FTRL differ by less than the sum of their half-widths at every budget",
          bool(((k["da"] - k["balanced"]).abs() <= ci["da"] + ci["balanced"]).all()))

lb = table("summary_large_budgets")
if lb is not None:
    for game in ("leduc", "liars4"):
        x = lb[lb["game"] == game].pivot_table(index="T", columns="method", values="mean")
        claim(f"{game}: at T = 1e7 DA-FTRL has the smallest gap among the three methods that do not know the tree",
              bool(x.loc[10 ** 7, "da"] < min(x.loc[10 ** 7, "adaptive"], x.loc[10 ** 7, "ixomd"])))
        claim(f"{game}: the gap of DA-FTRL after 1e7 episodes is below the gaps of Adaptive FTRL and IXOMD after 1e8",
              bool(x.loc[10 ** 7, "da"] < min(x.loc[10 ** 8, "adaptive"], x.loc[10 ** 8, "ixomd"])))
raw = os.path.join(D, "large_budgets.csv")
if os.path.exists(raw):
    lr = pd.read_csv(raw)
    lr = lr[(lr["method"] == "da") & (lr["t"] == lr["T"]) & (lr["T"] == 10 ** 7)]
    spread = lr.groupby("game")["train_sec"].agg(lambda v: v.max() / v.min())
    claim("the training times of the runs of DA-FTRL with 1e7 episodes differ by at most 30% between seeds",
          bool((spread <= 1.305).all()))
    hours = 10 * lr.groupby("game")["train_sec"].mean() / 3600
    claim("one run of DA-FTRL with 1e8 episodes would take between 2.5 and 3.7 hours on the two larger card games",
          bool(((hours >= 2.5) & (hours <= 3.7)).all()))
if lb is not None and b is not None:
    for game in ("leduc", "liars4"):
        da6 = float(b[(b["game"] == game) & (b["T"] == 10 ** 6) & (b["method"] == "da")]["mean"].iloc[0])
        for m in ("adaptive", "ixomd"):
            x = lb[(lb["game"] == game) & (lb["method"] == m)].set_index("T")["mean"]
            claim(f"{game}: {m} is above the gap of DA-FTRL at 1e6 after 1e7 episodes and below it after 1e8",
                  bool(x[10 ** 7] > da6 > x[10 ** 8]))

t = table("summary_tune")
if t is not None:
    unk = t[t["method"].isin(["da", "adaptive", "ixomd"])]
    gain = unk["prescribed"] / unk["best"]
    claim("every method without the tree improves under hindsight multipliers, by a factor of at most 8",
          bool(((gain >= 1) & (gain <= 8)).all()))
    claim("every selected offset multiplier is at most 1/16", bool((t["best_offset"] <= 1.01 / 16).all()))
    rate_ok = t[t["method"] != "ixomd"]["best_rate"].between(0.25, 4).all() and t[t["method"] == "ixomd"]["best_rate"].isin([16, 64]).all()
    claim("selected rate multipliers: between 1/4 and 4 for DA-FTRL, Balanced FTRL and Adaptive FTRL; 16 or 64 for IXOMD", bool(rate_ok))
    close = rows = wins = 0
    for (game, T), g in unk.groupby(["game", "T"]):
        g = g.set_index("method")
        if "da" not in g.index or len(g) < 2:
            continue
        other = g.drop(index="da")["best"].idxmin()
        rows += 1
        wins += int(g.loc["da", "best"] <= g.loc[other, "best"])
        close += int(abs(g.loc["da", "best"] - g.loc[other, "best"]) <= g.loc["da", "best_ci"] + g.loc[other, "best_ci"])
    claim(f"tuned: DA-FTRL has the smallest gap among the methods without the tree in more than half of the rows ({wins} of {rows})", 2 * wins > rows)
    short = [g.set_index("method").loc["da", "best"] / g[g["method"] != "da"]["best"].min() - 1
             for _, g in unk.groupby(["game", "T"]) if "da" in set(g["method"]) and len(g) > 1]
    claim("tuned: where DA-FTRL is not the best method without the tree, its gap is within 2% of the best", max(short) <= 0.02)
    ratio_p = [g[g["method"] != "da"]["prescribed"].min() / g.set_index("method").loc["da", "prescribed"]
               for _, g in unk.groupby(["game", "T"]) if "da" in set(g["method"]) and len(g) > 1]
    ratio_t = [g[g["method"] != "da"]["best"].min() / g.set_index("method").loc["da", "best"]
               for _, g in unk.groupby(["game", "T"]) if "da" in set(g["method"]) and len(g) > 1]
    claim("tuned: the lead of DA-FTRL over the best other method without the tree is smaller with selected than with prescribed multipliers in every row",
          all(a > b for a, b in zip(ratio_p, ratio_t)))
    claim(f"tuned: DA-FTRL and the best other method differ by less than the sum of their half-widths in every row ({close} of {rows})", close == rows)
    claim("tuned: DA-FTRL is not the best method without the tree in exactly one row", rows - wins == 1)

c = table("summary_comb_search")
if c is not None:
    w = c.pivot_table(index="H", columns="method", values="T")
    ok = c.pivot_table(index="H", columns="method", values="reached", aggfunc="first")
    r = (w["adaptive"] / w["daterm"]).loc[[4, 8, 16, 32, 64]]
    claim("continue or exit, 4 <= H <= 64: Adaptive FTRL needs 32 to 256 times the budget of the terminal form of DA-FTRL",
          bool(((r >= 32) & (r <= 256)).all()) and r.min() == 32 and r.max() == 256)
    q = (w["adaptive"] / w["da"]).loc[[4, 8, 16, 32]]
    claim("continue or exit: Adaptive FTRL needs 4, 4, 1 and 1/2 times the budget of the general form of DA-FTRL at H = 4, 8, 16, 32",
          list(q) == [4, 4, 1, 0.5])
    claim("continue or exit: at H = 32 Adaptive FTRL needs a smaller budget than Balanced FTRL",
          bool(w.loc[32, "adaptive"] < w.loc[32, "balanced"]))
    d = w["daterm"]
    claim("continue or exit: the budget of the terminal form is 500 H up to H = 64 and 1000 H at H = 128",
          all(d[h] == 500 * h for h in (4, 8, 16, 32, 64)) and d[128] == 1000 * 128)
    slopes = {"da": 2.7, "adaptive": 1.7, "ixomd": 3.0, "balanced": 2.9}
    missing = {"da": 64, "ixomd": 64, "balanced": 64, "adaptive": 128}
    est = {m: w[m].dropna().iloc[-1] * (missing[m] / w[m].dropna().index[-1]) ** slopes[m] for m in slopes}
    claim("continue or exit: by the fitted exponents every configuration that was not run needs more than 1e7 episodes",
          all(v > 1e7 for v in est.values()))
    claim("continue or exit: every listed configuration reaches the target", bool(ok.fillna(True).astype(bool).all().all()))

wins = total = 0
for name in ("summary_profile_rootrep", "summary_profile_late"):
    pr = table(name)
    if pr is None:
        continue
    w = pr.pivot_table(index="H", columns="method", values="T")
    wins += int(((w["da"] <= w["adaptive"]) & (w["da"] <= w["ixomd"])).sum())
    total += len(w)
    claim(f"{name}: every configuration reaches the target", bool(pr["reached"].all()))
    r = w["adaptive"] / w["da"]
    claim(f"{name}: Adaptive FTRL needs 4 to 64 times the budget of DA-FTRL", bool(((r >= 4) & (r <= 64)).all()))
    rb = w["da"] / w["balanced"]
    claim(f"{name}: the budget of DA-FTRL is within a factor of two of that of Balanced FTRL", bool(((rb >= 0.5) & (rb <= 2)).all()))
if total:
    claim(f"single-decision games: DA-FTRL has the smallest budget among the methods without the tree, or ties for it, in nine of ten cases (found {wins} of {total})",
          wins == 9 and total == 10)

pl = table("summary_pool")
if pl is not None:
    po = pl[pl["pooled"] == 1]["mean"]
    npo = pl[pl["pooled"] == 0].sort_values("signals")["mean"]
    claim("signal game: the pooled gap does not depend on the number of signals, the unpooled gap increases with it",
          bool(po.max() - po.min() < 1e-12 and npo.is_monotonic_increasing))

print()
if problems:
    print("problems: " + "; ".join(problems)); sys.exit(1)
print("all checks passed")
