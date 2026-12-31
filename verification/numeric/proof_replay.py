#!/usr/bin/env python3
"""Replays the regret analysis (Appendix B) on simulated runs of Algorithm 1.

    python proof_replay.py --check replay.csv
    python proof_replay.py --simulator /path/to/layered --out /path/to/new.csv

The simulation mode runs layered with audit=1 on games in which
the reach of every action is known. For every run the script checks

  * Lemma 9:  estimated regret <= stability + penalty + (T+1) * (largest solver certificate);
  * Lemma 8:  n_{s+1}(e) <= 2 P_s(e) + min(varsigma_j, 3T/2) at every visit (count_margin <= 0);
  * the shift c is below every offset g_t(e) (ratio >= 1);
  * the realized regret is below the bound of Proposition 12.

The first test is deterministic. The count bound, the shift comparison and the regret
guarantee use high-probability events. The archived sample satisfies all four.
"""
import argparse
import csv
import math
from pathlib import Path
import subprocess

CASES = [
    ("comb", 4, "da", []), ("comb", 8, "da", []), ("comb", 8, "daterm", []), ("comb", 16, "daterm", []),
    ("rootrep", 4, "da", []), ("rootrep", 8, "da", []), ("late", 8, "da", []), ("rootterm", 8, "daterm", []),
    ("pool", 2, "da", ["signals=16", "pooled=0"]), ("pool", 2, "da", ["signals=16", "pooled=1"]),
    ("pool", 2, "daterm", ["signals=64", "pooled=1"]), ("comb", 8, "da", ["kappa=-1"]), ("late", 8, "da", ["kappa=0.25"]),
]


BUDGETS = (300, 3000, 30000)
KEY = ("game", "H", "method", "options", "T", "seed")
VALUES = ("regret", "bound", "est_regret", "stability", "penalty",
          "count_margin", "min_offset_over_shift", "max_residual")
FLAGS = ("lemma9", "lemma8_counts", "shift_below_offset", "regret_below_bound")


def cases(seeds):
    for game, depth, method, options in CASES:
        for budget in BUDGETS:
            for seed in range(1, seeds + 1):
                yield game, depth, method, " ".join(options), budget, seed


def tests(f, budget):
    if set(f) != set(VALUES) or not all(math.isfinite(v) for v in f.values()):
        raise ValueError(f"Incomplete or nonfinite proof diagnostics: {f}")
    if min(f[k] for k in ("stability", "penalty", "max_residual", "regret")) < 0:
        raise ValueError("Negative cost or residual")
    if f["stability"] + f["penalty"] <= 0 or f["bound"] <= 0:
        raise ValueError("Nonpositive denominator in the reported ratios")
    slack = (budget + 1) * f["max_residual"]
    return dict(zip(FLAGS, (
        f["est_regret"] <= f["stability"] + f["penalty"] + slack + 1e-9,
        f["count_margin"] <= 1e-9,
        f["min_offset_over_shift"] >= 1 - 1e-12,
        f["regret"] <= f["bound"],
    )))


def archived(path):
    expected = {tuple(map(str, key)) for key in cases(10)}
    rows = []
    with path.open(encoding="utf-8", newline="") as stream:
        data = csv.DictReader(stream)
        if data.fieldnames != list(KEY + VALUES + FLAGS):
            raise ValueError("Unexpected proof diagnostics header")
        for row in data:
            key = tuple(row[k] for k in KEY)
            if key not in expected or None in row:
                raise ValueError(f"Duplicate or unexpected record: {key}")
            expected.remove(key)
            f = {k: float(row[k]) for k in VALUES}
            actual = tests(f, int(row["T"]))
            if not all(actual.values()) or any(row[k] != str(actual[k]) for k in FLAGS):
                raise ValueError(f"Inconsistent stored diagnostics: {key}")
            rows.append({**f, **actual})
    if expected:
        raise ValueError(f"Missing {len(expected)} proof diagnostics records")
    return rows


def simulate(program, seeds):
    for game, depth, method, options, budget, seed in cases(seeds):
        key = game, depth, method, options, budget, seed
        cmd = [str(program.resolve()), game, str(depth), method, str(budget), str(seed),
               "per_decade=1", "audit=1", *options.split()]
        result = subprocess.run(cmd, capture_output=True, text=True, check=True)
        line, = (s for s in result.stdout.splitlines() if s.startswith("audit,"))
        fields = line.split(",")
        if fields[1:6] != cmd[1:6] or len(fields) != 6 + len(VALUES):
            raise ValueError(f"Unexpected audit line: {line}")
        f = {k: float(v) for k, v in (kv.split("=") for kv in fields[6:])}
        yield dict(zip(KEY, key), **f, **tests(f, budget))


def report(rows, check=False):
    n = len(rows)
    print(f"{n} runs")
    for name in FLAGS:
        print(f"  {name:22s} holds in {sum(r[name] for r in rows)} of {n} runs")
    ratio = max(r["est_regret"] / (r["stability"] + r["penalty"]) for r in rows)
    bound = max(r["regret"] / r["bound"] for r in rows)
    print(f"  largest ratio est_regret/(stability+penalty): {ratio:.6f}")
    print(f"  largest ratio regret/bound: {bound:.6f}")
    if check and (ratio > 0.88 or bound > 0.01):
        raise ValueError("The archived ratios exceed those in Appendix I")
    if any(not r["lemma9"] for r in rows):
        raise ValueError("The deterministic FTRL inequality failed")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", type=Path, help="verify the archived run diagnostics")
    mode.add_argument("--simulator", type=Path, help="path to the compiled layered simulator")
    ap.add_argument("--seeds", type=int, default=10)
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    if args.check is not None:
        if args.out is not None or args.seeds != 10:
            ap.error("Use --seeds and --out only with --simulator.")
        report(archived(args.check), check=True)
        return
    if not args.out or args.seeds < 1:
        ap.error("A fresh replay requires --out and a positive seed count.")
    root = Path(__file__).resolve().parents[2]
    if root in args.out.resolve().parents:
        ap.error("Choose an output path outside the source tree.")
    rows = list(simulate(args.simulator, args.seeds))
    args.out.parent.mkdir(exist_ok=True, parents=True)
    with args.out.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=KEY + VALUES + FLAGS, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    report(rows)


if __name__ == "__main__":
    main()
