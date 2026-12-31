"""Check all printed gap intervals using exact arithmetic on the archived decimals.

No output from the main analysis is used as an input, apart from the LaTeX
cells we want to check. See Estimates.Student.rounding in Student.lean.
"""
import csv
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
GAMES = ("kuhn", "leduc", "liars4")
METHODS = ("da", "adaptive", "ixomd", "balanced")
# Strict bounds for the central 95% critical values, proved in Student.lean.
CRITICAL = {
    3: (Fraction("4.302652729749"), Fraction("4.302652729750")),
    5: (Fraction("2.776445105197"), Fraction("2.776445105198")),
}


def observations(*names):
    for name in names:
        with (ROOT / "experiments/data" / (name + ".csv")).open(newline="") as stream:
            for row in csv.DictReader(stream):
                if row["t"] == row["T"]:
                    yield row, 100 * Fraction(row["gap"])


def mean(values):
    return sum(values) / len(values)


def tolerance(s):
    return Fraction(1, 2 * 10 ** len(s.split(".")[1]))


def check(name, samples):
    table = (ROOT / "generated" / f"tab_{name}.tex").read_text(encoding="utf-8")
    cells = re.findall(r"(\d+\.\d+)\}?\\pm(\d+\.\d+)", table)
    if not cells or len(cells) != table.count(r"\pm"):
        raise ValueError(f"Could not parse every interval in {name}")
    for index, (pair, values) in enumerate(zip(cells, samples, strict=True), 1):
        n = len(values)
        if n != (3 if name == "tune" else 5):
            raise ValueError(f"{name}, cell {index}: unexpected sample size {n}")
        lo, hi = CRITICAL[n]
        center, width = map(Fraction, pair)
        mu = mean(values)
        if abs(mu - center) >= tolerance(pair[0]):
            raise ValueError(f"{name}, cell {index}: mean outside rounding interval")
        variance = sum((x - mu) ** 2 for x in values) / (n * (n - 1))
        d = tolerance(pair[1])
        # All printed half-widths exceed d. Squaring both endpoints preserves order.
        if not (width >= d and (width - d) ** 2 < lo ** 2 * variance
                and hi ** 2 * variance < (width + d) ** 2):
            raise ValueError(f"{name}, cell {index}: half-width outside rounding interval")
    return len(cells)


def game_key(row):
    return row["game"], int(row["T"]), row["method"]


def benchmark_samples(bench):
    for game in GAMES:
        for budget in (10_000, 100_000, 1_000_000, 10_000_000):
            for method in METHODS:
                if (game, budget, method) in bench:
                    yield bench[game, budget, method]


def large_samples(bench):
    for game in GAMES[1:]:
        for method in METHODS:
            for k in range(5, 9):
                if (game, 10 ** k, method) in bench:
                    yield bench[game, 10 ** k, method]


def tuning_samples(bench):
    grid = defaultdict(lambda: defaultdict(list))
    for row, value in observations("tune", "tune_1e6"):
        point = Fraction(row["eta_mult"]), Fraction(row["gamma_mult"])
        grid[game_key(row)][point].append(value)
    for game in GAMES:
        for budget in (100_000, 1_000_000):
            for method in METHODS:
                key = game, budget, method
                if key not in grid:
                    continue
                candidates = grid[key]
                # A reduced grid omits the prescribed point. Match seeds 1, 2 and 3.
                candidates.setdefault((1, 1), bench[key][:3])
                yield candidates[1, 1]
                yield min(candidates.values(), key=mean)


def ablation_samples(bench):
    runs = defaultdict(list)
    for row, value in observations("ablate"):
        runs[game_key(row), int(row["kappa"])].append(value)
    for game in GAMES:
        for budget in (100_000, 1_000_000):
            key = game, budget, "da"
            if (key, -1) in runs:
                yield bench[key]
                yield runs[key, -1]
                yield runs[key, 1]


def pool_samples():
    runs = defaultdict(list)
    for row, value in observations("pool"):
        runs[int(row["signals"]), int(row["pooled"])].append(value)
    for k in range(5):
        for pooled in (1, 0):
            yield runs[4 ** k, pooled]


def main():
    rows = defaultdict(dict)
    for row, value in observations("bench", "large_budgets"):
        key, seed = game_key(row), int(row["seed"])
        if seed in rows[key] or seed not in range(1, 6):
            raise ValueError(f"{key}: duplicate or unexpected seed {seed}")
        rows[key][seed] = value
    bench = {key: [group[i] for i in range(1, 6)] for key, group in rows.items()}
    for game in GAMES:
        for k in (5, 6, 7):
            gaps = [mean(bench[game, 10 ** k, m]) for m in METHODS[:3]]
            if gaps[0] >= min(gaps[1:]):
                raise ValueError(f"{game} at 10^{k}: the comparison in the abstract fails")
    count = sum((
        check("bench", benchmark_samples(bench)),
        check("large", large_samples(bench)),
        check("tune", tuning_samples(bench)),
        check("ablate", ablation_samples(bench)),
        check("pool", pool_samples()),
    ))
    if count != 136:
        raise ValueError(f"Expected 136 intervals, found {count}")
    print(f"Verified {count} printed means and intervals and all nine comparisons in the abstract.")


if __name__ == "__main__":
    main()
