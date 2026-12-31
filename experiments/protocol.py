"""Match the submitted data and new runs to the same experimental protocol."""

import csv
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from math import floor, isclose, isfinite
from pathlib import Path
import shlex
import subprocess

HERE = Path(__file__).resolve().parent
FIXED = ("bench", "comb_budgets", "ablate", "pool", "timing", "tune", "tune_1e6", "large_budgets")
METHODS = ("da", "adaptive", "ixomd", "balanced")
GAMES = ("kuhn", "liars3", "leduc", "liars4", "liars5", "liars6")
PROFILES = list(product((2, 4, 8, 16, 32), METHODS))
SEARCH = {
    "profile_rootrep": ("rootrep", PROFILES),
    "profile_late": ("late", PROFILES),
    "comb_search": ("comb", list(product((4, 8, 16, 32), (*METHODS, "daterm")))
                    + [(64, "daterm"), (128, "daterm"), (64, "adaptive")]),
}
CARD = "game,method,T,seed,t,gap,gap_util,train_sec,residual,solver_steps,eta_mult,gamma_mult,kappa,rho"
LAYERED = ("game,H,method,T,seed,t,gap,train_sec,residual,solver_steps,sequences,eta_mult,"
           "gamma_mult,kappa,rho,pooled,unit_prior,signals,eps")
FIELDS = {"selfplay": CARD.split(","), "layered": LAYERED.split(",")}


def fixed_jobs(name):
    path = HERE / "jobs" / (name + ".txt")
    return [shlex.split(line) for line in path.read_text().splitlines() if line.strip()]


def job_key(args):
    """Match the columns and six significant digits printed by the original simulator."""
    exe = Path(args[0]).stem
    if exe not in FIELDS:
        raise ValueError(f"Unknown program {exe}")
    if exe == "selfplay":
        game, method, budget, seed = args[1:5]
        tail = args[5:]
    else:
        game, horizon, method, budget, seed = args[1:6]
        tail = args[6:]
    opts = dict(arg.split("=", 1) for arg in tail)
    key = dict(game=game, method=method, T=budget, seed=seed)
    for param in ("eta_mult", "gamma_mult", "kappa", "rho"):
        key[param] = format(float(opts.get(param, 1)), ".6g")
    if exe == "layered":
        key.update(H=horizon, pooled=opts.get("pooled", "1"), unit_prior=opts.get("unit_prior", "0"),
                   signals=opts.get("signals", "4" if game == "pool" else "0"), eps=format(float(opts.get("eps", 1/16)), ".6g"))
    return key


def checkpoints(args):
    budget = int(job_key(args)["T"])
    density = int(next((a.split("=")[1] for a in args if a.startswith("per_decade=")), "4"))
    if density < 1 or budget < 1:
        raise ValueError("The episode budget and checkpoint density must be positive")
    times = []
    k = 0
    while (t := floor(10 ** (k / density) + 0.5)) < budget:
        if not times or times[-1] < t:
            times.append(t)
        k += 1
    return times + [budget]


def validate(args, rows, final_only=False):
    """Require the exact seed, method, parameters and complete checkpoint sequence."""
    expected = job_key(args)
    times = checkpoints(args)
    columns = set(FIELDS[Path(args[0]).stem])
    if any(set(r) != columns or any(v is None or v == "" for v in r.values()) for r in rows):
        raise ValueError(f"Malformed CSV record for {args}")
    if [int(r["t"]) for r in rows] != (times[-1:] if final_only else times):
        raise ValueError(f"Missing or duplicate checkpoints for {args}")
    previous = (0.0, 0.0, 0)
    for row in rows:
        if any(row[k] != v for k, v in expected.items()):
            raise ValueError(f"Unexpected parameters for {args}")
        if not all(isfinite(float(v)) for k, v in row.items() if k not in ("game", "method")):
            raise ValueError(f"Nonfinite result for {args}")
        elapsed, residual, steps = float(row["train_sec"]), float(row["residual"]), int(row["solver_steps"])
        if any(v < start for v, start in zip((elapsed, residual, steps), previous)):
            raise ValueError(f"Invalid cumulative time, certificate or step count for {args}")
        previous = (elapsed, residual, steps)
        if residual > 1e-7:
            raise ValueError(f"Solver tolerance exceeded for {args}")
        gap = float(row["gap"])
        if not -1e-10 <= gap <= float(row.get("H", 1)) + 1e-10:
            raise ValueError(f"Gap outside the payoff range for {args}")
        if "gap_util" in row:
            span = {"kuhn": 4, "leduc": 26}.get(row["game"], 2)
            if not isclose(float(row["gap_util"]), gap * span, rel_tol=2e-9, abs_tol=1e-10):
                raise ValueError(f"Inconsistent payoff units for {args}")
        else:
            h = int(row["H"])
            size = {"comb": h * (h + 3) // 2, "pool": 2 * (int(row["signals"]) + 1)}.get(
                row["game"], 2 * h)
            if int(row["sequences"]) != size:
                raise ValueError(f"Wrong number of action sequences for {args}")


def simulate(args):
    exe = Path(args[0]).stem
    if exe not in FIELDS:
        raise ValueError(f"Unknown program {exe}")
    cmd = [str(HERE / "bin" / exe), *args[1:], "header=1"]
    data = subprocess.run(cmd, cwd=HERE, check=True, text=True, stdout=subprocess.PIPE)
    reader = csv.DictReader(data.stdout.splitlines())
    if reader.fieldnames != FIELDS[exe]:
        raise ValueError(f"Unexpected simulator header for {args}")
    rows = list(reader)
    validate(args, rows)
    return rows


class Batch:
    """Store complete runs atomically. A restart reads the CSV itself."""

    def __init__(self, directory, name, example, *, run=False, search=False):
        self.path = directory / (name + ".csv")
        self.keys = tuple(job_key(example))
        self.fields = FIELDS[Path(example[0]).stem]
        self.rows = defaultdict(list)
        self.search = search
        self.run = run
        self.expected = set()
        if self.path.exists() or not run:
            with self.path.open(newline="") as f:
                data = csv.DictReader(f)
                if data.fieldnames != self.fields:
                    raise ValueError(f"{self.path}: wrong columns")
                for row in data:
                    self.rows[tuple(row[k] for k in self.keys)].append(row)

    def write(self):
        tmp = self.path.with_suffix(".tmp")
        with tmp.open("w", newline="") as f:
            writer = csv.DictWriter(f, self.fields, lineterminator="\n")
            writer.writeheader()
            for key in sorted(self.rows):
                writer.writerows(self.rows[key])
        tmp.replace(self.path)

    def request(self, jobs, workers):
        keys = [tuple(job_key(job).values()) for job in jobs]
        if len(set(keys)) != len(keys) or not self.expected.isdisjoint(keys):
            raise ValueError(f"{self.path}: duplicate job")
        self.expected.update(keys)
        todo = []
        for key, job in zip(keys, jobs):
            if key in self.rows:
                validate(job, self.rows[key], self.search)
            elif not self.run:
                raise ValueError(f"{self.path}: missing run {key}")
            else:
                todo.append((key, job))
        if todo:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                outputs = pool.map(simulate, (j for _, j in todo))
                for index, ((key, _), rows) in enumerate(zip(todo, outputs), 1):
                    self.rows[key] = rows[-1:] if self.search else rows
                    self.write()
                    if index % 10 == 0 or index == len(todo):
                        print(f"{self.path.name}: {index}/{len(todo)} new runs", flush=True)
        return [float(self.rows[k][-1]["gap"]) for k in keys]

    def finish(self):
        extra = self.rows.keys() - self.expected
        if extra:
            raise ValueError(f"{self.path}: unexpected run {next(iter(extra))}")
        worst = max(float(r["residual"]) for rows in self.rows.values() for r in rows)
        print(f"{self.path.name}: {len(self.rows)} runs, max certificate {worst:.3g}")
        return len(self.rows)


def protocol(directory, *, run=False, workers=2):
    total = 0
    for name in FIXED:
        jobs = fixed_jobs(name)
        batch = Batch(directory, name, jobs[0], run=run)
        batch.request(jobs, 1 if name == "timing" else workers)
        total += batch.finish()
    for name, (game, cases) in SEARCH.items():
        batch = None
        for horizon, method in cases:
            budget = 250
            while budget <= 64_000_000:
                jobs = [["./bin/layered", game, str(horizon), method, str(budget), str(seed),
                         "per_decade=1", "eps=0.0625"] for seed in range(1, 6)]
                if batch is None:
                    batch = Batch(directory, name, jobs[0], search=True, run=run)
                gaps = batch.request(jobs, workers)
                if sum(gaps) / len(gaps) <= 1/16:
                    break
                budget *= 2
            else:
                raise ValueError(f"Target was not reached for {game}, H={horizon}, {method}")
        total += batch.finish()
    with (directory / "gameinfo.csv").open(newline="") as f:
        sizes = [(r["game"], int(r["player"])) for r in csv.DictReader(f)]
    if sorted(sizes) != sorted(product(GAMES, range(2))):
        raise ValueError("Incomplete game sizes")
    print(f"Checked {total} runs, including all three budget searches.")
    return total


if __name__ == "__main__":
    protocol(HERE / "data")
