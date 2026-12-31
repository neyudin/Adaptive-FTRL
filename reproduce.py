#!/usr/bin/env python3
"""Build and check the paper, experiments and proofs outside the source tree."""
import argparse
from hashlib import sha256
from importlib import metadata
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PY = [sys.executable, "-B"]
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1", LC_NUMERIC="C")
SOURCE = ROOT / "experiments"
FLAGS = ["-O3", "-std=c++17", "-ffp-contract=off", "-Wall", "-Wextra"]
CXX = os.environ.get("CXX", "c++")


def run(*args, cwd=ROOT, env=ENV, **kwargs):
    print("+", *args, flush=True)
    subprocess.run(args, check=True, cwd=cwd, env=env, **kwargs)


def outside(name):
    path = Path(name).expanduser().resolve()
    if path == ROOT or ROOT in path.parents:
        raise SystemExit("Choose an output path outside the source directory.")
    return path


def workspace(path, task):
    path = outside(path)
    path.mkdir(exist_ok=True, parents=True)
    marker = path / ".adaptive-ftrl"
    if not any(path.iterdir()):
        marker.write_text(task)
    if not marker.is_file() or marker.read_text() != task:
        raise SystemExit(f"Choose an empty directory or the same {task} workspace.")
    return path


TEXFLAGS = ["-interaction=nonstopmode", "-halt-on-error", "-file-line-error"]
MAIN = "Adaptive_FTRL"


def texenv():
    return dict(ENV, SOURCE_DATE_EPOCH=ENV.get("SOURCE_DATE_EPOCH", "1797292800"),
                FORCE_SOURCE_DATE="1", TZ="UTC")


def diagrams(dest):
    """Compile the TikZ sources in figures/src; the paper uses the copies in figures."""
    dest = outside(dest)
    dest.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory() as temp:
        work = Path(temp)
        shutil.copyfile(ROOT / "mathglyphs.tex", work / "mathglyphs.tex")
        (work / "figures/src").mkdir(parents=True)
        for file in (ROOT / "figures/src").glob("*.tex"):
            shutil.copyfile(file, work / "figures/src" / file.name)
        for diagram in sorted((work / "figures/src").glob("*.tex")):
            run("pdflatex", *TEXFLAGS, "-output-directory=..", diagram.name,
                cwd=diagram.parent, env=texenv())
            shutil.copyfile(work / "figures" / (diagram.stem + ".pdf"), dest / (diagram.stem + ".pdf"))
    print("Diagrams in", dest)


def paper(target):
    target = outside(target)
    if target.suffix.lower() != ".pdf":
        raise SystemExit("The output must be a PDF file.")
    missing = [p.name for p in (ROOT / "figures/src").glob("*.tex")
               if not (ROOT / "figures" / (p.stem + ".pdf")).is_file()]
    if missing:
        raise SystemExit("Compile these diagrams with the diagrams command and copy them "
                         "into figures: " + ", ".join(sorted(missing)))
    target.parent.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory() as temp:
        work = Path(temp)
        for pattern in ("*.tex", "*.bib", "*.sty", "*.bst"):
            for file in ROOT.glob(pattern):
                shutil.copyfile(file, work / file.name)
        # TeX must be able to write to the temporary directory
        # even when the source checkout is read-only.
        for folder, pattern in (("figures", "*.pdf"), ("generated", "*.tex")):
            (work / folder).mkdir(parents=True, exist_ok=True)
            for file in (ROOT / folder).glob(pattern):
                shutil.copyfile(file, work / folder / file.name)
        run("latexmk", "-norc", "-pdf", *TEXFLAGS, MAIN + ".tex", cwd=work, env=texenv())
        log = (work / (MAIN + ".log")).read_text(errors="replace")
        issues = [line for line in log.splitlines() if any(
            k in line for k in ("undefined references", "undefined citations",
                                "multiply defined", "Overfull", "Missing character:"))]
        if issues:
            raise SystemExit("\n".join(issues))
        shutil.copyfile(work / (MAIN + ".pdf"), target)
    print(target)


def lean(args):
    project = ROOT / "verification/lean"
    dest = workspace(args.out, "lean")
    for path in project.rglob("*"):
        rel = path.relative_to(project)
        if ".lake" in rel.parts or not path.is_file():
            continue
        if path.suffix not in (".lean", ".toml", ".json", ".py") and path.name != "lean-toolchain":
            continue
        out = dest / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        if not out.exists() or out.read_bytes() != path.read_bytes():
            shutil.copyfile(path, out)
    options = ["--batch", str(args.batch)] + (["--cached"] if args.cached else [])
    run(*PY, "build.py", *options, cwd=dest)


def prepare(dest, fresh):
    paths = [p for p in SOURCE.rglob("*") if p.is_file()
             and p.suffix in (".cpp", ".hpp", ".py", ".txt")]
    version = sha256()
    for p in sorted(paths):
        rel = p.relative_to(SOURCE)
        version.update(str(rel.as_posix()).encode())
        version.update(p.read_bytes())
    digest = version.hexdigest()
    record = dest / "source.sha256"
    if record.exists() and record.read_text() != digest:
        raise SystemExit("The simulator or protocol changed. Choose a fresh output directory.")
    record.write_text(digest)
    exp = dest / "experiments"
    for p in paths:
        out = exp / p.relative_to(SOURCE)
        out.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(p, out)
    (exp / "data").mkdir(exist_ok=True)
    (dest / "figures").mkdir(exist_ok=True)
    if not fresh:
        for p in (SOURCE / "data").glob("*.csv"):
            if not p.name.startswith("summary_"):
                shutil.copyfile(p, exp / "data" / p.name)
    return exp


def compile_simulator(exp):
    (exp / "bin").mkdir(exist_ok=True)
    for name in ("selfplay", "layered", "tests", "gameinfo"):
        run(CXX, *FLAGS,
            "src/" + name + ".cpp", "-o", "bin/" + name, cwd=exp)
    run(str(exp / "bin/tests"), cwd=exp)


def record_environment(dest, task):
    """Save enough information to compare runs on two machines."""
    info = {"task": task, "system": platform.system(), "machine": platform.machine(),
            "python": platform.python_version(), "source_sha256": (dest / "source.sha256").read_text()}
    if task != "analyze":
        compiler = subprocess.check_output([CXX, "--version"], text=True)
        info.update(compiler=compiler.splitlines()[0], flags=FLAGS)
    packages = {}
    for name in ("numpy", "scipy", "pandas", "matplotlib"):
        try:
            packages[name] = metadata.version(name)
        except metadata.PackageNotFoundError:
            pass
    info["packages"] = packages
    path = dest / "environment.json"
    if task == "simulate" and path.exists():
        previous = json.loads(path.read_text(encoding="utf-8"))
        for key in ("system", "machine", "compiler", "flags"):
            if info[key] != previous[key]:
                raise SystemExit(f"{key} changed since the first run. Use a new simulation directory.")
    path.write_text(json.dumps(info, indent=2) + "\n", encoding="utf-8")


def check():
    run(*PY, SOURCE / "test_protocol.py")
    run(*PY, SOURCE / "check_results.py")
    numeric = ROOT / "verification/numeric"
    run(*PY, numeric / "proof_replay.py", "--check", numeric / "replay.csv")
    for name in ("check_constants", "worked_example", "check_intervals"):
        run(*PY, ROOT / "verification/numeric" / (name + ".py"))
    with TemporaryDirectory() as temp:
        base = Path(temp)
        shutil.copyfile(SOURCE / "make_jobs.py", base / "make_jobs.py")
        run(*PY, "make_jobs.py", cwd=base)
        jobs = list((base / "jobs").glob("*.txt"))
        if {p.name for p in jobs} != {p.name for p in (SOURCE / "jobs").glob("*.txt")}:
            raise SystemExit("The job lists do not match the generator.")
        for path in jobs:
            if path.read_text() != (SOURCE / "jobs" / path.name).read_text():
                raise SystemExit(f"Job list differs from the generator: {path.name}")


def experiments(args):
    fresh = args.task == "simulate"
    dest = workspace(args.out, args.task)
    exp = prepare(dest, fresh=fresh)
    record_environment(dest, args.task)
    sys.path.insert(0, str(exp))
    sys.dont_write_bytecode = True
    import protocol
    if args.task in ("test", "simulate", "replay"):
        compile_simulator(exp)
        if args.task == "replay":
            run(*PY, ROOT / "verification/numeric/proof_replay.py",
                "--simulator", exp / "bin/layered", "--seeds", str(args.seeds),
                "--out", dest / "replay.csv")
            return
        if args.task == "test":
            # Compare game dimensions and uniform gaps to the archived values.
            actual = subprocess.check_output([str(exp / "bin/gameinfo"), *protocol.GAMES], text=True)
            if actual.splitlines() != (SOURCE / "data/gameinfo.csv").read_text().splitlines():
                raise SystemExit("Game dimensions or uniform gaps differ from the archive.")
            print("All six games agree with gameinfo.csv.", flush=True)
            # Smoke tests use tiny budgets outside the protocol.
            for program in (["selfplay", "kuhn", "da"], ["layered", "comb", "4", "daterm"]):
                protocol.simulate([*program, "32", "1", "per_decade=1"])
            return
        with (exp / "data/gameinfo.csv").open("w") as out:
            run(str(exp / "bin/gameinfo"), *protocol.GAMES, cwd=exp, stdout=out)
    protocol.protocol(exp / "data", run=fresh, workers=args.workers)
    env = dict(ENV, DAFTRL_GENERATED=str(dest / "generated"),
               DAFTRL_SUMMARIES=str(exp / "data"), MPLCONFIGDIR=str(dest / ".mplconfig"))
    run(*PY, "analysis/summarize.py", cwd=exp, env=env)
    if args.plots:
        run(*PY, "analysis/plots.py", cwd=exp, env=env)
    print("Results in", dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="task", required=True)
    subs.add_parser("check", help="verify the archived results without running simulations")
    tex = subs.add_parser("paper", help="compile the paper in a temporary directory")
    tex.add_argument("--out", default=ROOT.parent / "Adaptive-FTRL.pdf")
    tikz = subs.add_parser("diagrams", help="compile the TikZ diagrams of figures/src")
    tikz.add_argument("--out", required=True)
    proof = subs.add_parser("lean", help="build the library and check its axioms")
    proof.add_argument("--out", required=True)
    proof.add_argument("--batch", type=int, default=2, help="project modules per Lake call")
    proof.add_argument("--cached", action="store_true", help="reuse downloaded dependencies")
    for task, help_text in [("test", "build and test the simulator"),
                            ("replay", "repeat the proof diagnostics on synthetic games"),
                            ("analyze", "recompute the tables from archived runs"),
                            ("simulate", "run or resume the full experiment suite")]:
        p = subs.add_parser(task, help=help_text)
        p.add_argument("--out", required=True)
        if task == "replay":
            p.add_argument("--seeds", type=int, default=10)
        if task in ("simulate", "analyze"):
            p.add_argument("--plots", action="store_true")
        if task == "simulate":
            p.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    if getattr(args, "workers", 1) <= 0:
        parser.error("Use at least one worker.")
    if getattr(args, "seeds", 1) <= 0 or getattr(args, "batch", 1) <= 0:
        parser.error("Seed counts and build batch sizes must be positive.")
    if args.task == "check":
        check()
    elif args.task == "paper":
        paper(args.out)
    elif args.task == "diagrams":
        diagrams(args.out)
    elif args.task == "lean":
        lean(args)
    else:
        if args.task != "simulate":
            args.workers = 1
        experiments(args)


if __name__ == "__main__":
    main()
