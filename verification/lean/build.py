"""Build the Lean library in batches, then check the axioms used by its proofs.

Run this file in a working copy. The top-level reproduce.py command creates one
outside the source directory and keeps the Lake cache between calls.
"""
import argparse
import os
from pathlib import Path
import subprocess


def build_order():
    library = Path("AdaptiveFTRL")
    sources = [library.with_suffix(".lean"), *sorted(library.rglob("*.lean"))]
    imports = {}
    for p in sources:
        name = ".".join(p.with_suffix("").parts)
        imports[name] = {
            line.split()[1] for line in p.read_text(encoding="utf-8").splitlines()
            if line.startswith("import AdaptiveFTRL.")
        }
    # A source outside the entry module's dependency tree would escape the audit.
    reachable = set()
    todo = ["AdaptiveFTRL"]
    while todo:
        name = todo.pop()
        if name in reachable:
            continue
        if name not in imports:
            raise ValueError(f"Missing Lean module: {name}")
        reachable.add(name)
        todo.extend(imports[name] - reachable)
    if reachable != set(imports):
        raise ValueError(f"Modules missing from AdaptiveFTRL.lean: {sorted(set(imports) - reachable)}")

    order = []
    while imports:
        ready = sorted(name for name, deps in imports.items() if not deps)
        if not ready:
            raise ValueError(f"Circular imports: {sorted(imports)}")
        for name in ready:
            del imports[name]
        for deps in imports.values():
            deps.difference_update(ready)
        order.extend(ready)
    return order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch", type=int, default=2, help="maximum project modules per build step")
    parser.add_argument("--cached", action="store_true", help="dependencies already installed")
    args = parser.parse_args()
    if args.batch < 1:
        parser.error("--batch must be positive")
    os.chdir(Path(__file__).resolve().parent)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    order = build_order()
    if not args.cached:
        subprocess.run(["lake", "exe", "cache", "get"], check=True)
    # Each call builds at most this many new project modules, even in a cold build.
    ready = subprocess.run(["lake", "--no-build", "build", "AdaptiveFTRL"],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if ready.returncode:
        for first in range(0, len(order), args.batch):
            batch = order[first:first + args.batch]
            print(f"Building through module {first + len(batch)} of {len(order)}", flush=True)
            subprocess.run(["lake", "build", *batch], check=True)
    subprocess.run(["lake", "build", "AdaptiveFTRL"], check=True)
    subprocess.run(["lake", "env", "lean", "Audit.lean"], check=True)


if __name__ == "__main__":
    main()
