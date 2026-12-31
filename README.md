# Adaptive-FTRL

[![arXiv:2612.47225](https://img.shields.io/badge/arXiv-2612.47225-b31b1b)](https://arxiv.org/abs/2612.47225)

This repository accompanies *Learning Nash Equilibria in Unknown Game Trees with Bandit Feedback* by Yuriy Dorn, Nikita Yudin, Alexander Gasnikov, Nhat Trung Nguyen, Alexander Rogozin, Filipp Molodtsov and Fedor Ermolaev. The paper considers the problem of learning to play a two-player game when each player sees only its own trajectory. The proposed method, depth-adaptive follow-the-regularized-leader (DA-FTRL), sets a separate learning rate at each stage using the actions observed there and estimates of their reach.

The repository contains the manuscript sources, the code, data and recorded results of the numerical experiments and the Lean 4 formalization of the mathematical statements. Section 6 and Appendix H describe the experiments, Appendix G describes the solver and Appendix I explains the scope of the verification. All section, figure, table and theorem numbers in this file refer to version 1 of the preprint.

Run the commands below from the repository root, the directory containing this file and `reproduce.py`. They require Python and a POSIX shell on Linux or macOS. On Windows, run them in a Linux installation under WSL. [WSL installation](https://learn.microsoft.com/en-us/windows/wsl/install).

| Command | Purpose | Result |
|---|---|---|
| `python -B reproduce.py check` | Check the reported numbers | Checks the archived runs and reconstructs the tables in temporary storage |
| `python -B reproduce.py analyze --out ../analysis` | Inspect the estimates | Saves new copies of the tables, summary statistics and LaTeX macros |
| `python -B reproduce.py test --out ../test` | Test the simulator | Compiles the C++ programs and checks the games, algorithms and solver |
| `python -B reproduce.py simulate --out ../runs --workers 2` | Repeat the experiments | Runs the fixed budgets and the searches, then computes the summaries |
| `python -B reproduce.py lean --out ../proofs` | Check the proofs | Builds the library and audits its dependencies on axioms |
| `python -B reproduce.py paper` | Build the paper | Writes `Adaptive-FTRL.pdf` next to the repository |

`python -B reproduce.py --help` gives the full list of commands. The driver writes its working files outside the repository, so a build leaves the sources and the archived data intact. Each output directory must be empty on first use and can be reused for the same command.

## Set up Python

Install Python 3.11. The examples below keep the virtual environment and all outputs in `../adaptive-ftrl-work`. Use one shell throughout so that the variable `work` and the activated environment stay available. Spaces in the paths are allowed. With uv, use `uv venv --python 3.11 --seed "$work/venv"` in place of the third command below. [Python downloads](https://www.python.org/downloads/), [Python installation with uv](https://docs.astral.sh/uv/guides/install-python/), [package versions](requirements.txt).

```sh
work="$PWD/../adaptive-ftrl-work"
mkdir -p "$work"
python3.11 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r requirements.txt
python -m pip check
```

We tested `check`, `analyze` and `test` on macOS (Arm64) and in Debian 12 virtual machines (Arm64 and x86-64). The Linux checks used CPython 3.11.2, GCC 12.2 and the versions in `requirements.txt`. All three environments reproduced the nine LaTeX inputs byte for byte from the same archived runs. We also checked the analysis on macOS with CPython 3.13.1.

The `paper` and `lean` commands use only the Python standard library and the external tools described below. They can run without the scientific Python packages.

## Reproduce the experiments

Install a C++17 compiler. The first command below compiles the C++ programs and tests the simulator, and the second one repeats the experiments.

```sh
python -B reproduce.py test --out "$work/test"
python -B reproduce.py simulate --out "$work/runs" --workers 2
```

Python generates and schedules the jobs, checks each result and computes the statistics. The C++ programs implement the game trees and learning rules. The games are constructed from their rules, so no external dataset or game library is needed.

`simulate` executes eight fixed batches of jobs and three searches over budgets. The recorded runs correspond to the following figures and tables.

| Recorded runs in `experiments/data/` | Number of runs | Comparison | Figures and tables in the paper |
|---|---:|---|---|
| `bench.csv` | 200 | Card and dice games with the prescribed parameters | Figures 6 and 7, Tables 3, 4, 5 and 8 |
| `large_budgets.csv` | 50 | Longer runs on Leduc poker and Liar's dice | Figures 6 and 7, Tables 3 and 4 |
| `tune.csv`, `tune_1e6.csv` | 648 + 444 | Rate and offset multipliers | Table 5 |
| `comb_budgets.csv`, `comb_search.csv` | 150 + 1,180 | Continue-or-exit game: fixed horizon and budget search | Figure 8, Table 6 |
| `profile_rootrep.csv`, `profile_late.csv` | 850 + 845 | Early and late choices | Figure 4, Table 7 |
| `ablate.csv` | 40 | Exploration parameter and unit prior | Table 8 |
| `pool.csv` | 50 | Private signals and pooling | Table 9 |
| `timing.csv` | 20 | Cost per episode | Table 10 |

Set `CXX` to a compiler executable such as `g++` or `clang++` to override `c++`. The full suite took about 6.8 core-hours of training on the original machine, plus evaluation and bookkeeping. The timing batch runs one job at a time. To resume an interrupted simulation, repeat the same command: complete runs are checked and skipped.

The search budgets can differ on another machine if a mean gap falls on the other side of the threshold. Floating-point arithmetic and training times depend on the compiler and hardware.

The experiment guide describes individual jobs, seeds, confidence intervals, output columns and the three IXOMD runs recovered after numerical underflow. [Experiment guide](experiments/README.md).

## Regenerate the tables and figures from the recorded runs

To recompute the tables without new simulations, run the following command in the same virtual environment.

```sh
python -B reproduce.py analyze --out "$work/analysis"
```

It keeps the reconstructed files in `$work/analysis/experiments/data` and `$work/analysis/generated`. Append `--plots` to produce fresh plots under `$work/analysis/figures`.

The four diagrams, Figures 1, 2, 3 and 5, have separate TikZ sources in `figures/src/`. After editing a TikZ source, compile the diagrams with pdfLaTeX and copy the new PDF files into `figures/`.

```sh
python -B reproduce.py diagrams --out "$work/diagrams"
```

## Run the numerical checks

The quickest check is offline once the Python packages are installed.

```sh
python -B reproduce.py check
```

It verifies the seeds, settings, checkpoints and stopping decisions of 4,477 runs, compares nine CSV summaries with the archive and checks all nine LaTeX inputs byte for byte. A separate calculation with exact fractions checks the 136 printed means and confidence intervals against the raw data. The command also checks the worked examples, selected numerical inequalities and 390 saved diagnostics from the regret analysis.

To regenerate the separate diagnostics from Appendix I, run the following command, which requires a C++17 compiler.

```sh
python -B reproduce.py replay --out "$work/replay"
```

## Verify the Lean 4 proofs

Install Elan (the Lean toolchain manager), Git and a working C toolchain and put `elan`, `lake` and `git` on `PATH`. The file `verification/lean/lean-toolchain` selects Lean 4.33.0. The Lake manifest pins Mathlib and the other dependencies. [Lean installation guide](https://lean-lang.org/install/).

```sh
elan toolchain install leanprover/lean4:v4.33.0
python -B reproduce.py lean --out "$work/lean" --batch 2
```

The first build needs network access. We recommend 20 GB of free disk space for the toolchain, Mathlib, compiled modules and temporary files. The driver copies `verification/lean` to `$work/lean`, obtains the Mathlib cache and builds the project in dependency order. Smaller batches use less memory, so `--batch 1` is recommended on a machine with limited RAM.

Once the dependency download has succeeded, reuse the same directory for an incremental check.

```sh
python -B reproduce.py lean --out "$work/lean" --cached --batch 2
```

A successful run ends with the number of declarations, theorems and modules checked by `verification/lean/Audit.lean`. The audit permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. A proof that relies on `sorry` fails the audit.

The proofs concern the mathematical algorithms in real arithmetic. The simulator has separate numerical tests. The verification guide maps the statements in the paper to the Lean sources and explains how to check one theorem. [Verification guide](verification/README.md).

## Build the paper

Install a recent TeX Live with `pdflatex`, `bibtex` and `latexmk` on `PATH`. The tested installation was TeX Live 2026. A full installation includes the required Times and AMS fonts, TikZ, `standalone`, `booktabs`, `microtype`, `enumitem`, `multirow`, `placeins`, `mathtools`, `xurl`, `hyperref` and `cleveref`. On a minimal installation, install any missing packages with the package manager of the TeX distribution. The ICML 2027 style and bibliography files are included. [TeX Live](https://www.tug.org/texlive/).

```sh
python -B reproduce.py paper --out "$work/Adaptive-FTRL.pdf"
```

The driver copies the sources to a temporary directory, runs `latexmk` on `Adaptive_FTRL.tex`, including the BibTeX passes, and copies the compiled `Adaptive_FTRL.pdf` to the path given by `--out`. The bibliography is in `refs.bib`. The eight vector figures in `figures/` and the table inputs in `generated/` are part of the paper's source: four plots of the experiments and four diagrams compiled from the TikZ sources. Building the paper requires no simulations, plot updates or diagram compilation.

The main text ends on page 8. The impact statement, AI disclosure, references and appendices are in the same PDF. The supplied figures use embedded Type 1 fonts. To inspect the fonts in the final document, run `pdffonts "$work/Adaptive-FTRL.pdf"` if Poppler is installed.

If the build fails, look for the first LaTeX or BibTeX error in the terminal. The driver also rejects unresolved references, duplicate labels, missing characters and overfull boxes in the final LaTeX log.

## License and attribution

The original code and documentation are released under the MIT license. The files distributed with the ICML style package retain their original notices. The arXiv preprint is distributed under CC BY 4.0. [License](LICENSE).

## Citation

If you use the code, data or proofs in this repository, please cite the preprint.

```bibtex
@misc{dorn2026learningnashequilibriaunknown,
  author = {Dorn, Yuriy and Yudin, Nikita and Gasnikov, Alexander and Nguyen, Nhat Trung and Rogozin, Alexander and Molodtsov, Filipp and Ermolaev, Fedor},
  title = {Learning {Nash} Equilibria in Unknown Game Trees with Bandit Feedback},
  year = {2026},
  eprint = {2612.47225},
  archivePrefix = {arXiv},
  primaryClass = {cs.GT},
  howpublished = {arXiv:2612.47225 [cs.GT]},
  url = {https://arxiv.org/abs/2612.47225},
}
```
