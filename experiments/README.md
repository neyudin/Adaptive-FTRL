# Reproducing the experiments

All commands below start at the **repository root**. Use Python 3.11 with
the packages in [requirements.txt](../requirements.txt). The simulator
requires a C++17 compiler. The [main guide](../README.md) gives the installation
commands. The shell variable `work` points outside the source directory.

```sh
work="$PWD/../adaptive-ftrl-work"
python -B reproduce.py check
python -B reproduce.py analyze --out "$work/analysis"
```

The check uses the archived CSV files, including the runs that did not reach
the target in the budget searches. It also tests that a restart preserves
completed runs. Analysis writes summaries to `$work/analysis/experiments/data`
and table rows and number macros to `$work/analysis/generated`. To generate
the four plots from the same data, add `--plots` to the analysis command.
The PDF files will appear in `$work/analysis/figures`. Matplotlib can use
different fonts on different machines. The paper uses the original vector
plots with the existing labels encoded as Type 1 fonts. The minor tick marks
are 0.52 points wide for printing. The curves, markers and text positions
are unchanged.

## Run one game

```sh
python -B reproduce.py test --out "$work/test"
bin="$work/test/experiments/bin"
"$bin/selfplay" kuhn da 10000 1 header=1
"$bin/selfplay" leduc adaptive 100000 3 eta_mult=4 gamma_mult=0.25 header=1
"$bin/layered" comb 16 daterm 64000 1 header=1
"$bin/layered" pool 2 da 20000 1 signals=64 pooled=0 header=1
```

Each program prints CSV rows to standard output. Redirect the output to a
file under `$work` to keep it. The argument order is

```text
selfplay GAME METHOD EPISODES SEED [key=value ...]
layered GAME STAGES METHOD EPISODES SEED [key=value ...]
```

- `selfplay` trains two players on the same episodes. Games are `kuhn`,
  `leduc` and `liars3` through `liars6`. The digit gives the number of sides
  on each die. The main comparison uses `liars4`.
- `layered` trains one player against a fixed opponent. The games are
  `comb` (continue or exit), `rootrep` (one early choice), `late` (one
  late choice), `rootterm` (an early choice paid at the last stage) and
  `pool` (a two-stage game with private signals).
- `da` uses the terminal version of DA-FTRL in the card and dice games and
  the all-stage version in `layered`. Use `daterm` for the terminal version
  in `layered`. The other methods are `adaptive` (uniform-reference Adaptive
  FTRL), `ixomd` and `balanced` (Balanced FTRL with access to the tree).

Each run starts from scratch. The budget affects the rates from episode one.
An intermediate checkpoint in a longer run therefore does not substitute for
a run with a shorter budget.

| Setting | Meaning |
| --- | --- |
| `delta=0.05` | Failure probability used in the prescribed parameters. |
| `per_decade=2` | Two logarithmically spaced checkpoints per power of ten, plus the final episode. Omission gives four per decade. |
| `eta_mult`, `gamma_mult` | Multipliers for rate and exploration offset. For DA-FTRL the offset uses the scaled rate. Both default to 1. |
| `kappa=-1` | Use the square root of the confidence factor in place of the default exploration parameter of 1. |
| `unit_prior=1` | Use the unit-prior variant of DA-FTRL. |
| `pooled=0` | Track forced moves separately in a synthetic game. The default is to pool them. |
| `signals=64` | Number of private signals per arm in `pool`. |
| `eps=0.0625` | Accuracy used to construct the single-decision games. |

[The fixed job lists](jobs) give the exact arguments, including options that
are not separate fields in the original card-game CSVs. For instance, in
`ablate.csv` the rows with `kappa=1` use the unit prior. The standard results
for that table come from `bench.csv`.

## Run the full protocol

```sh
python -B reproduce.py simulate --out "$work/runs" --workers 2
```

This command compiles all four programs, runs the tests, constructs the games
and executes the jobs. It writes output only under `$work/runs`. The raw files
and summaries are in `experiments/data` there. Adding `--plots` also produces
the plots. To resume, repeat the command with the same output directory,
sources and compiler. The runner checks each stored run before skipping it.
It replaces a batch file only after writing a complete temporary copy. Use
a fresh directory if you change the code, protocol, compiler or architecture.
The file `environment.json` records the platform, compiler, build flags,
Python packages and a source checksum.

[make_jobs.py](make_jobs.py) specifies the eight fixed batches.
[protocol.py](protocol.py) also runs three searches. For each method and
horizon, the search starts at 250 episodes, doubles the budget, and stops
at the first budget where the mean final gap over seeds 1 through 5 is at
most 1/16. The upper guard is 64 million episodes. A dash in a table denotes
an omitted configuration, as explained in Appendix H. The training times
exclude the evaluation of average plans and Nash gaps. The timing batch runs
serially even if more workers are available.

| CSV in [data](data) | Archived runs | Use in the paper |
| --- | ---: | --- |
| `bench.csv` | 200 | Card and dice benchmarks, Tables 3, 4, 5 and 8, Figures 6 and 7 |
| `large_budgets.csv` | 50 | Longer runs in Tables 3 and 4, Figures 6 and 7 |
| `tune.csv`, `tune_1e6.csv` | 648 + 444 | Rate and offset multipliers, Table 5 |
| `comb_budgets.csv`, `comb_search.csv` | 150 + 1,180 | Fixed horizon and budget search, Table 6 and Figure 8 |
| `profile_rootrep.csv`, `profile_late.csv` | 850 + 845 | Early and late choices, Table 7 and Figure 4 |
| `ablate.csv` | 40 | Exploration parameter and unit prior, Table 8 |
| `pool.csv` | 50 | Private signals and pooling, Table 9 |
| `timing.csv` | 20 | Cost per episode, Table 10 |

[gameinfo.csv](data/gameinfo.csv) gives the game dimensions and uniform gaps.
The simulator constructs each game in memory. No poker server, external game
engine or data download is involved.

## Interpreting the CSV files

The columns `T` and `t` are the budget and the checkpoint. Fixed batches keep
all checkpoints. Searches keep only `t = T` for **every** budget tried.
`gap` is the Nash gap of the average plans. In card and dice games the
payoffs are normalized to the unit interval. Multiply by 4 for Kuhn poker,
26 for Leduc poker or 2 for Liar's dice to recover `gap_util` in game units.
In synthetic games only one player has a choice, and `gap` equals that
player's regret per episode.

`train_sec` is cumulative training time. `solver_steps` counts Newton and
Frank–Wolfe iterations across components and players. `residual` is the
largest certificate returned by a solve so far, printed to three significant
digits. Path updates that do not use the solver report zero for both solver
fields. The recorded residual is a numerical diagnostic.

[The analysis](analysis/summarize.py) uses the final rows at each budget.
For repeated seeds it reports the sample mean and the half-width of a
two-sided 95% Student *t* interval, with sample standard deviation and
`n − 1` degrees of freedom. The tuning grid uses three seeds per setting.
Its best mean is selected on the same seeds. These intervals do not account
for the search over settings. The timing table uses one seed. The exponents
in Tables 6 and 7 are least-squares slopes of log budget against log horizon
over the displayed data.

## Reproducibility and numerical checks

The simulator uses xoshiro256** with SplitMix64 initialization. Separate
streams drive chance and action sampling. The single-decision games use a
third stream to choose the better arm from the seed. The original runs used
GCC 13.3, `-O3 -march=native`, on an Intel Xeon. The portable build uses
`-O3 -std=c++17 -ffp-contract=off`. Use `CXX=g++` or `CXX=clang++` before the
Python command to select a compiler. Small differences in arithmetic can
change a sampled action and hence all later observations. Compare estimates
over seeds and retain the environment record with any new results.

Three IXOMD runs in the tuning grid for four-sided Liar's dice had four
undefined checkpoints after exponential weights underflowed. A log-domain
calculation now handles this case. We repeated these three runs with the
original seeds using Apple Clang 21 on Arm64. The original rows, including
the undefined values, remain in [recovery/ixomd_original.csv](recovery/ixomd_original.csv).
Only the corrected rows enter the analysis.

| Budget | Seed | Rate multiplier | Offset multiplier |
| ---: | ---: | ---: | ---: |
| 100,000 | 1 | 256 | 1/256 |
| 1,000,000 | 2 | 256 | 1/4096 |
| 1,000,000 | 3 | 256 | 1/256 |

Even assigning zero gap to the missing final observation at each setting
would leave its three-seed mean above the reported minimum. The offline
check verifies this comparison. The corrections changed none of the chosen
settings, tables or plotted curves.

The standard tests use 3,000 CFR iterations on Leduc poker. To repeat the
longer value check from Appendix I, run

```sh
"$bin/tests" 1000000
```

Compare the best-response interval with the
[OpenSpiel sequence-form test](https://github.com/google-deepmind/open_spiel/blob/8665ebe9161c20c4d5dae3e9d1b4b763343f5710/open_spiel/python/algorithms/sequence_form_lp_test.py#L43-L50).
The reference value is approximately −0.085606 chips. The two builds reported
in the paper gave a gap of 0.0018 chips and first-player payoffs of −0.0858
and −0.0859 chips. For the separate checks of the regret analysis, see
[the verification guide](../verification/README.md).
