# Checking the mathematics

The Lean library starts from a finite game tree. It constructs the probability
law of play, the updates on each player's observations and the bounds for the
returned plans. The numerical checks use the archived observations and a
separate implementation of the estimates. This guide follows the numbering in
*Learning Nash Equilibria in Unknown Game Trees with Bandit Feedback*.

## Build and audit the library

Start in the directory containing `reproduce.py`. You need Python 3.11,
[Elan](https://lean-lang.org/install/), Git and a C toolchain. The first run
downloads Lean and the packages pinned in
[the Lake manifest](lean/lake-manifest.json). Keep the build directory on a
volume with enough room for the dependencies. On macOS, the Lean toolchain
and the working directory used about 12 GiB together. Allow additional space
for downloads and temporary files.

```sh
work="$PWD/../adaptive-ftrl-work"
elan toolchain install leanprover/lean4:v4.33.0
python -B reproduce.py lean --out "$work/lean" --batch 2
```

The driver copies the project to `$work/lean`, fetches Mathlib's compiled
dependencies, checks the local import graph and builds the library. If you run
out of memory, restart with `--batch 1`. After the dependency download finishes,
you can resume a build or check changes with

```sh
python -B reproduce.py lean --out "$work/lean" --batch 2 --cached
```

Edit the sources under [lean](lean) and repeat the command. It refreshes the
working copy. Keep your own inspection files elsewhere.

[AdaptiveFTRL.lean](lean/AdaptiveFTRL.lean) imports the library.
[build.py](lean/build.py) checks that every local library module is reachable
from this entry point. [Audit.lean](lean/Audit.lean) examines the dependencies
of the imported declarations, including private lemmas. It reports how many
declarations, theorems and modules it checked. It rejects any axiom outside
`propext`, `Classical.choice` and `Quot.sound`. In particular, a proof left
open with `sorry` fails the audit.

For an additional check, ask Lean's kernel to replay the declarations from
the compiled modules. The first command checks each project module against
its imports. The second starts from an empty environment and also rechecks
the imported declarations, including those from Mathlib. Both commands can
take substantially longer than an incremental build.

```sh
(cd "$work/lean" && LEAN_NUM_THREADS=2 lake env leanchecker -v AdaptiveFTRL)
(cd "$work/lean" && LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v AdaptiveFTRL)
```

To inspect Theorem 1, read the event `Bounds` alongside the theorem. The same
event contains the two regrets and the identity relating them to the Nash gap.

```sh
cat > "$work/Inspect.lean" <<'LEAN'
import AdaptiveFTRL

open AdaptiveFTRL
#print Bounds
#check Training.regret
#print axioms AdaptiveFTRL.Training.regret
#check GameTree.Selection.run_exists
#check GameTree.Selection.randomized_regret
LEAN
(cd "$work/lean" && lake env lean "$work/Inspect.lean")
```

## From a tree to a training run

Paths below are relative to [AdaptiveFTRL](lean/AdaptiveFTRL). Declaration
names omit the common `AdaptiveFTRL.` prefix. In the tree model, `false`
represents the maximizing player and `true` the minimizing player. The regret
analysis uses `Fin 2` in the same order. Stage `j : Fin H` has `H - j.val`
stages left, including the current one. State `t` contains the first `t`
observations. Thus state `0` precedes play and state `T` follows the last
episode. The paper numbers these states from 1 to `T + 1`.

1. [Tree](lean/AdaptiveFTRL/Tree.lean) defines a finite set of histories at
   each level, the chance kernel, perfect recall, complementary losses and the
   realization plans `GameTree.U`. In [Reachable](lean/AdaptiveFTRL/Reachable.lean),
   `GameTree.prune_actions` characterizes reachable actions. `GameTree.prune_law`
   and `GameTree.prune_gap` allow histories with zero chance probability to be
   removed before counting actions.
2. [Labels](lean/AdaptiveFTRL/Labels.lean) and
   [Projection](lean/AdaptiveFTRL/Projection.lean) identify which action carries
   the mass of a pooled label. Before the first choice that mass is one.
   `pool = false` retains ordinary action coordinates. `pool = true` uses the
   last strategic action at each stage.
3. [Records](lean/AdaptiveFTRL/Records.lean), [Ties](lean/AdaptiveFTRL/Ties.lean)
   and [Invariance](lean/AdaptiveFTRL/Invariance.lean) treat optimization and
   ties on the observed menus. [PrivatePlay](lean/AdaptiveFTRL/PrivatePlay.lean)
   constructs the local policy. [TreeLaw](lean/AdaptiveFTRL/TreeLaw.lean)
   derives the visit and loss moments from chance and the two plans.
4. [TreeTraining](lean/AdaptiveFTRL/TreeTraining.lean) constructs the training
   run in `GameTree.Selection.run_exists`. Its `trained` field supplies the
   hypotheses of `Training.regret`. [AveragePlay](lean/AdaptiveFTRL/AveragePlay.lean)
   proves that drawing one past policy per player independently gives the
   leaf law of the average realization plans.
   [Behavior](lean/AdaptiveFTRL/Behavior.lean) proves that the payoff computed
   stage by stage agrees with the one summed over leaves. In
   [BestResponse](lean/AdaptiveFTRL/BestResponse.lean), `GameTree.pure_responses`
   constructs two pure best responses, and `GameTree.gap_zero_iff` characterizes
   Nash equilibrium. [Equilibrium](lean/AdaptiveFTRL/Equilibrium.lean)
   proves that a pair of plans attaining zero gap exists.
5. [Model](lean/AdaptiveFTRL/Model.lean) distinguishes `Learning.PrivateOK`
   from `Learning.FullOK`. The private maps are chosen before the tree. The
   stronger learner can inspect both trees and both players' histories, but
   its maps are fixed before the unknown chance probabilities.
   [Transcript](lean/AdaptiveFTRL/Transcript.lean), [Reply](lean/AdaptiveFTRL/Reply.lean)
   and [Universal](lean/AdaptiveFTRL/Universal.lean) connect the run on a given
   tree to one rule on named observations. `Learning.minimax` takes the
   infimum over integer budgets. The minimax theorems prove it is attained.

## Main results

| Paper | Where to look |
| --- | --- |
| Theorem 1, self-play | [Regret](lean/AdaptiveFTRL/Regret.lean) proves `Training.regret`. [SelfPlay](lean/AdaptiveFTRL/SelfPlay.lean) proves `Payoff.Compatible.online_to_batch`. |
| Theorem 1, one player | [Opponent](lean/AdaptiveFTRL/Opponent.lean) proves `GameTree.Selection.adaptive_regret` and `GameTree.Selection.randomized_regret`. The latter integrates over a seed law for policies measurable in the seed. The opponent may condition on all earlier leaves. |
| Corollary 2 | `GameTree.Selection.Run.unknown_trees` and [`Learning.hc_upper`](lean/AdaptiveFTRL/PrivateBounds.lean) use the constant 4,000. |
| Theorems 3 and 15, Corollary 16 | [ProfileMinimax](lean/AdaptiveFTRL/ProfileMinimax.lean) proves `Learning.profile_minimax`. Use `Learning.bounded` for upper bounds on the counts and `Learning.exact_profile` for equality. `Learning.Largest.lower` chooses the earliest maximizing stage. Its small-error condition uses the remaining horizon at that stage. |
| Corollary 4 | [TerminalUpper](lean/AdaptiveFTRL/TerminalUpper.lean) and `Learning.terminal_upper` retain the last stage. Set `terminal = true` in the profile theorem. [PayoffRange](lean/AdaptiveFTRL/PayoffRange.lean) proves the gap is at most one in this case. |
| Proposition 5 | [Labels](lean/AdaptiveFTRL/Labels.lean), [Choice](lean/AdaptiveFTRL/Choice.lean) and [ActiveBounds](lean/AdaptiveFTRL/ActiveBounds.lean) handle forced moves. Both sides of `Learning.profile_minimax` allow `pool = true`. |
| Theorems 6 and 20 | [Comparator](lean/AdaptiveFTRL/Comparator.lean) proves `Chain.uniform_reference`. Read `Chain.guarantee` for the two fixed-budget events and the bound for constant multiples of the prescribed parameters. The constants are chosen before the horizon, budget and accuracy. |

## Proofs and examples in the appendices

### A. Worked examples

[Worked](lean/AdaptiveFTRL/Worked.lean) computes the first updates using
the intervals proved in [ExampleLog](lean/AdaptiveFTRL/ExampleLog.lean) and
[ExampleBounds](lean/AdaptiveFTRL/ExampleBounds.lean). [Cuts](lean/AdaptiveFTRL/Cuts.lean)
compares the early and late decisions and computes the signal-game gap.

### B. Regret

[Schedule](lean/AdaptiveFTRL/Schedule.lean) specifies the rate, offset, shift,
failure probability and coefficients. [Trajectory](lean/AdaptiveFTRL/Trajectory.lean)
tracks the seen set and the order of first visits.
[Moments](lean/AdaptiveFTRL/Moments.lean) derives the conditional moments
on each history. With reach $p$ and played mass $q>0$, the unshifted
reach estimate has mean $p$ and variance $p/q-p^2$. The second moment
of the unshifted loss estimate is at most $p/q$, with equality when the
loss on every visit is one. `Stage.Sampling.shifted_mean`
gives the bias of both estimates in equation (4), including at $q=0$.
[Tradeoff](lean/AdaptiveFTRL/Tradeoff.lean) distinguishes the decrease in
the rate at a fixed stage scale from its change when the scale grows. It also
shows how the two estimation bounds vary with the exploration parameter.

| Paper | Proof |
| --- | --- |
| Lemmas 7 and 8 | [Maximal](lean/AdaptiveFTRL/Maximal.lean) proves the exponential bound and `Trial.maximal`. [Sampling](lean/AdaptiveFTRL/Sampling.lean) and [Grid](lean/AdaptiveFTRL/Grid.lean) control both estimates from the first visit onward. |
| Lemma 9 | [`Prox.Valid.proximal`](lean/AdaptiveFTRL/Proximal.lean) allows signed changes in the weights. `Prox.Valid.proximal_residual` includes the optimization errors. |
| Lemma 10 | [Stability](lean/AdaptiveFTRL/Stability.lean), [Balance](lean/AdaptiveFTRL/Balance.lean) and [Penalty](lean/AdaptiveFTRL/Penalty.lean) bound the two costs at one stage. |
| Lemma 11 | [Bias](lean/AdaptiveFTRL/Bias.lean) proves `Stage.Valid.removed_bound` and `Stage.Valid.comparator_bound`. |
| Proposition 12 | [`Protocol.general`](lean/AdaptiveFTRL/Player.lean) combines the stage estimates and [the sampling deviation](lean/AdaptiveFTRL/Azuma.lean) for positive `κ`. [Constants](lean/AdaptiveFTRL/Constants.lean) gives the two numerical specializations. It follows the proofs in the paper: `coeff_one` bounds the three coefficients by `19/3` and the constant by `9`, and `confidence_coeff_one` and `confidence_coeff_two` use only `L ≥ 3`, `I ≥ 3`, `√3 > 5/3` and `√2 < 3/2`. |
| Corollary 13 | [Restriction](lean/AdaptiveFTRL/Restriction.lean) and [Strategic](lean/AdaptiveFTRL/Strategic.lean) remove fixed contributions from the same play sequence. `GameTree.Selection.Run.strategic` uses this reduction. |
| Corollary 14 | `Training.confidence_regret`, `Learning.confidence_upper` and [`Learning.unknown_tree_budgets`](lean/AdaptiveFTRL/CapMinimax.lean) give the tuned rate, the constant 1,800 and explicit integer budgets. |

### C and D. Lower bounds and budgets

[DepthProfile](lean/AdaptiveFTRL/DepthProfile.lean) handles suffix minima,
the harmonic sum and the regret envelope. For Corollary 17 see
[`GameTree.Selection.Run.every_budget`](lean/AdaptiveFTRL/ProfileUpper.lean)
and [`playerTail`](lean/AdaptiveFTRL/Minimax.lean). The latter rules out a
uniform tail guarantee for the chosen player on the exact profile.

[PrivateBounds](lean/AdaptiveFTRL/PrivateBounds.lean) gives the sufficient
budgets in the paper. [LogBudget](lean/AdaptiveFTRL/LogBudget.lean) and
[Explicit](lean/AdaptiveFTRL/Explicit.lean) also give conservative integer
witnesses for the bounds stated up to logarithmic factors. In Theorem 18,
`Learning.total_minimax` takes the two excess budgets over `H`.
`Learning.CapLower` states the distinct accuracy ranges. See
[SparseCut](lean/AdaptiveFTRL/SparseCut.lean), [Missed](lean/AdaptiveFTRL/Missed.lean)
and [Search](lean/AdaptiveFTRL/Search.lean) for the lower-bound experiments,
[LargeBudget](lean/AdaptiveFTRL/LargeBudget.lean) for the large-budget
consequence and [Branching](lean/AdaptiveFTRL/Branching.lean) for Corollary 19, where
`geometric_constant` proves `√2/(√2 - 1) = 2 + √2` and `branching_constants` gives the factors
24 and 47,000.

The proofs in the paper write their numerical steps with exact fractions.
[TextConstants](lean/AdaptiveFTRL/TextConstants.lean) checks each of these steps that is not
already part of a theorem above: the comparison `44² < 2000` in Corollary 2, the bound `I > 3`,
the small-target estimate, the last step of Corollary 14, the entropy bounds of the lower bounds,
the budget steps of Theorem 18, `ln 2 > 2/3` in Theorem 20, and the constants of the stopping rule
and of Proposition 23.

### E and F. The uniform reference and stopping

For an arbitrary finite tree, [Dilated](lean/AdaptiveFTRL/Dilated.lean)
derives the backward recursion for the objective in Appendix E.1. It proves
that the forward pass constructs the unique minimizing realization plan.
[AdaptiveMenus](lean/AdaptiveFTRL/AdaptiveMenus.lean) gives the local rate
and the update of the maximum over descendants.
`Solver.Forest.off_path` proves that a menu outside the played path keeps
its conditional distribution and continuation value.

[Chain](lean/AdaptiveFTRL/Chain.lean) implements the state recursion for the
continue-or-exit game. [ChainProjection](lean/AdaptiveFTRL/ChainProjection.lean)
identifies the trajectory weights and the gap. [ExitLaw](lean/AdaptiveFTRL/ExitLaw.lean)
proves the chain rule for the relative entropy of the first exit time. The
lemmas `Chain.ExitLaw.keep_indicator` and `Chain.Rule.cost_at_episode` give
the cost of continuing in equation (36). [Continuation](lean/AdaptiveFTRL/Continuation.lean)
proves `Chain.Rule.continuation_bound`, including the padded exit menu. For
Lemma 21 see [the binary minimization](lean/AdaptiveFTRL/Foundations/Binary.lean)
and [BinaryRates](lean/AdaptiveFTRL/BinaryRates.lean).

For Proposition 22 start with [`Epoch.readiness`](lean/AdaptiveFTRL/Readiness.lean).
[Epochs](lean/AdaptiveFTRL/Epochs.lean) and [Restarts](lean/AdaptiveFTRL/Restarts.lean)
give the deterministic cap and the distribution at the selected epoch.
[EpochCost](lean/AdaptiveFTRL/EpochCost.lean) compares the split confidence
level with the original one. [IntegratedClock](lean/AdaptiveFTRL/Foundations/IntegratedClock.lean)
proves Proposition 23 for shared and private randomness on an unbounded
reward stream. [RareMenu](lean/AdaptiveFTRL/Foundations/RareMenu.lean)
proves the two-error bound for any eligible menu probability in
`Foundations.RareMenu.two_errors` and then specializes it to $p = 3\varepsilon/H$.

[Coins](lean/AdaptiveFTRL/Coins.lean) constructs an independent sequence of
draws on a probability space with an arbitrary seed law. In
[ClockLaw](lean/AdaptiveFTRL/ClockLaw.lean), `ClockLaw.preimage` identifies
the draws that produce a given history even when the arm requests depend
on earlier rewards. `ClockLaw.expected_cost` applies Proposition 23 to this
law. [RareExperiment](lean/AdaptiveFTRL/RareExperiment.lean) derives the
corresponding bound for a rare menu in `RareExperiment.expected_cost`.
Both bounds use the integral of the stopping time and allow an infinite mean.

To follow the information argument for one arm in Proposition 23, start with
[ClockCells](lean/AdaptiveFTRL/ClockCells.lean) and
[ClockDensity](lean/AdaptiveFTRL/ClockDensity.lean). They give a finite
partition of the observations and the likelihood ratio at a stop.
`ClockLaw.chain_rule` in [ClockDivergence](lean/AdaptiveFTRL/ClockDivergence.lean)
computes the expected log ratio. [BinaryInformation](lean/AdaptiveFTRL/BinaryInformation.lean)
proves the inequality for a binary test. [ArmInformation](lean/AdaptiveFTRL/ArmInformation.lean)
uses that inequality in `ClockLaw.information` and passes to the limit in
`ClockLaw.arm_cost`. [ClockSum](lean/AdaptiveFTRL/ClockSum.lean) sums the arm
bounds and derives the constants $5/12$ and $128/3$ in `ClockLaw.summed_cost`.

Theorem 24 concerns the **expected** gap before training. The detailed
construction is in [`zeroRadius`](lean/AdaptiveFTRL/Minimax.lean).
[NoTraining](lean/AdaptiveFTRL/NoTraining.lean) expresses the same result
in the finite-tree model. `NoTraining.extremal` identifies both extrema,
`NoTraining.uniform_bound` gives the pointwise guarantee, and
`NoTraining.necessary` gives the high-probability criterion for requiring
at least one episode. `NoTraining.three` checks the value `7/4` using
[RadiusThree](lean/AdaptiveFTRL/Foundations/RadiusThree.lean).

### G. Optimization

- [Entropy](lean/AdaptiveFTRL/Entropy.lean) and [Pullback](lean/AdaptiveFTRL/Pullback.lean)
  give the derivatives and the aggregated objective. [Recorded](lean/AdaptiveFTRL/Recorded.lean)
  and [SparseOracle](lean/AdaptiveFTRL/SparseOracle.lean) justify solving on
  the recorded forest.
- [Quadratic](lean/AdaptiveFTRL/Quadratic.lean), [Subtree](lean/AdaptiveFTRL/Subtree.lean)
  and [Newton](lean/AdaptiveFTRL/Newton.lean) treat equality constraints and
  positive effective curvatures. [Waterfill](lean/AdaptiveFTRL/Waterfill.lean),
  [NearTies](lean/AdaptiveFTRL/NearTies.lean) and [Trust](lean/AdaptiveFTRL/Trust.lean)
  handle the local bounds and flat directions. These local results do not
  assert global optimality of a clipped Newton direction.
- [LinearOracle](lean/AdaptiveFTRL/LinearOracle.lean) proves the linear minimum
  and certificate. [LineSearch](lean/AdaptiveFTRL/LineSearch.lean),
  [Renormalize](lean/AdaptiveFTRL/Renormalize.lean), [Components](lean/AdaptiveFTRL/Components.lean)
  and [ScanCost](lean/AdaptiveFTRL/ScanCost.lean) cover step selection, flow
  restoration, cached components and the work per iteration.
  [Residuals](lean/AdaptiveFTRL/Residuals.lean) relates the recorded certificate
  to the error allowance in `self_play_approximate`.
- [Inexact](lean/AdaptiveFTRL/Inexact.lean) combines these certificates with
  the probability law of play. `GameTree.Selection.Iterates.inexact_regret`
  proves the bound from Appendix B.5 for a feasible sequence of plans that
  follows the observation and counter updates. `GameTree.Selection.InexactBounds`
  gives the sum of the errors and the simpler bound of twice the largest
  tolerance. The theorem allows the tolerance to be read after the run.

### H and I. What the checks establish

The first part of [`Foundations.UniformPlay.result`](lean/AdaptiveFTRL/Foundations/UniformPlay.lean)
with `m = 1` and `κ = 1` proves the unit-prior guarantee with coefficient
`48 I'`. This variant has a different offset and entropy shift from Algorithm 1.
[RateComparison](lean/AdaptiveFTRL/RateComparison.lean) compares the weights at
fixed counts. [Comparisons](lean/AdaptiveFTRL/Comparisons.lean) includes the
offset threshold and the leading constant for the continue-or-exit profile.

[Kuhn](lean/AdaptiveFTRL/Kuhn.lean) proves the value $-1/18$ in chips and
the normalized gap $11/48$ under uniform play. [Leduc](lean/AdaptiveFTRL/Leduc.lean)
counts the menus and actions that a player can distinguish and the terminal
histories in the full tree. [Dice](lean/AdaptiveFTRL/Dice.lean) gives the
counts for any number of die faces. [PayoffUnits](lean/AdaptiveFTRL/PayoffUnits.lean)
relates the gaps in game units to the gaps in the tables. In
[IXOMD](lean/AdaptiveFTRL/IXOMD.lean),
`IXOMD.equivalent` proves that both ways of normalizing the exponential weights
give the same probabilities and log normalizer in real arithmetic.

[PathUpdates](lean/AdaptiveFTRL/PathUpdates.lean) derives the path updates
of Adaptive FTRL and IXOMD from the same minimization problem, with different
reference policies and learning rates. [Balanced](lean/AdaptiveFTRL/Balanced.lean)
computes the transition probabilities of Balanced FTRL from the subtree
sizes. In [BalancedError](lean/AdaptiveFTRL/BalancedError.lean),
`Solver.Forest.shannon_error` bounds the loss in objective value relative
to the unshifted Shannon regularizer. The bound separates the solver
certificate from the contribution of the entropy shift.

[Illustrations](lean/AdaptiveFTRL/Illustrations.lean) treats Figure 1 and
the parameters in Tables 6 through 8. In Figure 1, the masses of the three
forced actions sum to 1.6. Their sampling probabilities sum to one, as
`Examples.forced_moves` shows. For Table 6, `Examples.chain_grid` proves
that the second small-rate condition in Theorem 20 fails throughout the
search. For Table 7, `Examples.single_choice` bounds the initial offset by
constant multiples of the square root of the budget. `Examples.late_factor`
bounds the change in the squared confidence factor between the first and
last late-choice budgets. For Table 8, `Examples.ablation` proves that
$4.3 < \sqrt{I} < 4.7$ for the terminal runs.

[Estimates](lean/AdaptiveFTRL/Estimates.lean) gives the sample mean and
interval half-width for a supplied critical value. It also describes the
first budget that meets a target on the doubling grid.
[Student](lean/AdaptiveFTRL/Student.lean) integrates the Student densities
for two and four degrees of freedom. The theorems `Estimates.Student.three_seeds`
and `Estimates.Student.five_seeds` locate the critical values for a central
95% interval to within $10^{-12}$. The lemma `Estimates.Student.rounding`
reduces the rounding check for each half-width to rational inequalities.
[check_intervals.py](numeric/check_intervals.py) applies those inequalities
to the raw CSV observations. It checks all 136 printed means and half-widths
and the nine comparisons in the abstract, independently of the analysis
scripts. To run just this check, use the Python standard library.

```sh
python -B verification/numeric/check_intervals.py
```

[Regression](lean/AdaptiveFTRL/Regression.lean) derives the unique least-squares
line for the log budgets. [Scaling](lean/AdaptiveFTRL/Scaling.lean) checks all
13 fitted exponents using the budget columns in Appendix H. For example,
`Regression.chain_terminal` gives the exact slope $8/7$, reported as 1.14.
These calculations take the observed budgets as inputs.
[Interpolation](lean/AdaptiveFTRL/Interpolation.lean) derives the episode
and training time estimates for the two path updates in Appendix H.2. It
proves that the interpolated budget lies strictly between the two measured
budgets when the target lies strictly between their mean gaps.

The formal results use real arithmetic. They do not certify the C++ code,
floating-point roundoff, termination within the iteration cap, or the
empirical findings. With the Python dependencies installed, run
`python -B reproduce.py check` to evaluate the numerical inequalities, worked
examples and four diagnostics on each of 390 archived runs. For compilation,
the simulator tests and regeneration of the diagnostic data, see
[the experiment guide](../experiments/README.md).
