import AdaptiveFTRL.Choice

/-!
# Counts observed from the first strategic move onward

These statements apply to the same private rules as the all-stage theorem. In particular,
the first stage with a choice need not be supplied to either player.
-/

namespace AdaptiveFTRL.GameTree.Selection

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T m : ℕ}
variable {K : Fin 2 → ℕ} {g : GameTree N X D H}
variable {s : g.Selection K} {l : g.Labels} {pool : Bool} {name : ∀ i, D i → A}
variable {δ κ ε B : ℝ}

namespace Run

variable (r : s.Run l pool name T m δ κ)

def activeCounts (ω : r.Ω) : Widths s.sizeActive :=
  observed (extract (s.plays l pool r.u) s.retained) T ω

lemma activeCounts_eq (ω : r.Ω) (i : Fin 2) (j : Fin (s.sizeActive i)) :
    r.activeCounts ω i j = r.counts ω i (s.retained i j) := rfl

lemma compressed (ω : r.Ω) (i : Fin 2) (j : Fin (K i)) :
    r.counts ω i j ≤ ((range T).image
      (fun t ↦ g.move (i == 1) (s.atStage i j) (g.draw t ω.val))).card := by
  simp only [counts, observed, Stage.count, Stage.seen, plays,
    show (s.trajectory l pool r.u i ω.val j).pick = _ from funext (s.pick_eq l pool r.u i ω.val j)]
  convert! l.sample_le pool (i == 1) T
    (fun t ↦ g.move (i == 1) (s.atStage i j) (g.draw t ω.val)) using 1
  congr 2
  exact Subsingleton.elim _ _

lemma active_budget (ω : r.Ω) (i : Fin 2) (j : Fin (s.sizeActive i)) :
    r.activeCounts ω i j ≤ T := observed_budget _ _ _ _ _

lemma active_bound (ω : r.Ω) (i : Fin 2) (j : Fin (s.sizeActive i)) :
    r.activeCounts ω i j ≤ s.width l pool i (s.retained i j) :=
  r.count_bound ω i _

lemma identity (ω : r.Ω) : (T : ℝ) * r.gap ω = ∑ i, r.regret ω i := by
  rw [← r.gap_eq]
  exact (r.trained.pay.online_to_batch r.trained.ht ω
    fun i t ht ↦ (r.trained.protocol i).feasible ω t ht.le).2

def Good (ω : r.Ω) :=
  (∀ i, r.regret ω i ≤ ∑ j, regretBound T (confidence m T δ) (r.activeCounts ω i j)) ∧
  r.gap ω ≤ (r.activeCounts ω).gapBound T (22 * confidence m T δ) (25 * (confidence m T δ)^2)

variable (a : s.Run l pool name T m δ 1)

/-- Simultaneous regret on the two strategic suffixes. -/
theorem strategic : 1 - δ ≤ a.P.prob a.Good := by
  have h := a.trained.restrict (s.fixed l pool a.u)
    (fun i ↦ (s.retained_le i).trans (a.trained.hk i))
    (unit_guarantee a.trained.ht a.trained.I_lower.1.le a.trained.I_lower.2)
  refine h.trans (a.P.prob_mono fun ω good ↦ ⟨good.1, ?_⟩)
  rw [← a.gap_eq]
  exact good.2.2

lemma strategic_gamma {ω : a.Ω} (h : a.Good ω) (i : Fin 2) :
    a.regret ω i ≤ gamma (confidence m T δ) *
      ∑ j, √((T : ℝ) * a.activeCounts ω i j) := by
  rw [mul_sum]
  exact (h.1 i).trans (sum_le_sum fun j _ ↦ regretBound_gamma (a.active_budget ω i j) _)

lemma regret_stages {ω : a.Ω} (h : a.Good ω) (i : Fin 2) :
    a.regret ω i ≤ ∑ j ∈ s.stages i, regretBound T (confidence m T δ) (a.counts ω i j) := by
  rw [← s.sum_retained]
  exact h.1 i

lemma gap_counts {ω : a.Ω} (h : a.Good ω) :
    a.gap ω ≤ 22 * confidence m T δ / √(T : ℝ) * (a.activeCounts ω).roots +
      25 * (confidence m T δ)^2 / T * (a.activeCounts ω).roots^2 :=
  h.2.trans ((a.activeCounts ω).gapBound_sq _ _)

theorem of_roots (he : 0 < ε) (hB : ∀ ω, (a.activeCounts ω).roots^2 ≤ B)
    (hb : (gamma (confidence m T δ))^2 * B / ε^2 ≤ T ∨
      (ε ≤ 30 ∧ 2000 * (confidence m T δ)^2 * B / ε^2 ≤ T)) :
    a.accurate ε := by
  refine a.strategic.trans (a.P.prob_mono fun ω h ↦ h.2.trans ?_)
  rcases hb with hb|⟨he',hb⟩
  · exact Widths.coarse_budget a.trained.ht he (a.active_budget ω) (hB ω) hb
  · exact Widths.small_budget a.trained.ht he he' (hB ω) hb

end Run
end
end AdaptiveFTRL.GameTree.Selection
