import AdaptiveFTRL.TreeLaw
import AdaptiveFTRL.Regret

/-!
# Regret against an adaptive opponent

For a fixed opponent seed, the strategy at the next episode may depend on the complete
history of leaves. Only one player has to run the prescribed algorithm. We integrate the
result over any probability law on the seed, assuming coordinatewise measurable policies.
-/

namespace AdaptiveFTRL.GameTree.Selection

open Finset Real MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T m : ℕ}
variable {K : Fin 2 → ℕ} {g : GameTree N X D H}
variable (s : g.Selection K) (l : g.Labels) (pool : Bool)
variable (u : g.Strategies K T) (i : Fin 2) (I : ℝ)

def belowBound (y : g.Tape T) :=
  let x := s.trajectory l pool u i y
  ∀ v ∈ g.Q K i, x.regret T v ≤ x.bound T (regretBound T I)

def success :=
  ∑ y : g.Tape T, if 0 < s.tapeWeight l pool u y then
    (if s.belowBound l pool u i I y then s.tapeWeight l pool u y else 0) else 0

variable {s l pool u i I} {name : ∀ j, D j → A} {δ : ℝ}

set_option maxHeartbeats 3000000 in
theorem adaptive_regret (hm : 0 < m) (ht : 0 < T) (hd : 0 < δ) (hd' : δ < 1) (hk : K i ≤ m)
    (base : ∀ j t, t ≤ T → ∀ σ : g.Memory T, joint u j t σ ∈ g.U j)
    (a : s.Implements l pool i (u i) (confidence m T δ) 1 (name (i == 1))) :
    s.success l pool u i (confidence m T δ) ∈ Set.Icc (1 - δ / 2) 1 := by
  obtain ⟨hi, hl⟩ := confidence_lower hm ht hd hd'
  obtain ⟨P, w, _, _, _, learn⟩ := adaptive_law (s := s) (l := l)
    (pool := pool) (u := u) base ht hi.le zero_lt_one
  have p := learn i (s.iteration_of_implements l pool u a)
  let B := fun ω : s.Support l pool u ↦ s.belowBound l pool u i (confidence m T δ) ω.val
  have eq : s.success l pool u i (confidence m T δ) = P.prob B := by
    rw [success, ← sum_filter]
    simp only [History.prob, w, B]
    exact sum_subtype (p := fun y ↦ 0 < s.tapeWeight l pool u y)
      _ (fun y ↦ by simp) (fun y ↦ if s.belowBound l pool u i (confidence m T δ) y
        then s.tapeWeight l pool u y else 0)
  rw [eq]
  refine ⟨?_, (P.prob_mono (B := fun _ ↦ True) (fun _ _ ↦ trivial)).trans_eq P.prob_true⟩
  refine le_trans (by linarith [failure_pair hm ht hd] :
    1 - δ / 2 ≤ 1 - failure m T (confidence m T δ)) (p.high_probability hk ?_)
  intro ω good v hv
  exact (p.path ω).rate_exact (unit_guarantee ht hi.le hl) good (g.cv_Q K i)
    (a.optimal (g.past T ω.val)) hv

variable {S : Type} [MeasurableSpace S]

/-- The event is an intersection indexed by all comparator plans. The intersection is closed
in the array of masses and losses, even for an uncountable feasible set. -/
lemma measurable_comparison {k : ℕ} {E : Type} [Fintype E] {x : S → Path k E}
    (U : Set (Plan k E)) (B : ℝ)
    (hq : ∀ t h e, Measurable (fun r ↦ (x r h).q t e))
    (hl : ∀ t h e, Measurable (fun r ↦ (x r h).ell t e)) :
    MeasurableSet {r | ∀ v ∈ U, (x r).regret T v ≤ B} := by
  let A := ℕ → Fin k → E → ℝ × ℝ
  let data : S → A := fun r t h e ↦ ((x r h).q t e, (x r h).ell t e)
  have hdata : Measurable data :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun h ↦
      measurable_pi_iff.mpr fun e ↦ (hq t h e).prodMk (hl t h e)
  let f := fun v : Plan k E ↦ fun z : A ↦
    ∑ t ∈ range T, ∑ h, ∑ e, ((z t h e).1 - v (h,e)) * (z t h e).2
  have hc : IsClosed {z | ∀ v ∈ U, f v z ≤ B} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_iInter
    intro _
    apply isClosed_le _ continuous_const
    unfold f
    fun_prop
  exact hdata hc.measurableSet

variable (v : S → g.Strategies K T)
variable (hv : ∀ j σ t e, Measurable (fun r ↦ (v r j).policy σ t e))

include hv in
lemma measurable_joint (j : Bool) (t : ℕ) (σ : g.Memory T) (e : D j) :
    Measurable (fun r ↦ joint (v r) j t σ e) := by
  cases j
  · exact hv 0 σ t e
  · exact hv 1 σ t e

include hv in
lemma measurable_projected (j : Fin 2) (t : ℕ) (σ : g.Memory T)
    (e : Fin (K j) × Code D) : Measurable (fun r ↦ projected (v r) j t σ e) := by
  unfold projected project
  cases e.2 (j == 1) with
  | none => exact measurable_const
  | some d => exact measurable_joint v hv _ _ _ d

include hv in
lemma measurable_tape (y : g.Tape T) : Measurable (fun r ↦ s.tapeWeight l pool (v r) y) := by
  unfold tapeWeight
  apply Finset.measurable_prod
  intro t _
  have m : ∀ j, Measurable (fun r ↦ (s.ix l pool j (g.draw t y)).elim (1 : ℝ)
      (projected (v r) j t (g.past t y))) := by
    intro j
    cases s.ix l pool j (g.draw t y) with
    | none => exact measurable_const
    | some e => exact measurable_projected v hv _ _ _ e
  exact (measurable_const.mul (m 0)).mul (m 1)

include hv in
lemma measurable_success : Measurable (fun r ↦ s.success l pool (v r) i I) := by
  unfold success
  apply Finset.measurable_sum
  intro y _
  have hw := measurable_tape (s := s) (l := l) (pool := pool) v hv y
  refine Measurable.ite (measurableSet_lt measurable_const hw) (Measurable.ite ?_ hw
    measurable_const) measurable_const
  let samples : Path (K i) (Code D) := fun j ↦
    ⟨fun t ↦ s.action l pool i (g.past T y) t j, 0, 0, 0, 0, 0⟩
  let B := samples.bound T (regretBound T I)
  refine measurable_comparison (T := T) (x := fun r ↦ s.trajectory l pool (v r) i y)
    (g.Q K i) B ?_ ?_
  · intro t h e
    simpa only [trajectory, localPath, projected, joint_eq] using
      measurable_projected v hv i t (g.past T y) (h,e)
  · intro t h e
    simp only [trajectory, means, cf]
    apply Finset.measurable_sum
    intro z _
    exact (measurable_const.mul (measurable_joint v hv _ _ _ _)).mul measurable_const

include hv in
/-- Condition on the independent random seed of the opponent, then average the resulting
finite trajectory laws. -/
theorem randomized_regret (μ : Measure S) [IsProbabilityMeasure μ]
    (hm : 0 < m) (ht : 0 < T) (hd : 0 < δ) (hd' : δ < 1) (hk : K i ≤ m)
    (base : ∀ r j t, t ≤ T → ∀ σ : g.Memory T, joint (v r) j t σ ∈ g.U j)
    (a : ∀ r, s.Implements l pool i (v r i) (confidence m T δ) 1 (name (i == 1))) :
    1 - δ / 2 ≤ ∫ r, s.success l pool (v r) i (confidence m T δ) ∂μ := by
  let f := fun r ↦ s.success l pool (v r) i (confidence m T δ)
  have h : ∀ r, f r ∈ Set.Icc (1 - δ / 2) 1 :=
    fun r ↦ adaptive_regret (name := name) hm ht hd hd' hk (base r) (a r)
  have hf : Measurable f := measurable_success v hv
  have hint : Integrable f μ := by
    refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable <|
      Filter.Eventually.of_forall fun r ↦ ?_
    rw [norm_eq_abs, abs_of_nonneg (show 0 ≤ f r by linarith [(h r).1])]
    exact (h r).2
  simpa [f] using integral_mono (integrable_const (1 - δ / 2)) hint (fun r ↦ (h r).1)

end
end AdaptiveFTRL.GameTree.Selection
