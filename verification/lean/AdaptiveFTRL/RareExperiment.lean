import AdaptiveFTRL.Coins
import AdaptiveFTRL.Foundations.RareMenu

/-!
# Cost of the rare-menu experiment

On the reference instance every draw is common. A measurable finite
stopping time on that instance is therefore a function of the seed alone.
On either alternative, the seed is unchanged and the indicators of a rare
visit form an independent Bernoulli sequence. The conclusion allows an
infinite expectation even when each seed has a finite stopping time.
-/

namespace AdaptiveFTRL.RareExperiment

open Coins MeasureTheory Filter Finset Real
open scoped Classical ENNReal Topology
noncomputable section
set_option autoImplicit false

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
variable (τ : Z → ℕ) (ht : Measurable τ)

include ht in
lemma total :
    Tendsto (fun N ↦ ∑ n ∈ range N, μ.real {z | τ z = n}) atTop (𝓝 1) := by
  let S := fun n ↦ {z | τ z = n}
  have hs (n) : MeasurableSet (S n) := (measurableSet_singleton _).preimage ht
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj ↦ h (Eq.trans (Eq.symm hi) hj)
  have hu : (⋃ n, S n) = Set.univ := by ext; simp [S]
  have he : ∑' n, μ (S n) = 1 := by rw [← measure_iUnion hd hs, hu, measure_univ]
  have h := ENNReal.hasSum_toReal (show ∑' n, μ (S n) ≠ ⊤ by rw [he]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _), he, ENNReal.toReal_one] at h
  exact h.tendsto_sum_nat

include ht in
lemma truncated (N : ℕ) :
    ((∑ n ∈ range N, μ.real {z | τ z = n} * n : ℝ) : EReal)
      ≤ ((∫⁻ z, (τ z : ℝ≥0∞) ∂μ) : EReal) := by
  let S := fun n ↦ {z | τ z = n}
  let f := fun n ↦ (S n).indicator (fun _ ↦ (n : ℝ≥0∞))
  have hs (n) : MeasurableSet (S n) := (measurableSet_singleton _).preimage ht
  have hf (n) : Measurable (f n) := measurable_const.indicator (hs n)
  apply real_le_integral
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg _))]
  calc
    _ = ∫⁻ z, ∑ n ∈ range N, f n z ∂μ := by
      rw [lintegral_finsetSum _ (fun n _ ↦ hf n)]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal,ENNReal.ofReal_natCast,
        mul_comm,lintegral_indicator_const (hs n)]
    _ ≤ _ := by
      apply lintegral_mono
      intro z
      change ∑ n ∈ range N, f n z ≤ ↑(τ z)
      by_cases hz : τ z ∈ range N
      · rw [sum_eq_single_of_mem (τ z) hz]
        · simp [f, S]
        · intro n _ ne
          simp [f, S, Ne.symm ne]
      · rw [sum_eq_zero]
        · exact bot_le
        · intro n hn
          have ne : τ z ≠ n := fun h ↦ hz (h ▸ hn)
          simp [f, S, ne]

def chance (H ε : ℝ) (hH : 0 < H) (he : 0 < ε) (he' : ε ≤ H/6) : Chance :=
  ⟨3*ε/H, (by positivity), (div_le_iff₀ hH).mpr (by linarith)⟩

include ht in
/-- Proposition on the common-instance sample size, with an arbitrary
seed law and the actual product measure of the alternative experiments. -/
theorem expected_cost (H ε δ : ℝ) (hH : 0 < H) (he : 0 < ε) (he' : ε ≤ H/6)
    (hd : 0 < δ) (hd' : δ < 1/2)
    (r : Z → ℝ) (test : Bool → Z → List Bool → Bool)
    (out : Bool → Z → List Bool → ℝ)
    (same : ∀ j a t, t ≤ τ a → test j a (List.replicate t false) = decide (t = τ a))
    (deploy : ∀ j a, out j a (List.replicate (τ a) false) = r a) :
    let p := chance H ε hH he he'
    let P := iid μ (coin p)
    let hist := fun (x : Z × (ℕ → Bool)) (t : ℕ) ↦ List.ofFn (fun i : Fin t ↦ x.2 i.val)
    let gap := fun (j : Bool) a ↦ H*p.val*(if j then a else 1-a)
    (∀ j, P.real {x | ∃ t, test j x.1 (hist x t) = true ∧
        (∀ s < t, test j x.1 (hist x s) ≠ true) ∧ ε < gap j (out j x.1 (hist x t))} ≤ δ) →
    ((H/(6*ε) * log (1/(2*δ)) : ℝ) : EReal) ≤ ((∫⁻ z, (τ z : ℝ≥0∞) ∂μ) : EReal) := by
  intro p P hist gap accuracy
  let S := fun n ↦ {z | τ z = n}
  let C := fun _ : ℕ ↦ ({false} : Set Bool)
  let avoid := fun n t ↦ {x : Z × (ℕ → Bool) | τ x.1 = n ∧ ∀ s < t, x.2 s = false}
  have hs (n) : MeasurableSet (S n) := (measurableSet_singleton _).preimage ht
  have hc (i) : MeasurableSet (C i) := MeasurableSet.of_discrete
  have eq (n t) : avoid n t = box (S n) C t := by
    ext
    simp [avoid,mem_box,S,C]
  have marginal (n) : P.real {x | τ x.1 = n} = μ.real (S n) := by
    have empty : {x : Z × (ℕ → Bool) | τ x.1 = n} = box (S n) C 0 := by
      rw [← eq n 0]
      ext
      simp [avoid]
    rw [empty, mass μ _ _ _ _ hc]
    simp
  have add (n B) (d : Disjoint (avoid n n) B) :
      P.real (avoid n n ∪ B) = P.real (avoid n n) + P.real B := by
    rw [Set.union_comm, add_comm]
    apply measureReal_union d.symm
    rw [eq]
    exact measurable_box _ (hs n) hc
  have step (n t) : P.real (avoid n (t+1)) = P.real (avoid n t) * (1-p.val) := by
    rw [eq,eq,Coins.next μ _ _ _ _ hc, ← Coins.miss p]
  have law : Tendsto (fun N ↦ ∑ n ∈ range N, P.real {x | τ x.1 = n}) atTop (𝓝 1) := by
    simp_rw [marginal]
    exact total μ τ ht
  have bound := Foundations.RareMenu.result H ε δ hH he he' hd hd' P.real measureReal_empty
    (fun _ _ s ↦ measureReal_mono s) measureReal_union_le τ r test out same deploy
    add step law accuracy
  refine bound.trans (iSup_le fun N ↦ ?_)
  simp_rw [marginal]
  exact truncated μ τ ht N

end
end AdaptiveFTRL.RareExperiment
