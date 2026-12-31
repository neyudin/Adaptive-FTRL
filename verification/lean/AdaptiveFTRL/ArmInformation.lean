import AdaptiveFTRL.BinaryInformation
import AdaptiveFTRL.ClockDivergence

/-!
# Information from a single arm in Proposition 23

The finite-horizon argument first records whether the error occurred
before the cutoff. The increasing union of these events is the error
event on the full stream, including only paths on which a stop occurs.
The expected pull count is an extended integral, so the conclusion does
not require a separate moment hypothesis.
-/

namespace AdaptiveFTRL.ClockLaw

open Coins MeasureTheory Real Finset Filter BinaryInformation
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

variable {Z : Type} [MeasurableSpace Z] {k : ℕ}
variable (r : Rule k Z) (μ : Measure Z) [IsProbabilityMeasure μ]
variable (q : Chance) (j : Fin k) (ε δ : ℝ)

theorem information (hq : 0 < q.val) (hq' : q.val < 1) (hd : δ < 1)
    (accuracy : (law r μ q (some j)).real (error r ε j) ≤ δ) (m : ℕ) :
    let p := (law r μ q none).real (truncated r j ε m)
    let u := (law r μ q (some j)).real (truncated r j ε m)
    p * log (1/δ) - log 2 ≤ kl p u ∧ kl p u ≤ divergence q * expectedPulls r μ q j m := by
  intro p u
  let P := law r μ q none
  let A := truncated r j ε m
  let L := stopped r q j m
  have h : ∀ x, 0 < L x := stopped_positive r q j hq hq' m
  have hl : Integrable L P := ((knows_stopped r 0 q j m).formula P).1
  have hm := failure_mass r μ q j ε m m le_rfl
  have ha : MeasurableSet A := truncated_measurable r j ε m
  constructor
  · apply lower measureReal_nonneg measureReal_le_one measureReal_nonneg _ _ hd
    · intro hp
      exact (positive P A L h hl hp).trans_eq hm
    · refine le_trans (measureReal_mono ?_) accuracy
      rintro x ⟨s,_,hx⟩
      exact ⟨s,hx⟩
  · have hk : Known r 0 m (fun x ↦ -log (L x)) :=
      fun _ _ e ↦ congrArg (fun z ↦ -log z) (knows_stopped r 0 q j m _ _ e)
    have hi := (hk.formula P).1
    have b := processing P A L ha h hl hi (unit_mass r q j μ m)
    unfold P A L at b
    rw [hm,chain_rule r μ q j hq hq' m] at b
    exact b

/-- Number of requests made for j before the row player stops. -/
def count (x : Stream Z) : ℝ≥0∞ :=
  ∑' t, (drew r j t).indicator (fun _ ↦ (1 : ℝ≥0∞)) x

lemma counts_sum (x : Stream Z) : ∑ j, count r j x = time r k x := by
  unfold count time
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin k)), ENNReal.tsum_comm]
  apply tsum_congr
  intro t
  rw [tsum_fintype]
  by_cases h : x ∈ waitX r k t
  · rw [Set.indicator_of_mem h, sum_eq_single_of_mem (pull r x t) (mem_univ _)]
    · exact Set.indicator_of_mem (show x ∈ drew r (pull r x t) t from ⟨h,rfl⟩) _
    · intro i _ hi
      exact Set.indicator_of_notMem (fun e ↦ hi e.2.symm) _
  · rw [Set.indicator_of_notMem h]
    exact sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun e ↦ h e.1) _

omit [IsProbabilityMeasure μ] in
lemma count_mean :
    ∫⁻ x, count r j x ∂law r μ q none = ∑' t, (law r μ q none) (drew r j t) := by
  have hm (t) : MeasurableSet (drew r j t) :=
    (knows_draw (r := r) (t := t) (ε := 0) j).event
  let f := fun t ↦ (drew r j t).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf (t) : AEMeasurable (f t) (law r μ q none) :=
    (measurable_const.indicator (hm t)).aemeasurable
  unfold count
  rw [lintegral_tsum hf]
  apply tsum_congr
  intro t
  rw [lintegral_indicator_const (hm t),one_mul]

theorem full_information (hq : 0 < q.val) (hq' : q.val < 1) (hd : δ < 1)
    (accuracy : (law r μ q (some j)).real (error r ε j) ≤ δ) :
    ENNReal.ofReal ((law r μ q none).real (error r ε j) * log (1/δ) - log 2) ≤
      ENNReal.ofReal (divergence q) * ∫⁻ x, count r j x ∂law r μ q none := by
  have lim := ((failure_limit r j (law r μ q none) ε).mul_const (log (1/δ))).sub_const (log 2)
  apply le_of_tendsto (ENNReal.tendsto_ofReal lim)
  refine Eventually.of_forall fun m ↦ ?_
  have b := information r μ q j ε δ hq hq' hd accuracy m
  refine (ENNReal.ofReal_le_ofReal (b.1.trans b.2)).trans ?_
  rw [ENNReal.ofReal_mul (divergence_nonneg q hq hq'),count_mean]
  apply mul_le_mul_right
  unfold expectedPulls
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
  refine le_trans ?_ (ENNReal.sum_le_tsum (range m))
  exact le_of_eq (sum_congr rfl fun _ _ ↦ ofReal_measureReal)

/-- The displayed inequality for arm j on the infinite experiment,
including the exact divergence for the shift 4ε. -/
theorem arm_cost (he : 0 < ε) (he' : ε ≤ 1/16) (hd : δ < 1) :
    let P := law r μ (biased ε he he')
    (P (some j)).real (error r ε j) ≤ δ →
    ENNReal.ofReal ((P none).real (error r ε j) * log (1/δ) - log 2) ≤
      ENNReal.ofReal (-log (1-64*ε^2)/2) * ∫⁻ x, count r j x ∂P none := by
  intro P ha
  have hq : 0 < (biased ε he he').val := by change 0 < 1/2+4*ε; linarith
  have hq' : (biased ε he he').val < 1 := by change 1/2+4*ε < 1; linarith
  rw [← value_of_divergence ε he he']
  exact full_information r μ _ j ε δ hq hq' hd ha

lemma measurable_time (n : ℕ) : Measurable (time r n) := by
  unfold time
  exact Measurable.tsum fun i ↦ measurable_const.indicator (measurable_wait r n i)

lemma measurable_count : Measurable (count r j) := by
  unfold count
  exact Measurable.tsum fun t ↦ measurable_const.indicator
    ((knows_draw (r := r) (ε := 0) (t := t) j).event)

omit [IsProbabilityMeasure μ] in
lemma sum_count_means :
    ∑ j, ∫⁻ x, count r j x ∂law r μ q none = ∫⁻ x, time r k x ∂law r μ q none := by
  rw [← lintegral_finsetSum _ (fun j _ ↦ measurable_count r j)]
  simp_rw [counts_sum]

theorem fair_mean (agree : ∀ n, n = 1 ∨ n = k →
    (law r μ q none).real (disagreement r n) = 0) :
    ∫⁻ x, time r 1 x ∂law r μ q none = ∫⁻ x, time r k x ∂law r μ q none := by
  have h (n) (hn : n = 1 ∨ n = k) : ∀ᵐ x ∂law r μ q none, x ∉ disagreement r n := by
    rw [ae_iff]
    simpa using ((measureReal_eq_zero_iff).mp (agree n hn))
  apply lintegral_congr_ae
  filter_upwards [h 1 (.inl rfl), h k (.inr rfl)] with x a b
  apply tsum_congr
  intro t
  have hx : x ∈ waitX r 1 t ↔ x ∈ waitX r k t :=
    (not_not.mp (fun no ↦ a ⟨t,no⟩)).trans (not_not.mp (fun no ↦ b ⟨t,no⟩)).symm
  simp only [Set.indicator,hx]

end
end AdaptiveFTRL.ClockLaw
