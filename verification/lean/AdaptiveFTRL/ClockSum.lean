import AdaptiveFTRL.ArmInformation

/-!
# Summing the arm inequalities

This is the finite-mean calculation in Appendix F. The proof with an
explicit deterministic cutoff is in Foundations.IntegratedClock.
-/

namespace AdaptiveFTRL.ClockLaw

open Coins MeasureTheory Real Finset Filter
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

variable {Z : Type} [MeasurableSpace Z] {k : ℕ}
variable (r : Rule k Z) (μ : Measure Z) [IsProbabilityMeasure μ]
variable (ε δ : ℝ)

lemma failure_count (he : 0 < ε) (x : Stream Z) (ht : time r k x < ∞) :
    (k:ℝ)-1 ≤ ∑ j, (error r ε j).indicator (fun _ ↦ (1:ℝ)) x := by
  have stop : ∃ t, r.testX k x.1 (history x t) = true := by
    by_contra! never
    exact ht.ne (time_never r k x never)
  let t := Nat.find stop
  have hs : r.testX k x.1 (history x t) = true := Nat.find_spec stop
  let p := r.out x.1 (history x t)
  have large (j : Fin k) (hj : x ∉ error r ε j) : 3/4 ≤ p j := by
    by_contra! h
    have b : ε < 4*ε*(1-p j) := by nlinarith [mul_pos he (sub_pos.mpr h)]
    exact hj ⟨t,hs,fun s l ↦ Nat.find_min stop l,b⟩
  have few : (univ.filter (fun j ↦ x ∉ error r ε j)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra neq
    have h : ∑ l ∈ ({i,j} : Finset (Fin k)), p l ≤ ∑ l, p l :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ ↦ r.nonneg _ _ l)
    rw [sum_insert (by simp [neq]),sum_singleton,show ∑ l, p l = 1 from r.valid _ _] at h
    linarith [large _ (mem_filter.mp hi).2,large _ (mem_filter.mp hj).2]
  have sc := card_filter_add_card_filter_not (s := univ) (fun j ↦ x ∈ error r ε j)
  rw [card_univ,Fintype.card_fin] at sc
  unfold Set.indicator
  rw [sum_boole]
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : k ≤ (univ.filter fun j ↦ x ∈ error r ε j).card + 1)

theorem failure_probability (P : Measure (Stream Z)) [IsProbabilityMeasure P]
    (he : 0 < ε) (finite : (∫⁻ x, time r k x ∂P) ≠ ∞) :
    (k:ℝ)-1 ≤ ∑ j, P.real (error r ε j) := by
  let f := fun j ↦ (error r ε j).indicator (fun _ ↦ (1:ℝ))
  have hf (j) : Integrable (f j) P :=
    (integrable_const _).indicator (measurable_error r ε j)
  have h : (fun _ ↦ (k:ℝ)-1) ≤ᵐ[P] fun x ↦ ∑ j, f j x :=
    (ae_lt_top (measurable_time r k) finite).mono (failure_count r ε he)
  have hi : Integrable (fun x ↦ ∑ j, f j x) P :=
    integrable_finsetSum _ fun j _ ↦ hf j
  have b := integral_mono_ae (integrable_const _) hi h
  rw [integral_finsetSum _ (fun j _ ↦ hf j)] at b
  have e (j) : ∫ x, f j x ∂P = P.real (error r ε j) := by
    unfold f
    rw [integral_indicator_const _ (measurable_error r ε j),smul_eq_mul,mul_one]
  simpa [e] using b

lemma divergence_upper (he : 0 < ε) (he' : ε ≤ 1/16) :
    -log (1 - 64*ε^2)/2 ≤ 128*ε^2/3 := by
  have bound : 3/4 ≤ 1-64*ε^2 := by nlinarith
  have h : 0 < 1-64*ε^2 := by linarith
  have b := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at b
  have c : (1-64*ε^2)⁻¹ ≤ 1 + 256*ε^2/3 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_le_mul_of_nonneg_right bound (sq_nonneg ε)]
  linarith

theorem summed_cost (hk : 4 ≤ k) (he : 0 < ε) (he' : ε ≤ 1/16)
    (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    let P := law r μ (biased ε he he')
    let E := ∫⁻ x, time r 1 x ∂P none
    let D := -log (1-64*ε^2)/2
    let M := log (1/δ)
    (∀ n, n = 1 ∨ n = k → (P none).real (disagreement r n) = 0) →
    (∀ j, (P (some j)).real (error r ε j) ≤ δ) →
    E ≠ ∞ →
    5 * k / 12 * M ≤ ((k:ℝ)-1)*M - k*log 2 ∧
    ((k:ℝ)-1)*M - k*log 2 ≤ D*E.toReal ∧ D ≤ 128*ε^2/3 ∧
    k*M/(128*ε^2) ≤ E.toReal := by
  intro P E D M agree accuracy finite
  let q := biased ε he he'
  let N := fun j ↦ ∫⁻ x, count r j x ∂P none
  let p := fun j ↦ (P none).real (error r ε j)
  have transfer : E = ∫⁻ x, time r k x ∂P none := fair_mean r μ q agree
  have ht : (∫⁻ x, time r k x ∂P none) ≠ ∞ := transfer ▸ finite
  have ne : ∑ j, N j = E := (sum_count_means r μ q).trans transfer.symm
  have nf (j) : N j ≠ ∞ := by
    have h : N j ≤ ∑ i, N i := single_le_sum (f := N) (fun _ _ ↦ bot_le) (mem_univ j)
    exact ne_top_of_le_ne_top finite (h.trans_eq ne)
  have nn : 0 ≤ D := by
    rw [show D = divergence q from (value_of_divergence ε he he').symm]
    exact divergence_nonneg q (by change 0 < 1/2+4*ε; linarith)
      (by change 1/2+4*ε < 1; linarith)
  have small : D ≤ 128*ε^2/3 := divergence_upper ε he he'
  have per (j) : p j * M - log 2 ≤ D * (N j).toReal := by
    have hl : ENNReal.ofReal (p j*M-log 2) ≤ ENNReal.ofReal D * N j :=
      arm_cost r μ j ε δ he he' (by linarith) (accuracy j)
    have hb := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (nf j))).mp hl
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal nn] at hb
  have summed := sum_le_sum (s := univ) (fun j _ ↦ per j)
  rw [sum_sub_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum,← ENNReal.toReal_sum (fun j _ ↦ nf j),ne] at summed
  have hl : 3 * log 2 ≤ M := by
    have h : (2:ℝ)^3 ≤ 1/δ := (le_div_iff₀ hd).mpr (by linarith)
    have hb := Real.log_le_log (by norm_num) h
    rw [log_pow] at hb
    norm_num only [Nat.cast_ofNat] at hb
    exact hb
  have hm : 0 ≤ M := le_trans (by positivity) hl
  have mass : (k:ℝ) - 1 ≤ ∑ j, p j := failure_probability r ε (P none) he ht
  have cost : ((k:ℝ)-1)*M - k*log 2 ≤ D*E.toReal :=
    (sub_le_sub (mul_le_mul_of_nonneg_right mass hm) le_rfl).trans summed
  have four : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have low : 5 * k / 12 * M ≤ ((k:ℝ)-1)*M - k*log 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)]
  refine ⟨low,cost,small,?_⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 128*ε^2)).mpr
  have upper := (low.trans cost).trans
    (mul_le_mul_of_nonneg_right small ENNReal.toReal_nonneg)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hm]

end
end AdaptiveFTRL.ClockLaw
