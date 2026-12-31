import AdaptiveFTRL.Widths

/-!
# Episode budgets

The two-term estimate gives a sharper logarithmic factor at small target gaps. For arbitrary
targets the simpler estimate with coefficient `gamma I` is useful.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {H T : ℕ} {K : Fin 2 → ℕ} {I ε A B C L : ℝ}

lemma root_term {x : ℝ} (ht : 0 < T) (he : 0 ≤ ε) (hb : A^2 * x^2 ≤ ε^2 * T) :
    A / √(T : ℝ) * x ≤ ε := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow, mul_pow, sq_sqrt (by positivity)]

lemma linear_term {x : ℝ} (ht : 0 < T) (hb : B * x ≤ ε * T) :
    B / T * x ≤ ε := by
  rwa [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]

namespace Widths
variable {v : Widths K}

lemma coarse_budget (ht : 0 < T) (he : 0 < ε)
    (hv : ∀ i j, v i j ≤ T) (hB : v.roots^2 ≤ B)
    (hb : (gamma I)^2 * B / ε^2 ≤ T) : v.gapBound T (22 * I) (25 * I^2) ≤ ε := by
  rw [div_le_iff₀ (by positivity)] at hb
  refine (v.gapBound_gamma hv I ht).trans ?_
  rw [← div_mul_eq_mul_div]
  apply root_term ht he.le
  exact (mul_le_mul_of_nonneg_left hB (sq_nonneg _)).trans (by linarith)

lemma small_budget (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ 30)
    (hB : v.roots^2 ≤ B) (hb : 2000 * I^2 * B / ε^2 ≤ T) :
    v.gapBound T (22 * I) (25 * I^2) ≤ ε := by
  rw [div_le_iff₀ (by positivity)] at hb
  have hs := mul_le_mul_of_nonneg_left hB (sq_nonneg I)
  have hn := mul_nonneg (sq_nonneg I) (sq_nonneg v.roots)
  refine (v.gapBound_sq I T).trans ?_
  have h1 : 22 * I / √(T : ℝ) * v.roots ≤ ε / 2 := by
    apply root_term ht (by positivity)
    linarith only [hb, hs, hn]
  have h2 : 25 * I^2 / T * v.roots^2 ≤ ε / 2 := by
    apply linear_term ht
    linarith only [hb, hs, mul_le_mul_of_nonneg_right he'
      (show 0 ≤ ε * T by positivity), show 0 ≤ ε * T by positivity]
  linarith

/-- Unknown trees at the known-tree rate. -/
theorem hc_budget (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ H) (hk : ∀ i, K i ≤ H)
    (hC : v.total ≤ C) (hb : 4000 * I^2 * H * C / ε^2 ≤ T) :
    v.gapBound T (22 * I) (25 * I^2) ≤ ε := by
  rw [div_le_iff₀ (by positivity)] at hb
  have hH : 0 < (H : ℝ) := he.trans_le he'
  have hc := v.total_nn.trans hC
  have hs := (v.roots_cauchy hk).trans (mul_le_mul_of_nonneg_left hC (by positivity))
  have h1 : 22 * I / √(T : ℝ) * v.roots ≤ ε / 2 := by
    apply root_term ht (by positivity)
    linarith only [hb, mul_le_mul_of_nonneg_left hs (sq_nonneg I),
      show 0 ≤ I^2 * H * C by positivity]
  have h2 : 25 * I^2 / T * v.total ≤ ε / 2 := by
    apply linear_term ht
    apply le_of_mul_le_mul_right _ hH
    linarith only [hb, mul_le_mul_of_nonneg_left hC (show 0 ≤ I^2 * H by positivity),
      mul_le_mul_of_nonneg_right he' (show 0 ≤ ε * T by positivity),
      show 0 ≤ ε * T * H by positivity]
  unfold gapBound
  linarith

/-- The exploration parameter `√I` needs only one factor of the confidence logarithm. -/
theorem confidence_budget (ht : 0 < T) (hi : 0 < I) (he : 0 < ε) (he' : ε ≤ H)
    (hk : ∀ i, K i ≤ H) (hC : v.total ≤ C) (hl : 1 ≤ L)
    (hb : 1800 * I * L^2 * H * C / ε^2 ≤ T) :
    v.gapBound T (15 * √I * L) (12 * I * L) ≤ ε := by
  rw [div_le_iff₀ (by positivity)] at hb
  have hH : 0 < (H : ℝ) := he.trans_le he'
  have hL : 0 < L := by linarith
  have hs := (v.roots_cauchy hk).trans (mul_le_mul_of_nonneg_left hC (by positivity))
  have h1 : 15 * √I * L / √(T : ℝ) * v.roots ≤ ε / 2 := by
    apply root_term ht (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt hi.le]
    linarith only [hb, mul_le_mul_of_nonneg_left hs (show 0 ≤ I * L^2 by positivity)]
  have h2 : 12 * I * L / T * v.total ≤ ε / 2 := by
    apply linear_term ht
    apply le_of_mul_le_mul_right _ (mul_pos hH hL)
    have hh := he'.trans (le_mul_of_one_le_right hH.le hl)
    linarith only [hb, mul_le_mul_of_nonneg_left hC (show 0 ≤ I * L^2 * H by positivity),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ ε * T by positivity),
      show 0 ≤ ε * T * H * L by positivity]
  unfold gapBound
  linarith

end Widths
end
end AdaptiveFTRL
