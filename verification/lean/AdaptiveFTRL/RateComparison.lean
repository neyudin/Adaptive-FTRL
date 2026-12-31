import AdaptiveFTRL.Schedule

/-!
# Interpreting the rates

These comparisons use the same count on both sides. They do not identify counts
from two runs, even if those runs use the same initial seed.
-/

namespace AdaptiveFTRL

open Real
noncomputable section
set_option autoImplicit false

variable {r n I κ q z : ℝ}

theorem rate_regimes (hr : 0 < r) (hn : 0 ≤ n) :
    rate r 0 = r ∧
    (r^2*n ≤ 1 → rate r n ∈ Set.Icc (r/2) r) ∧
    (1 ≤ r^2*n → rate r n ∈ Set.Icc (1/(2*r*n)) (1/(r*n))) := by
  have h : 0 < 1+r^2*n := by positivity
  refine ⟨by simp [rate],fun he ↦ ?_,fun he ↦ ?_⟩
  · rw [rate]
    refine ⟨div_le_div_of_nonneg_left hr.le h (by linarith), ?_⟩
    exact div_le_self hr.le (by linarith only [show 0 ≤ r^2*n by positivity])
  · have hp := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one he) (sq_nonneg r)
    rw [rate,Set.mem_Icc, le_div_iff₀ h, div_le_iff₀ h, div_mul_eq_mul_div, div_mul_eq_mul_div]
    rw [div_le_iff₀ (by positivity : 0 < 2*r*n), le_div_iff₀ (by positivity : 0 < r*n)]
    constructor <;> linarith

/-- Ratio of the regularization weights after a positive estimate. -/
theorem unit_ratio (hr : 0 < r) (hn : 0 < n) :
    weight r n / (r*(1+n)) = (1/r^2+n)/(1+n) := by
  rw [weight,if_pos hn,inverseRate]
  field_simp

theorem unit_offset (hr : 0 < r) (hn : 0 ≤ n) (hi : 0 ≤ I)
    (hq : 0 ≤ q) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    let g := (4*I + 1/r)/(1+n)
    z/(q+g) ≤ 1/(q+g) ∧ 1/(q+g) ≤ r*(1+n) ∧
      (1+n ≤ 1/r → 1 ≤ g) := by
  intro g
  have hp : 0 < 1+n := by positivity
  have hg : 0 < g := by unfold g; positivity
  refine ⟨div_le_div_of_nonneg_right hz.2 (by positivity), ?_, ?_⟩
  · calc
      _ ≤ 1/((1/r)/(1+n)) := one_div_le_one_div_of_le (by positivity)
        ((div_le_div_of_nonneg_right (by linarith) hp.le).trans (le_add_of_nonneg_left hq))
      _ = _ := by field_simp
  · intro h
    exact (one_le_div hp).mpr (by linarith)

theorem multiplier (I κ a b : ℝ) (hr : 0 < r) (hn : 0 ≤ n) :
    b*((κ + 2*I*r)*(a*rate r n)) = a*b*offset I κ r n := by
  rw [offset_eq hr hn]
  ring

namespace Comparisons

lemma per_epoch {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x / (1+log (1+x)/log 2) < y / (1+log (1+y)/log 2) := by
  have hy := hx.trans hxy
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have lx := log_pos (show 1 < 1+x by linarith)
  have ly := log_pos (show 1 < 1+y by linarith)
  have hu := log_le_sub_one_of_pos (show 0 < (1+y)/(1+x) by positivity)
  rw [log_div (by positivity) (by positivity)] at hu
  have hl := log_le_sub_one_of_pos (show 0 < (1+x)⁻¹ by positivity)
  rw [log_inv] at hl
  have h : x * (log (1+y)-log (1+x)) ≤ (y-x) * log (1+x) := by
    refine le_trans (mul_le_mul_of_nonneg_left hu hx.le) ?_
    have eq : x * ((1+y)/(1+x)-1) = (y-x)*(1-(1+x)⁻¹) := by
      field_simp
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  field_simp
  linarith [mul_pos (sub_pos.mpr hxy) h₂]

/-- The initial Adaptive FTRL offset strictly increases with the prescribed budget. -/
theorem initial_offset {A H t s δ : ℝ} (ha : 1 ≤ A) (hh : 0 < H) (ht : 1 ≤ t)
    (hs : t < s) (hd : 0 < δ) (hd' : δ < 1) :
    let g := fun x ↦ √(2*log (3*A*x/δ)*H*x / ((1+log (1+x)/log 2)*A))
    g t < g s := by
  intro g
  have a : 0 < A := by linarith
  have x : 0 < t := by linarith
  have y := x.trans hs
  have l₁ := log_pos (show 1 < 3*A*t/δ by
    rw [lt_div_iff₀ hd]; nlinarith)
  have l₂ := log_lt_log (show 0 < 3*A*t/δ by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hs (by positivity)) hd)
  have form (z : ℝ) :
      g z = √((2*H/A) * (log (3*A*z/δ)*(z/(1+log (1+z)/log 2)))) := by
    unfold g
    congr 1
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [form,form]
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ly := log_pos (show 1 < 1+s by linarith)
  apply sqrt_lt_sqrt (by have := log_pos (show 1 < 1+t by linarith); positivity)
  exact mul_lt_mul_of_pos_left
    ((mul_lt_mul_of_pos_left (per_epoch x hs) l₁).trans_le
      (mul_le_mul_of_nonneg_right l₂.le (by positivity))) (by positivity)

end Comparisons
end
end AdaptiveFTRL
