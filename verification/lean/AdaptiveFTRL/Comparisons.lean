import AdaptiveFTRL.Widths

/-!
# Comparisons used to interpret the bounds

The inequalities here concern the formulas in the paper. Fitted exponents and sample
means are calculated from the archived runs by the analysis scripts.
-/

namespace AdaptiveFTRL

open Finset Real Filter
noncomputable section
set_option autoImplicit false

lemma dom_term_strict {v T : ℕ} {I : ℝ} (hv : 0 < v) (hi : 0 < I)
    (h : 2 * I^2 * v ≤ T) :
    25 * I^2 * v < 22 * I * √((T : ℝ) * v) := by
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow (22 * I), sq_sqrt (by positivity)]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ I^2 * v by positivity)
  linarith only [hh, show 0 < I^4 * (v : ℝ)^2 by positivity]

namespace Comparisons

/-- Index the estimator only by visits to the action. Between visits it does not change. -/
theorem visit_growth {γ : ℝ} (hg : 0 < γ) (q m : ℕ → ℝ) (init : m 0 = 1)
    (nn : ∀ j, 0 ≤ q j) (step : ∀ j, m (j+1) = m j + 1 / (q j + γ / m j)) (k : ℕ) :
    0 < m k ∧ m k ≤ (1 + 1 / γ)^k := by
  induction k with
  | zero => simp [init]
  | succ k ih =>
    have hp := ih.1
    have hn := nn k
    rw [step, pow_succ]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ m k + 1 / (γ / m k) := by
        exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by linarith))
      _ = m k * (1 + 1 / γ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ih.2 (by positivity)

theorem offset_visits {γ : ℝ} (hg : 1 < γ) (q m : ℕ → ℝ) (init : m 0 = 1)
    (nn : ∀ j, 0 ≤ q j) (step : ∀ j, m (j+1) = m j + 1 / (q j + γ / m j))
    (k : ℕ) (small : γ / m k < 1) : γ * log γ < k := by
  have hp : 0 < γ := by linarith
  obtain ⟨hm, upper⟩ := visit_growth hp q m init nn step k
  have h : γ < m k := by simpa using (div_lt_iff₀ hm).mp small
  have ht := log_lt_log hp (h.trans_le upper)
  rw [log_pow] at ht
  have bound := log_le_sub_one_of_pos (show 0 < 1 + 1 / γ by positivity)
  have hl : log γ < (k : ℝ) * (1 / γ) := ht.trans_le
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [mul_one_div, lt_div_iff₀ hp, mul_comm] at hl
  exact hl

def root (h : ℕ) := √(h : ℝ)

def volume (h : ℕ) := (h : ℝ) * root h

lemma interval (h : ℕ) :
    3 * root h ≤ 2 * (volume (h+1) - volume h) ∧
    2 * (volume (h+1) - volume h) ≤ 3 * root (h+1) := by
  let a := root h
  let b := root (h+1)
  have ha : 0 ≤ a := sqrt_nonneg _
  have hb : 0 ≤ b := sqrt_nonneg _
  have sa : a^2 = h := sq_sqrt (by positivity)
  have sb : b^2 = ((h+1 : ℕ) : ℝ) := sq_sqrt (by positivity)
  have diff : b^2 - a^2 = 1 := by rw [sa, sb]; push_cast; ring
  have eq : 2 * (volume (h+1) - volume h) = 2 * (b^3 - a^3) := by
    unfold volume
    rw [pow_succ b 2, pow_succ a 2, sa, sb]
  rw [eq]
  constructor
  · calc
      3 * a = 3 * a * (b^2 - a^2) := by rw [diff, mul_one]
      _ ≤ 2 * (b^3 - a^3) := by
        linarith only [show 0 ≤ (b-a)^2 * (2*b+a) by positivity]
  · calc
      2 * (b^3 - a^3) ≤ 3 * b * (b^2 - a^2) := by
        linarith only [show 0 ≤ (b-a)^2 * (b+2*a) by positivity]
      _ = 3 * b := by rw [diff, mul_one]

def combRoots (H : ℕ) := ∑ h ∈ range H, root (h+2)

lemma root_step (H : ℕ) : root (H+1) ≤ root H + 1 := by
  unfold root
  push_cast
  apply sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [sq_sqrt (Nat.cast_nonneg H), sqrt_nonneg (H : ℝ)]⟩

lemma roots_bound (H : ℕ) :
    2 / 3 * volume H ≤ combRoots H ∧ combRoots H ≤ 2 / 3 * volume H + 2 * root H := by
  have h₀ : root 0 = 0 := by simp [root]
  have h₁ : root 1 = 1 := by simp [root]
  have v₀ : volume 0 = 0 := by simp [volume]
  have h₁₂ := sum_range_sub (fun h ↦ root (h+1)) H
  have h₀₁ := sum_range_sub root H
  rw [sum_sub_distrib, h₁] at h₁₂
  rw [sum_sub_distrib, h₀] at h₀₁
  have lo := sum_le_sum (s := range H) (fun h _ ↦ (interval h).2)
  have hi := sum_le_sum (s := range H) (fun h _ ↦ (interval h).1)
  rw [← mul_sum, ← mul_sum, sum_range_sub, v₀] at lo hi
  unfold combRoots
  have h : 1 ≤ root (H+1) := by
    rw [← h₁]
    exact sqrt_le_sqrt (by exact_mod_cast Nat.le_add_left 1 H)
  constructor
  · linarith only [lo, h₁₂, h]
  · linarith only [hi, h₁₂, h₀₁, root_step H]

open scoped Topology

theorem comb_leading_term :
    Tendsto (fun H : ℕ ↦ combRoots H ^ 2 / (H : ℝ)^3) atTop (𝓝 (4/9)) := by
  have ratio : Tendsto (fun H : ℕ ↦ combRoots H / volume H) atTop (𝓝 (2/3)) := by
    have upper : Tendsto (fun H : ℕ ↦ 2/3 + 2 / (H : ℝ)) atTop (𝓝 (2/3 : ℝ)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (2/3 : ℝ))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · filter_upwards [eventually_gt_atTop 0] with H h
      exact (le_div_iff₀ (show 0 < volume H by unfold volume root; positivity)).mpr
        (roots_bound H).1
    · filter_upwards [eventually_gt_atTop 0] with H h
      rw [div_le_iff₀ (show 0 < volume H by unfold volume root; positivity), add_mul]
      refine (roots_bound H).2.trans_eq ?_
      unfold volume
      field_simp
  have eq : (fun H : ℕ ↦ (combRoots H / volume H)^2) =
      fun H : ℕ ↦ combRoots H^2 / (H : ℝ)^3 := by
    funext H
    rw [div_pow, volume, mul_pow, root, sq_sqrt (Nat.cast_nonneg _), pow_succ _ 2]
  have h := ratio.pow 2
  rw [eq] at h
  norm_num at h
  exact h

end Comparisons
end
end AdaptiveFTRL
