import Mathlib

/-!
# Elementary inequalities stated in the proofs

The text of the proofs writes its numerical steps with exact fractions. Each lemma below checks
one such step; the theorems that use them are proved elsewhere in the library.
-/

namespace AdaptiveFTRL.Text

open Real

/-- Corollary 2: the first part of the gap is at most `22√2 ε/√4000 = 22 ε/√2000 < ε/2`,
because `44² = 1936 < 2000`. -/
theorem cor2_first : 22 * √2 / √4000 = 22 / √2000 ∧ 22 / √2000 < (1 : ℝ) / 2 := by
  have h44 : (44 : ℝ) < √2000 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · have h2 : 0 < √2 := by positivity
    have h3 : 0 < √2000 := by positivity
    rw [show (4000 : ℝ) = 2 * 2000 by norm_num, sqrt_mul (by norm_num)]
    field_simp
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- Corollary 2: the second part of the gap is at most `25 ε²/(4000 H) ≤ ε/160` when `ε ≤ H`. -/
theorem cor2_second {ε H : ℝ} (he : 0 < ε) (hH : ε ≤ H) :
    25 * ε ^ 2 / (4000 * H) ≤ ε / 160 := by
  have hp : 0 < H := he.trans_le hH
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- `I > 3`: `2⁴¹ ≤ 36⁸` gives `log₂ 36 ≥ 41/8`, and `exp 3 < (68/25)³ < 41/2`. -/
theorem confidence_three :
    (41 : ℝ) / 8 ≤ logb 2 36 ∧ exp 3 < ((68 : ℝ) / 25) ^ 3 ∧ ((68 : ℝ) / 25) ^ 3 < 41 / 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · have h := logb_le_logb_of_le (b := 2) (by norm_num) (x := 2 ^ 41) (y := 36 ^ 8)
      (by norm_num) (by norm_num)
    rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num)] at h
    push_cast at h
    linarith
  · have e3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [e3]
    have h1 : exp 1 < (68 : ℝ) / 25 := lt_trans exp_one_lt_d9 (by norm_num)
    exact pow_lt_pow_left₀ h1 (exp_pos 1).le (by norm_num)

/-- Theorem 1: `8 (1 + I)(1 + 2I) ≤ 25 I²` because `9 I² - 24 I - 8 = 3 I (3 I - 8) - 8 ≥ 1`
for `I ≥ 3`. -/
theorem quadratic_step {I : ℝ} (hi : 3 ≤ I) :
    9 * I ^ 2 - 24 * I - 8 = 3 * I * (3 * I - 8) - 8 ∧ 1 ≤ 3 * I * (3 * I - 8) - 8 ∧
      8 * (1 + I) * (1 + 2 * I) ≤ 25 * I ^ 2 := by
  refine ⟨by ring, by nlinarith, by nlinarith⟩

/-- Small target gaps: `I Σ/√T ≤ ε/√2000 < ε/44`, and then
`(22/44) ε + (25/1936) ε² ≤ ε` because `25 ε ≤ 750 < 1936/2` for `ε ≤ 30`. -/
theorem small_target {ε : ℝ} (he : 0 < ε) (h30 : ε ≤ 30) :
    1 / √2000 < (1 : ℝ) / 44 ∧ 22 / 44 * ε + 25 / 1936 * ε ^ 2 ≤ ε := by
  have h44 : (44 : ℝ) < √2000 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨one_div_lt_one_div_of_lt (by norm_num) h44, by nlinarith⟩

/-- Corollary 14: `ln 53 > 3`, `√1800 = 30 √2`, hence `15 √2/√1800 = 1/2`, and the second part
of the gap is `12 ε²/(1800 L H) = ε²/(150 L H) ≤ ε/2` for `ε ≤ H` and `L ≥ 1`. -/
theorem cor14_final :
    3 < log 53 ∧ √1800 = 30 * √2 ∧ 15 * √2 / √1800 = (1 : ℝ) / 2 ∧
      ∀ ε H L : ℝ, 0 < ε → ε ≤ H → 1 ≤ L → 12 * ε ^ 2 / (1800 * L * H) ≤ ε / 2 := by
  have hs : √1800 = 30 * √2 := by
    rw [show (1800 : ℝ) = 30 ^ 2 * 2 by norm_num, sqrt_mul (by positivity),
      sqrt_sq (by norm_num)]
  refine ⟨?_, hs, ?_, ?_⟩
  · rw [lt_log_iff_exp_lt (by norm_num)]
    have e3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [e3]
    have := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 3
    linarith
  · rw [hs]
    have : (0 : ℝ) < √2 := by positivity
    field_simp
    ring
  · intro ε H L he hH hL
    have hp : 0 < H := he.trans_le hH
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hH (show 0 ≤ ε * L by positivity)]

/-- Lower bounds: `-ln(1 - z) ≤ z/(1 - z) ≤ (4/3) z` for `0 ≤ z ≤ 1/4`. -/
theorem neg_log_le {z : ℝ} (h0 : 0 ≤ z) (h : z ≤ 1 / 4) :
    -log (1 - z) ≤ z / (1 - z) ∧ z / (1 - z) ≤ 4 / 3 * z := by
  have hp : 0 < 1 - z := by linarith
  refine ⟨?_, ?_⟩
  · have := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at this
    have e : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp; ring
    linarith
  · rw [div_le_iff₀ hp]
    nlinarith

/-- Lower bounds: `ln 2 ≤ (1/3) ln(1/δ)` for `δ ≤ 1/8`, and then
`(k - 1) ln(1/δ) - k ln 2 ≥ (k - 1)/3 · ln(1/δ)` for `k ≥ 2` because `k ≤ 2 (k - 1)`. -/
theorem entropy_steps {δ k : ℝ} (hd : 0 < δ) (h8 : δ ≤ 1 / 8) (hk : 2 ≤ k) :
    log 2 ≤ 1 / 3 * log (1 / δ) ∧
      (k - 1) / 3 * log (1 / δ) ≤ (k - 1) * log (1 / δ) - k * log 2 := by
  have h1 : log 8 ≤ log (1 / δ) := log_le_log (by norm_num) (by
    rw [le_div_iff₀ hd]; linarith)
  have h8' : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_cast
  have hl2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- Theorem 18: `(k - 1) d² ≥ E d/2 ≥ D/4` from `k - 1 ≥ E/(2d)` and `D ≤ 2 E d`; and the
binary relative entropy `-ln(1 - 4α²)/2 ≤ (2/3) · 4α²` for `4α² ≤ 1/4`. -/
theorem cap_steps {k d E D α : ℝ} (hd : 0 < d) (hk : E / (2 * d) ≤ k - 1) (hD : D ≤ 2 * E * d)
    (ha : 4 * α ^ 2 ≤ 1 / 4) :
    D / 4 ≤ (k - 1) * d ^ 2 ∧ -(1 / 2) * log (1 - 4 * α ^ 2) ≤ 2 / 3 * (4 * α ^ 2) := by
  refine ⟨?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hk (show 0 ≤ d ^ 2 by positivity)
    have e : E / (2 * d) * d ^ 2 = E * d / 2 := by field_simp
    rw [e] at h
    linarith
  · obtain ⟨h1, h2⟩ := neg_log_le (by positivity) ha
    linarith

/-- Theorem 20: `ln 2 > 2/3`, and `(2/3)(H/2 - 1) ≥ H/8` for `H ≥ 16/5`. -/
theorem comb_steps : (2 : ℝ) / 3 < log 2 ∧ ∀ H : ℝ, 16 / 5 ≤ H → H / 8 ≤ 2 / 3 * (H / 2 - 1) := by
  refine ⟨?_, fun H hH ↦ by linarith⟩
  rw [lt_log_iff_exp_lt (by norm_num)]
  have e : exp ((2 : ℝ) / 3) ^ 3 = exp 2 := by rw [← exp_nat_mul]; norm_num
  have h2 : exp 2 < 8 := by
    have e2 : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
    rw [e2]
    have := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2
    linarith
  refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
  rw [e]
  linarith

/-- Stopping rule: `22/√8000 < 1/4` because `88² = 7744 < 8000`, and
`25 ε²/(8000 H) ≤ ε/320` for `ε ≤ H`. -/
theorem stop_steps :
    22 / √8000 < (1 : ℝ) / 4 ∧
      ∀ ε H : ℝ, 0 < ε → ε ≤ H → 25 * ε ^ 2 / (8000 * H) ≤ ε / 320 := by
  have h88 : (88 : ℝ) < √8000 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨?_, fun ε H he hH ↦ ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · have hp : 0 < H := he.trans_le hH
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- Proposition 23: `(M - 1) - M/3 ≥ 5M/12` for `M ≥ 4`, and `D₀ ≤ (2/3) · 64 ε² = 128 ε²/3`
when `64 ε² ≤ 1/4`. -/
theorem clock_steps {M ε : ℝ} (hM : 4 ≤ M) (he : 64 * ε ^ 2 ≤ 1 / 4) :
    5 * M / 12 ≤ (M - 1) - M / 3 ∧ -(1 / 2) * log (1 - 64 * ε ^ 2) ≤ 128 * ε ^ 2 / 3 := by
  refine ⟨by linarith, ?_⟩
  obtain ⟨h1, h2⟩ := neg_log_le (by positivity) he
  linarith

end AdaptiveFTRL.Text
