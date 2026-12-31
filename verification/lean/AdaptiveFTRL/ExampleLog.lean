import AdaptiveFTRL.Schedule

/-!
# Constants in the first two updates (Appendix A.3)

All decimals in the proofs are rationals. We reduce the arguments of log to a
neighborhood of one before using a finite series with a remainder bound.
-/

namespace AdaptiveFTRL.Examples

open Finset Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

private lemma grid : 18.09510 ≤ logb 2 280008 ∧ logb 2 280008 ≤ 18.09512 := by
  have s := abs_le.mp (abs_log_sub_add_sum_range_le
    (x := 1 - 280008 / 2 ^ 18) (by norm_num) 5)
  rw [sub_sub_cancel, log_div (by norm_num) (by norm_num), log_pow] at s
  norm_num [sum_range_succ] at s
  have pos : 0 < log 2 := log_pos (by norm_num)
  rw [logb, le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]
/-- The two confidence parameters, with guard digits for the later updates. -/
lemma confidence_two :
    17.18115 ≤ confidence 2 10000 0.05 ∧ confidence 2 10000 0.05 ≤ 17.18116 := by
  have lower := abs_le.mp (abs_log_sub_add_sum_range_le
    (x := 1 - 0.862841) (by norm_num) 7)
  have upper := abs_le.mp (abs_log_sub_add_sum_range_le
    (x := 1 - 0.862843) (by norm_num) 7)
  rw [sub_sub_cancel] at lower upper
  norm_num [sum_range_succ] at lower upper
  have z := grid
  have h₁ := log_le_log (show 0 < (0.862841 : ℝ) * 2 ^ 25 by norm_num)
    (show 0.862841 * 2 ^ 25 ≤ 1600000 * logb 2 280008 by linarith)
  have h₂ := log_le_log (show 0 < 1600000 * logb 2 280008 by linarith)
    (show 1600000 * logb 2 280008 ≤ 0.862843 * 2 ^ 25 by linarith)
  rw [log_mul (by norm_num : (0.862841 : ℝ) ≠ 0) (by norm_num), log_pow] at h₁
  rw [log_mul (by norm_num : (0.862843 : ℝ) ≠ 0) (by norm_num), log_pow] at h₂
  norm_num at h₁ h₂
  have eq : confidence 2 10000 0.05 = log (1600000 * logb 2 280008) := by
    unfold confidence
    congr 1
    norm_num
    ring
  rw [eq]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

lemma confidence_three :
    17.58661 ≤ confidence 3 10000 0.05 ∧ confidence 3 10000 0.05 ≤ 17.58664 := by
  have s := abs_le.mp (abs_log_sub_add_sum_range_le (x := 1 - 0.75) (by norm_num) 9)
  rw [sub_sub_cancel] at s
  norm_num [sum_range_succ] at s
  have eq : confidence 3 10000 0.05 = log 0.75 + log 2 + confidence 2 10000 0.05 := by
    unfold confidence
    rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num)
      (by norm_num)]
    congr 1
    norm_num
    ring
  rw [eq]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, confidence_two]

end
end AdaptiveFTRL.Examples
