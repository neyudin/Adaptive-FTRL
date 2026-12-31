import Mathlib

namespace AdaptiveFTRL.Foundations.Budget
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Finset Real

/- Theorems 3 and 15. An explicit witness for the upper bound up to
logarithms. This removes T from the right side when choosing the budget.
Take B = Φ/ε² in the stated nontrivial range (and replace by max 1 B
outside it). A single active depth, used for a terminal payoff, gives the
same implication with H = 1. This is a sufficient budget only. -/
theorem result (H : ℕ) (B δ : ℝ) (hH : 1 ≤ H) (hB : 1 ≤ B)
    (hd : 0 < δ) (hd1 : δ ≤ 1) :
    let L := 1 + log (16 * H * B / δ)
    let T := ⌈2^32 * B * L^4⌉₊
    let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
    1 ≤ T ∧ (T:ℝ) ≤ 2^33 * B * L^4 ∧
      8 * (48*I)^2 * (∑ j ∈ range H, 1 / ((j:ℝ)+1))^2 * B ≤ T := by
  intro L T I
  have one : (1:ℝ) ≤ H := by exact_mod_cast hH
  have bp : 0 < B := by linarith
  have hp : (0:ℝ) < H := by linarith
  have z : 1 ≤ 16 * (H:ℝ) / δ := (le_div_iff₀ hd).mpr (by linarith)
  have lh : log H ≤ log (16*H*B/δ) :=
    log_le_log hp ((le_div_iff₀ hd).mpr (by nlinarith [mul_le_mul_of_nonneg_left hd1 hp.le]))
  have l1 : 1 ≤ L := by
    unfold L
    linarith [log_nonneg one]
  have lp : 0 < L := by linarith
  have t1 : 1 ≤ B * L^4 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ l1)
  have lo : 2^32 * B * L^4 ≤ (T:ℝ) := Nat.le_ceil _
  have hi : (T:ℝ) < 2^32 * B * L^4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ub : (T:ℝ) + 1 ≤ 2^33 * B * L^4 := by linarith only [hi,t1]
  have tp : (1:ℝ) ≤ T := by linarith only [lo,t1]
  have lb : log B ≤ L := by
    have le : B ≤ 16 * H * B / δ := by
      rw [mul_div_right_comm]
      exact le_mul_of_one_le_left bp.le z
    unfold L
    linarith [log_le_log bp le]
  have ls : log (16 * H / δ) ≤ L := by
    have le : 16 * H / δ ≤ 16 * H * B / δ :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hB) hd.le
    unfold L
    linarith [log_le_log (by positivity) le]
  have lt : log ((T:ℝ)+1) ≤ 38*L := by
    apply (log_le_log (by positivity) ub).trans
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) bp.ne',log_pow,log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos lp,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have iz : 0 ≤ I := by
    apply log_nonneg
    rw [mul_div_right_comm]
    exact one_le_mul_of_one_le_of_one_le z (one_le_pow₀ (by linarith))
  have iu : I ≤ 153*L := by
    unfold I
    rw [mul_div_right_comm,log_mul (by positivity) (by positivity),log_pow]
    push_cast
    linarith
  have harmonic (n : ℕ) (hn : 1 ≤ n) :
      ∑ j ∈ range n, 1 / ((j:ℝ)+1) ≤ 1 + log n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have np : (0:ℝ) < n := by exact_mod_cast hn
      have low := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/(n+1))
      rw [log_div np.ne' (by positivity)] at low
      have eq : (n:ℝ)/(n+1)+1/(n+1)=1 := by field_simp
      rw [sum_range_succ,Nat.cast_succ]
      linarith only [low,ih,eq]
  have hu : ∑ j ∈ range H, 1 / ((j:ℝ)+1) ≤ L := (harmonic H hH).trans (add_le_add_right lh _)
  refine ⟨by exact_mod_cast tp, by linarith only [ub], ?_⟩
  apply le_trans _ lo
  calc
    _ ≤ 8*(48*(153*L))^2*L^2*B := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ B * L^4 by positivity]

end AdaptiveFTRL.Foundations.Budget
