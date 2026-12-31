import AdaptiveFTRL.Comparator
import AdaptiveFTRL.Schedule

/-!
# Reach probabilities and the parameters in the experiments

The arithmetic here uses the game rules, horizons and budgets in the paper.
It does not use the outcomes of individual runs.
-/

namespace AdaptiveFTRL.Examples

open Real Finset
noncomputable section
set_option autoImplicit false

/-- In Figure 1 the left action leads to two forced moves, each with half
the reach. Their events are disjoint, so their probabilities can be added. -/
theorem forced_moves (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let q : Fin 3 → ℝ := ![x, x, 1-x]
    let p : Fin 3 → ℝ := ![1/2, 1/2, 1]
    let w := fun i ↦ q i * p i
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ w 0 + w 1 = x ∧
    (∑ i, q i) = 1+x ∧
    (x = 0.6 → w 0 = 0.3 ∧ w 1 = 0.3 ∧ w 2 = 0.4 ∧ (∑ i, q i) = 1.6) := by
  intro q p w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [w, q, p] <;> linarith [hx.1, hx.2]
  · norm_num [w, q, p, Fin.sum_univ_succ]
    ring
  · norm_num [w, q, p]
    ring
  · norm_num [q, Fin.sum_univ_succ]
    ring
  · intro h
    norm_num [w, q, p, h, Fin.sum_univ_succ]
    change ((2/5:ℝ) * 1) = 2/5
    ring

open Chain

/-- The same lower bound on the logarithmic factor applies to both synthetic
families at the prescribed confidence level. -/
lemma epoch_factor {A T : ℕ} (ha : 1 ≤ A) (ht : 1 ≤ T) :
    log 2 * Chain.epochs T ≤ iota A T 0.05 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have a : 1 ≤ (A : ℝ) := by exact_mod_cast ha
  have t : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have e : log 2 * Chain.epochs T = log (2 * (1 + (T : ℝ))) := by
    rw [Chain.epochs, log_mul (by norm_num) (by positivity), mul_add, mul_one,
      mul_div_cancel₀ _ hl.ne']
  rw [e]
  apply log_le_log (by positivity)
  rw [le_div_iff₀ (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) T)]

/-- Even the smallest search budget in Table 6 is outside the second
small-rate condition of Theorem 20. The loss at exit is one half. -/
theorem chain_grid {H T : ℕ} (hh : 4 ≤ H) (hu : H ≤ 64) (ht : 250 ≤ T) :
    (H : ℝ) / 2048 < eta (actions H) T 0.05 * (1/2) := by
  have hb : 1 ≤ actions H ∧ actions H ≤ 2144 := by
    unfold actions
    have l := Nat.mul_le_mul hh (Nat.add_le_add_right hh 3)
    have u := Nat.mul_le_mul hu (Nat.add_le_add_right hu 3)
    omega
  have a : 0 < (actions H : ℝ) := by exact_mod_cast hb.1
  have b : (actions H : ℝ) ≤ 2144 := by exact_mod_cast hb.2
  have h : (H : ℝ) ≤ 64 := by exact_mod_cast hu
  have t : (250 : ℝ) ≤ T := by exact_mod_cast ht
  have ep := epochs_pos T
  have loglow : 0.5 * Chain.epochs T < iota (actions H) T 0.05 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith [log_two_gt_d9] : 0.5 < log 2) ep)
      (epoch_factor hb.1 (by omega))
  have low : (1/32 : ℝ)^2 < iota (actions H) T 0.05 * T / (Chain.epochs T * actions H) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right loglow (by positivity : 0 < (T : ℝ)),
      mul_le_mul_of_nonneg_left b ep.le, mul_le_mul_of_nonneg_left t ep.le, ep]
  have hp := Real.lt_sqrt_of_sq_lt low
  rw [eta]
  linarith

/-- For the single-decision games A = 2H. Throughout Table 7 the
exploration parameter lies between constant multiples of the square
root of the budget. The estimate holds for all positive budgets. -/
theorem single_choice {H T : ℕ} (hh : 1 ≤ H) (hu : H ≤ 32) (ht : 1 ≤ T) :
    let γ := exploration H (2*H) T 0.05
    √(log 2 * T) ≤ γ ∧ γ ≤ √(12 * log 2 * T) := by
  have h : (H : ℝ) ≤ 32 := by exact_mod_cast hu
  have hp : 0 < (H : ℝ) := by exact_mod_cast hh
  have t : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have ep := epochs_pos T
  have hl : 0 < log 2 := log_pos (by norm_num)
  have loghigh : iota (2*H) T 0.05 ≤ 12 * log 2 * Chain.epochs T := by
    have e : log 2 * Chain.epochs T = log 2 + log (1 + (T : ℝ)) := by
      rw [Chain.epochs, mul_add, mul_one, mul_div_cancel₀ _ hl.ne']
    rw [mul_assoc, e]
    calc
      _ ≤ log (2^12 * (1+(T:ℝ))) := by
        apply log_le_log (by positivity)
        rw [div_le_iff₀ (by norm_num)]
        push_cast
        linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) T),t]
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity), log_pow]
        push_cast
        linarith [log_nonneg (show 1 ≤ 1+(T:ℝ) by linarith)]
  have eq : exploration H (2*H) T 0.05 = √(iota (2*H) T 0.05 / Chain.epochs T * T) := by
    unfold exploration
    congr 1
    push_cast
    field_simp
  intro γ
  unfold γ
  rw [eq]
  exact ⟨sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ ep).mpr (epoch_factor (by omega) ht)) (by positivity)),
    sqrt_le_sqrt (mul_le_mul_of_nonneg_right ((div_le_iff₀ ep).mpr loghigh) (by positivity))⟩

/-- Bound a confidence factor by bracketing each logarithm with powers of two. -/
private lemma confidence_band {H T a b c d : ℕ}
    (h₁ : 2^a ≤ 8+28*T) (h₂ : 8+28*T ≤ 2^b)
    (h₃ : 2^c ≤ 80*H*T*a) (h₄ : 80*H*T*b ≤ 2^d) :
    c * log 2 ≤ confidence H T 0.05 ∧ confidence H T 0.05 ≤ d * log 2 := by
  have g₁ := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < 2^a by positivity)
    (show (2:ℝ)^a ≤ 8+28*T by exact_mod_cast h₁)
  have g₂ := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < 8+28*T by positivity)
    (show 8+28*(T:ℝ) ≤ (2:ℝ)^b by exact_mod_cast h₂)
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one] at g₁ g₂
  have hlow : (2:ℝ)^c ≤ 80*H*T*a := by exact_mod_cast h₃
  have hhigh : 80*(H:ℝ)*T*b ≤ 2^d := by exact_mod_cast h₄
  have k : (0:ℝ) ≤ 80*H*T := by positivity
  have l := hlow.trans (mul_le_mul_of_nonneg_left g₁ k)
  have u := (mul_le_mul_of_nonneg_left g₂ k).trans hhigh
  have cl := log_le_log (by positivity) l
  have cu := log_le_log (lt_of_lt_of_le (by positivity) l) u
  rw [log_pow] at cl cu
  have eq : confidence H T 0.05 = log (80 * H * T * logb 2 (8+28*T)) := by
    unfold confidence
    congr 1
    norm_num
    ring
  rw [eq]
  exact ⟨cl,cu⟩

/-- The terminal experiments use H = 1. This covers the full range between
the two budgets of the ablation in Table 8. -/
theorem ablation {T : ℕ} (hl : 100000 ≤ T) (hu : T ≤ 1000000) :
    4.3 < √(confidence 1 T 0.05) ∧ √(confidence 1 T 0.05) < 4.7 := by
  have h := confidence_band (H := 1) (T := T) (a := 21) (b := 25) (c := 27) (d := 31)
    (by norm_num; omega) (by norm_num; omega) (by norm_num; omega) (by norm_num; omega)
  push_cast at h
  exact ⟨lt_sqrt_of_sq_lt (by linarith [log_two_gt_d9]),
    (sqrt_lt' (by norm_num)).mpr (by linarith [log_two_lt_d9])⟩

/-- The confidence factor squared roughly doubles between the first
and last DA-FTRL budgets of the late-choice game in Table 7. -/
theorem late_factor :
    let start := confidence 2 2000 0.05
    let finish := confidence 32 128000 0.05
    1.9 * start^2 < finish^2 ∧ finish^2 < 2.3 * start^2 := by
  have l := confidence_band (H := 2) (T := 2000) (a := 15) (b := 16) (c := 22) (d := 23)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u := confidence_band (H := 32) (T := 128000) (a := 21) (b := 22) (c := 32) (d := 33)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  push_cast at l u
  have ll := pow_le_pow_left₀ (by positivity) l.1 2
  have lu := pow_le_pow_left₀ (by linarith [l.1]) l.2 2
  have ul := pow_le_pow_left₀ (by positivity) u.1 2
  have uu := pow_le_pow_left₀ (by linarith [u.1]) u.2 2
  dsimp
  constructor <;> linarith [sq_pos_of_pos hl]

end
end AdaptiveFTRL.Examples
