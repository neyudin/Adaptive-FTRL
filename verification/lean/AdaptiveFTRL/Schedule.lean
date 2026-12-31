import AdaptiveFTRL.Foundations.Stability

/-!
# The reach-balanced update

The budget is positive. Episode indices in the code start at zero. State `t` contains exactly
the observations in `range t`, so state `T` is the state after the last episode.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

def confidence (H T : ℕ) (δ : ℝ) := log (4 * H * T * logb 2 (8 + 28 * T) / δ)

def shift (T : ℕ) (I : ℝ) := 4 * I / (9 * T)

/-- Number of levels for each estimator at each potential first observation. -/
def levels (T : ℕ) := ⌈logb 2 (1 + 7 / 2 * T)⌉₊ + 1

def failure (H T : ℕ) (I : ℝ) := (2 * (H : ℝ) * T * levels T + 1) * exp (-I)

def scale (T k : ℕ) : ℝ := √((1 + (k : ℝ)) / T)

def rate (r n : ℝ) := r / (1 + r ^ 2 * n)

def inverseRate (r n : ℝ) := 1 / r + r * n

def offset (I κ r n : ℝ) := (κ + 2 * I * r) / inverseRate r n

def weight (r n : ℝ) := if 0 < n then inverseRate r n else 0

def divergence (c u v : ℝ) := (u + c) * (log (u + c) - log (v + c)) - u + v

def logCount (v : ℕ) := log (9 / 2 + 7 / 2 * (v : ℝ))

def logShift (c : ℝ) := log (1 + 1 / c)

/-- The coefficients of Proposition 12. -/
def coeff₁ (I κ c : ℝ) (v : ℕ) :=
  (2 * (1 + c) + 2 * √2) * logShift c + (1 + 3 * √2 * κ) * logCount v +
    √(3 * √2 * I * logCount v) + (2 + (2 + 2 * √2) * I) / κ + √(I / 2) + 2 + 3 * √2

def coeff₂ (I κ c : ℝ) :=
  4 * √2 * (1 + I) / κ * (logShift c + 1) + 14 * √2 / 9 * I * logShift c +
    4 * √2 * I * (1 + I) / κ ^ 2

def generalBound (T : ℕ) (I κ : ℝ) (v : ℕ) :=
  coeff₁ I κ (shift T I) v * √((T : ℝ) * v) + coeff₂ I κ (shift T I) * v

def regretBound (T : ℕ) (I : ℝ) (v : ℕ) :=
  22 * I * √((T : ℝ) * v) + 25 * I ^ 2 * v

def logBudget (T : ℕ) := log (5 + 4 * (T : ℝ))

def confidenceBound (T : ℕ) (I : ℝ) (v : ℕ) :=
  15 * √I * logBudget T * √((T : ℝ) * v) + 12 * I * logBudget T * v

variable {H T : ℕ} {I κ δ : ℝ}

lemma logb_factor (ht : 0 < T) : (41 : ℝ) / 8 ≤ logb 2 (8 + 28 * T) := by
  have one : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have h := logb_le_logb_of_le (b := 2) (by norm_num) (x := 2 ^ 41)
    (y := 36 ^ 8) (by norm_num) (by norm_num)
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num)] at h
  refine le_trans ?_ (logb_le_logb_of_le (by norm_num) (x := 36) (by norm_num) (by linarith))
  norm_num at h
  linarith

lemma confidence_lower (hh : 0 < H) (ht : 0 < T) (hd : 0 < δ) (hd' : δ < 1) :
    3 < confidence H T δ ∧ log (20 * T) ≤ confidence H T δ := by
  have one : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have oh : (1 : ℝ) ≤ H := by exact_mod_cast hh
  have p : (41 : ℝ) / 2 * T ≤ 4 * H * T * logb 2 (8 + 28 * T) / δ := by
    apply (le_div_iff₀ hd).mpr
    have t := mul_le_mul_of_nonneg_right oh (Nat.cast_nonneg (α := ℝ) T)
    have b := mul_le_mul_of_nonneg_left (logb_factor ht) (show 0 ≤ (H : ℝ) * T by positivity)
    nlinarith only [t, b, mul_le_mul_of_nonneg_left hd'.le (Nat.cast_nonneg (α := ℝ) T)]
  have hl := log_le_log (by positivity) p
  refine ⟨lt_of_lt_of_le ?_ hl, (log_le_log (by positivity) (by linarith)).trans hl⟩
  rw [lt_log_iff_exp_lt (by positivity)]
  have h3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
  rw [h3]
  have ub := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 3
  linarith

lemma levels_cover (T : ℕ) : 1 + 7 / 2 * (T : ℝ) ≤ 2 ^ (levels T - 1) := by
  unfold levels
  rw [Nat.add_sub_cancel, ← rpow_natCast]
  exact (logb_le_iff_le_rpow (by norm_num) (by positivity)).mp (Nat.le_ceil _)

lemma levels_upper (T : ℕ) : (levels T : ℝ) + 1 ≤ logb 2 (8 + 28 * T) := by
  have h := Nat.ceil_lt_add_one (logb_nonneg (b := 2) (by norm_num)
    (x := 1 + 7 / 2 * T) (by linarith [Nat.cast_nonneg (α := ℝ) T]))
  have e : (8 : ℝ) + 28 * T = 2 ^ 3 * (1 + 7 / 2 * (T : ℝ)) := by ring
  rw [e, logb_mul (by norm_num) (by positivity), logb_pow, logb_self_eq_one (by norm_num)]
  unfold levels
  push_cast
  linarith

lemma failure_pair (hh : 0 < H) (ht : 0 < T) (hd : 0 < δ) :
    2 * failure H T (confidence H T δ) ≤ δ := by
  have ht' : (1 : ℝ) ≤ H * (T : ℝ) := by exact_mod_cast Nat.mul_pos hh ht
  have hp : 0 < logb 2 (8 + 28 * T) := by linarith [logb_factor ht]
  unfold failure confidence
  rw [exp_neg, exp_log (by positivity), inv_div, ← mul_assoc, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left (levels_upper T) (show 0 ≤ (H : ℝ) * T by positivity)
  rw [mul_comm δ]
  exact mul_le_mul_of_nonneg_right (by linarith) hd.le

lemma shift_pos (ht : 0 < T) (hi : 0 < I) : 0 < shift T I := by
  unfold shift
  positivity

lemma inverseRate_pos {r n : ℝ} (hr : 0 < r) (hn : 0 ≤ n) : 0 < inverseRate r n := by
  unfold inverseRate
  positivity

lemma inverseRate_eq {r n : ℝ} (hr : 0 < r) (hn : 0 ≤ n) :
    inverseRate r n = 1 / rate r n := by
  unfold inverseRate rate
  field_simp

lemma offset_eq {r n : ℝ} (hr : 0 < r) (hn : 0 ≤ n) :
    offset I κ r n = (κ + 2 * I * r) * rate r n := by
  rw [offset, inverseRate_eq hr hn, div_eq_mul_inv, one_div, inv_inv]

lemma offset_pos {r n : ℝ} (hi : 0 < I) (hk : 0 < κ) (hr : 0 < r) (hn : 0 ≤ n) :
    0 < offset I κ r n := div_pos (by positivity) (inverseRate_pos hr hn)

lemma divergence_props {c u v : ℝ} (hc : 0 < c) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : 0 ≤ v) : 0 ≤ divergence c u v ∧ divergence c u v ≤ (u + c) * logShift c + v := by
  obtain ⟨_, _, nn, ub⟩ := Foundations.Stability.part1 u v c hu.1 hv hc
  have u0 : 0 < u + c := by linarith [hu.1]
  have v0 : 0 < v + c := by positivity
  rw [log_div u0.ne' v0.ne'] at nn ub
  rw [logShift, show 1 + 1 / c = (1 + c) / c by field_simp; ring]
  exact ⟨nn, ub hu.2⟩

end
end AdaptiveFTRL
