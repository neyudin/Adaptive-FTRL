import AdaptiveFTRL.Player

/-!
# Constants in the two regret guarantees

All numerical comparisons below use rational arithmetic. The case of a small episode budget
is treated separately, without an upper bound on the shift.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {T v : ℕ} {I c L : ℝ}

lemma sqrt_two_upper : √2 ≤ (99 : ℝ) / 70 :=
  sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

lemma shift_small (ht : 0 < T) (h : 4 * I ≤ T) : shift T I ≤ 1 / 9 := by
  rw [shift, div_le_iff₀ (by positivity)]
  linarith

lemma shift_log (hi : 3 ≤ I) (T : ℕ) :
    logShift (shift T I) ≤ log (1 + 3 / 4 * T) := by
  have hp : 0 < I := by linarith
  unfold logShift shift
  apply log_le_log (by positivity)
  rw [one_div, inv_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) T)]

lemma logs_confidence (ht : 0 < T) (hi : 3 ≤ I) (hl : log (20 * T) ≤ I) (hv : v ≤ T) :
    logShift (shift T I) ≤ I ∧ logCount v ≤ I := by
  have ho : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have hh : (v : ℝ) ≤ T := by exact_mod_cast hv
  exact ⟨(shift_log hi T).trans ((log_le_log (by positivity) (by linarith)).trans hl),
    (log_le_log (by positivity) (by linarith)).trans hl⟩

lemma logs_budget (hi : 3 ≤ I) (hv : v ≤ T) :
    logShift (shift T I) ≤ logBudget T ∧ logCount v ≤ logBudget T := by
  have hh : (v : ℝ) ≤ T := by exact_mod_cast hv
  have hn := Nat.cast_nonneg (α := ℝ) T
  unfold logBudget logCount
  exact ⟨(shift_log hi T).trans (log_le_log (by positivity) (by linarith)),
    log_le_log (by positivity) (by linarith)⟩

lemma logBudget_one (T : ℕ) : 1 ≤ logBudget T := by
  unfold logBudget
  rw [le_log_iff_exp_le (by positivity)]
  linarith [exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) T]

lemma logBudget_three (hi : 3 ≤ I) (h : 4 * I ≤ T) : 3 ≤ logBudget T := by
  have h3 : exp 3 < 53 := by
    have e3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [e3]
    have := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 3
    linarith
  unfold logBudget
  rw [le_log_iff_exp_le (by positivity)]
  linarith

/-- `√2 < 3/2`, used for every crude bound in the text. -/
lemma sqrt_two_lt : √2 < (3 : ℝ) / 2 :=
  (sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- `50 √2 < 72`, that is `5000 < 72²`. -/
lemma fifty_sqrt_two : 50 * √2 < (72 : ℝ) := by
  have h : √2 < (36 : ℝ) / 25 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- `√(3√2) ≤ 103/50`, from `√2 ≤ 99/70`. -/
lemma root_three_sqrt_two : √(3 * √2) ≤ (103 : ℝ) / 50 :=
  sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sqrt_two_upper]⟩

/-- The arithmetic–geometric mean step `√(3√2 a b) ≤ √(3√2) (a + b)/2`. -/
lemma root_cross {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(3 * √2 * a * b) ≤ √(3 * √2) * ((a + b) / 2) := by
  rw [show 3 * √2 * a * b = (3 * √2) * (a * b) by ring, sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (a - b)]⟩

/-- `√(I/2) ≤ (1 + I)/(2√2) = (1 + I) √2/4`, from `√I ≤ (1 + I)/2`. -/
lemma root_half (hi : 0 ≤ I) : √(I / 2) ≤ (1 + I) * √2 / 4 := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_nonneg (1 - I)]

/-- Theorem 1: with `κ = 1` the coefficients of `L_c`, `L_V` and `I` are below `19/3`, and the
constant term is below `9`. -/
lemma coeff_one (hi : 3 ≤ I) (hc : 0 < c) (hc' : c ≤ 1 / 9) (v : ℕ) :
    coeff₁ I 1 c v ≤ 19 / 3 * (I + logShift c + logCount v) + 9 := by
  have hp : 0 ≤ I := by linarith
  have hl := logShift_nn hc
  have hv := logCount_nn v
  have s := sqrt_two_upper
  have s0 : 0 ≤ √2 := sqrt_nonneg 2
  have r := root_three_sqrt_two
  have r0 : 0 ≤ √(3 * √2) := sqrt_nonneg _
  have hcross := root_cross hp hv
  have hhalf := root_half hp
  -- the coefficient of `L_c`
  have h1 : (2 * (1 + c) + 2 * √2) * logShift c ≤ 19 / 3 * logShift c :=
    mul_le_mul_of_nonneg_right (by linarith) hl
  -- the coefficient of `L_V`: `1 + 3√2 + √(3√2)/2 < 19/3`
  have h2 : (1 + 3 * √2) * logCount v + √(3 * √2) * (logCount v / 2) ≤
      19 / 3 * logCount v := by
    have : 1 + 3 * √2 + √(3 * √2) / 2 ≤ 19 / 3 := by linarith
    nlinarith
  -- the coefficient of `I`: `2 + 2√2 + √(3√2)/2 + √2/4 < 19/3`
  have h3 : (2 + 2 * √2) * I + √(3 * √2) * (I / 2) + I * √2 / 4 ≤ 19 / 3 * I := by
    have : 2 + 2 * √2 + √(3 * √2) / 2 + √2 / 4 ≤ 19 / 3 := by linarith
    nlinarith
  -- the constant term: `4 + 3√2 + √2/4 < 9`
  have h4 : 2 + √2 / 4 + 2 + 3 * √2 ≤ 9 := by linarith
  unfold coeff₁
  rw [div_one]
  nlinarith [h1, h2, h3, h4, hcross, hhalf]

/-- Theorem 1: `C₂ ≤ (4√2 + 14√2/9)(1 + I)(1 + I + L_c) ≤ 8 (1 + I)(1 + I + L_c)`,
because `50√2/9 < 8`. -/
lemma coeff_two (hi : 3 ≤ I) (hc : 0 < c) :
    coeff₂ I 1 c ≤ 8 * (1 + I) * (1 + I + logShift c) := by
  have hp : 0 ≤ I := by linarith
  have hl := logShift_nn hc
  have hk : 4 * √2 + 14 * √2 / 9 ≤ 8 := by linarith [fifty_sqrt_two]
  have hm : 0 ≤ (1 + I) * (1 + I + logShift c) := by positivity
  have h1 : coeff₂ I 1 c ≤ (4 * √2 + 14 * √2 / 9) * ((1 + I) * (1 + I + logShift c)) := by
    simp only [coeff₂, one_pow, div_one]
    have s0 : 0 ≤ √2 := sqrt_nonneg 2
    nlinarith [mul_nonneg s0 hl, mul_nonneg s0 hp, mul_nonneg (mul_nonneg s0 hp) hl,
      mul_nonneg (mul_nonneg s0 hp) hp]
  calc coeff₂ I 1 c ≤ (4 * √2 + 14 * √2 / 9) * ((1 + I) * (1 + I + logShift c)) := h1
    _ ≤ 8 * ((1 + I) * (1 + I + logShift c)) := mul_le_mul_of_nonneg_right hk hm
    _ = 8 * (1 + I) * (1 + I + logShift c) := by ring

theorem unit_constants (ht : 0 < T) (hi : 3 ≤ I) (hl : log (20 * T) ≤ I) (h : 4 * I ≤ T)
    (hv : v ≤ T) : generalBound T I 1 v ≤ regretBound T I v := by
  have hp : 0 < I := by linarith
  have hc := shift_pos ht hp
  obtain ⟨h1,h2⟩ := logs_confidence ht hi hl hv
  have h3 := coeff_one hi hc (shift_small ht h) v
  have h4 := coeff_two hi hc
  have h5 := mul_le_mul_of_nonneg_left h1 hp.le
  -- `9 I² - 24 I - 8 = 3 I (3 I - 8) - 8 ≥ 9 - 8` for `I ≥ 3`
  have h6 : 9 * I^2 - 24 * I - 8 ≥ 0 := by nlinarith
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- `1 ≤ √I/√3 ≤ (3/5)√I` for `I ≥ 3`, because `√3 > 5/3`. -/
lemma sqrt_three_scale (hi : 3 ≤ I) : 1 ≤ 3 / 5 * √I := by
  have : (5 : ℝ) / 3 ≤ √I := le_sqrt_of_sq_le (by linarith)
  linarith

/-- `1/√I ≤ √I/3` for `I ≥ 3`. -/
lemma inv_sqrt_le (hi : 3 ≤ I) : 1 / √I ≤ √I / 3 := by
  have hp : 0 < √I := sqrt_pos.mpr (by linarith)
  rw [div_le_div_iff₀ hp (by norm_num), one_mul, mul_self_sqrt (by linarith)]
  exact hi

/-- Corollary 14: with `κ = √I` every term of `C₁` is a multiple of `√I L`; the six bounds add up
to `5063/360 < 15`. -/
lemma confidence_coeff_one (hi : 3 ≤ I) (hc : 0 < c) (hc' : c ≤ 1/9)
    (hl : 3 ≤ L) (hlc : logShift c ≤ L) (hlv : logCount v ≤ L) :
    coeff₁ I (√I) c v ≤ 15 * √I * L := by
  have hp : 0 < I := by linarith
  have hq : 0 < √I := sqrt_pos.mpr hp
  have hL : 0 ≤ L := by linarith
  have hs := sqrt_three_scale hi
  have hinv := inv_sqrt_le hi
  have s := sqrt_two_lt
  have s0 : 0 ≤ √2 := sqrt_nonneg 2
  have hlc0 := logShift_nn hc
  have hlv0 := logCount_nn v
  have hqL : 0 ≤ √I * L := by positivity
  -- (i) `(2(1 + c) + 2√2) L_c + L_V ≤ (56/9) L ≤ (56/9)(3/5) √I L < 4 √I L`
  have t1 : (2 * (1 + c) + 2 * √2) * logShift c + logCount v ≤ 4 * √I * L := by
    have a : (2 * (1 + c) + 2 * √2) * logShift c ≤ (2 * (10 / 9) + 3) * L :=
      mul_le_mul (by linarith) hlc hlc0 (by norm_num)
    have b : L ≤ 3 / 5 * √I * L := by nlinarith
    nlinarith
  -- (ii) `3√2 √I L_V ≤ (9/2) √I L`
  have t2 : 3 * √2 * √I * logCount v ≤ 9 / 2 * √I * L := by
    have := mul_le_mul_of_nonneg_left hlv (show 0 ≤ 3 * √2 * √I by positivity)
    nlinarith
  -- (iii) `√(3√2 I L_V) ≤ √(3√2) √I L ≤ (17/8) √I L`
  have t3 : √(3 * √2 * I * logCount v) ≤ 17 / 8 * √I * L := by
    rw [show 3 * √2 * I * logCount v = (3 * √2) * (I * logCount v) by ring,
      sqrt_mul (by positivity), sqrt_mul hp.le, ← mul_assoc]
    have hr : √(3 * √2) ≤ 17 / 8 := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    have hroot : √(logCount v) ≤ L := sqrt_le_iff.mpr ⟨hL, by nlinarith⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_right hr hq.le) hroot (sqrt_nonneg _) (by positivity)
  -- (iv) `2/√I ≤ (2/3) √I ≤ (2/9) √I L`
  have t4 : 2 / √I ≤ 2 / 9 * √I * L := by
    have : 2 / √I ≤ 2 / 3 * √I := by
      rw [div_eq_mul_one_div]; linarith
    nlinarith
  -- (v) `(2 + 2√2) I/√I + √(I/2) = (2 + 5√2/2) √I ≤ (23/4) √I ≤ (23/12) √I L`
  have t5 : (2 + 2 * √2) * I / √I + √(I / 2) ≤ 23 / 12 * √I * L := by
    have hII : I / √I = √I := by rw [div_eq_iff hq.ne', mul_self_sqrt hp.le]
    have e1 : (2 + 2 * √2) * I / √I = (2 + 2 * √2) * √I := by rw [mul_div_assoc, hII]
    have e2 : √(I / 2) = √2 / 2 * √I := by
      rw [sqrt_div hp.le, div_eq_iff (by positivity)]
      have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
      linear_combination (-(√I / 2)) * h2
    rw [e1, e2]
    have : (2 + 2 * √2) * √I + √2 / 2 * √I ≤ 23 / 4 * √I := by nlinarith
    nlinarith
  -- (vi) `2 + 3√2 < 13/2 ≤ (13/2)(3/5) √I (L/3) = (13/10) √I L`
  have t6 : 2 + 3 * √2 ≤ 13 / 10 * √I * L := by
    have : (1 : ℝ) ≤ 3 / 5 * √I * (L / 3) := by nlinarith
    nlinarith
  have hsplit : (2 + (2 + 2 * √2) * I) / √I = 2 / √I + (2 + 2 * √2) * I / √I := by ring
  unfold coeff₁
  rw [hsplit]
  nlinarith [t1, t2, t3, t4, t5, t6]

/-- Corollary 14: the three terms of `C₂` are below `(32/5) I L`, `(7/3) I L` and `(8/3) I L`,
and `32/5 + 7/3 + 8/3 = 57/5 < 12`. -/
lemma confidence_coeff_two (hi : 3 ≤ I) (hc : 0 < c)
    (hl : 3 ≤ L) (hlc : logShift c ≤ L) :
    coeff₂ I (√I) c ≤ 12 * I * L := by
  have hp : 0 < I := by linarith
  have hq : 0 < √I := sqrt_pos.mpr hp
  have hlc0 := logShift_nn hc
  have hL : 0 ≤ L := by linarith
  have s := sqrt_two_lt
  have s0 : 0 ≤ √2 := sqrt_nonneg 2
  have hs := sqrt_three_scale hi
  have hII : √I ≤ 3 / 5 * I := by
    have := mul_le_mul_of_nonneg_left hs hq.le
    nlinarith [mul_self_sqrt hp.le]
  have hIL : 0 ≤ I * L := by positivity
  -- first term: `4√2 (1 + I)/√I (L_c + 1) ≤ 4√2 (16/9) √I L ≤ 4√2 (16/9)(3/5) I L < (32/5) I L`
  have t1 : 4 * √2 * (1 + I) / √I * (logShift c + 1) ≤ 32 / 5 * I * L := by
    have e : (1 + I) / √I ≤ 4 / 3 * √I := by
      rw [div_le_iff₀ hq]
      nlinarith [mul_self_sqrt hp.le]
    have f : logShift c + 1 ≤ 4 / 3 * L := by linarith
    have g : 4 * √2 * (1 + I) / √I * (logShift c + 1) ≤
        4 * √2 * (4 / 3 * √I) * (4 / 3 * L) := by
      rw [mul_div_assoc]
      have : 0 ≤ (1 + I) / √I := by positivity
      gcongr
    have k : 4 * √2 * (4 / 3 * √I) * (4 / 3 * L) ≤ 4 * (3 / 2) * (4 / 3 * (3 / 5 * I)) * (4 / 3 * L) := by
      gcongr
    nlinarith
  -- second term: `(14√2/9) I L_c < (7/3) I L`
  have t2 : 14 * √2 / 9 * I * logShift c ≤ 7 / 3 * I * L := by
    have a : 14 * √2 / 9 ≤ (7 : ℝ) / 3 := by linarith
    have b := mul_le_mul_of_nonneg_left hlc hp.le
    nlinarith [mul_nonneg hp.le hlc0]
  -- third term: `4√2 I (1 + I)/I = 4√2 (1 + I) ≤ 4√2 (4/9) I L < (8/3) I L`
  have t3 : 4 * √2 * I * (1 + I) / (√I) ^ 2 ≤ 8 / 3 * I * L := by
    rw [sq_sqrt hp.le, mul_right_comm _ I, mul_div_cancel_right₀ _ hp.ne']
    have a : 1 + I ≤ 4 / 9 * I * L := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ 4 * √2 by positivity)]
  unfold coeff₂
  linarith [t1, t2, t3]

theorem confidence_constants (ht : 0 < T) (hi : 3 ≤ I) (h : 4 * I ≤ T) (hv : v ≤ T) :
    generalBound T I (√I) v ≤ confidenceBound T I v := by
  have hc := shift_pos ht (show 0 < I by linarith)
  obtain ⟨hlc,hlv⟩ := logs_budget hi hv
  have hl := logBudget_three hi h
  exact add_le_add
    (mul_le_mul_of_nonneg_right (confidence_coeff_one hi hc (shift_small ht h) hl hlc hlv)
      (by positivity))
    (mul_le_mul_of_nonneg_right (confidence_coeff_two hi hc hl hlc) (by positivity))

/-- A convenient bound valid for the entire run. The budget case is chosen before summing
over stages, so a stagewise minimum of two unrelated global estimates is never used. -/
def Guarantee (T : ℕ) (I κ : ℝ) (b : ℕ → ℝ) :=
  (∀ v, 1 ≤ v → v ≤ T → generalBound T I κ v ≤ b v) ∨
  (∀ v, 1 ≤ v → v ≤ T → (T : ℝ) ≤ b v)

lemma general_guarantee (T : ℕ) (I κ : ℝ) : Guarantee T I κ (generalBound T I κ) :=
  Or.inl fun _ _ _ ↦ le_rfl

lemma unit_guarantee (ht : 0 < T) (hi : 3 ≤ I) (hl : log (20 * T) ≤ I) :
    Guarantee T I 1 (regretBound T I) := by
  rcases le_or_gt (4 * I) (T : ℝ) with h|h
  · exact Or.inl fun _ _ hv ↦ unit_constants ht hi hl h hv
  right
  intro v hv _
  have hp : 0 < I := by linarith
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact le_trans (show (T : ℝ) ≤ 25 * I^2 by nlinarith)
    (le_mul_of_one_le_right (by positivity) hv')

lemma sqrt_guarantee (ht : 0 < T) (hi : 3 ≤ I) :
    Guarantee T I (√I) (confidenceBound T I) := by
  rcases le_or_gt (4 * I) (T : ℝ) with h|h
  · exact Or.inl fun _ _ hv ↦ confidence_constants ht hi h hv
  right
  intro v hv _
  have hp : 0 < I := by linarith
  have hl := logBudget_one T
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  unfold confidenceBound
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact le_trans (show (T : ℝ) ≤ 12 * I * logBudget T by nlinarith)
    (le_mul_of_one_le_right (by positivity) hv')

variable {K : ℕ} {E : Type} [Fintype E] {s : Path K E} {κ : ℝ}
variable {Q : Set (Plan K E)} {b : ℕ → ℝ} {ρ : ℕ → ℝ} {u : Plan K E}

theorem Path.Admissible.rate (a : s.Admissible T I κ Q) (g : Guarantee T I κ b)
    (clean : Regular s T I κ) (cert : (s.prox T I κ).Certificate T Q ρ) (hu : u ∈ Q) :
    s.regret T u ≤ s.bound T b + ∑ t ∈ range (T+1), ρ t := by
  rcases g with h|h
  · refine (a.general clean cert hu).trans (add_le_add_left ?_ _)
    exact sum_le_sum fun j _ ↦ h _ ((s j).count_pos a.ht) ((s j).count_le _)
  have h0 : 0 ≤ ∑ t ∈ range (T+1), ρ t := by
    refine sum_nonneg fun t ht ↦ ?_
    have hh := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hs := cert t hh _ (a.feasible t hh)
    simpa [Prox.model, Model.dual, Path.prox] using hs
  refine (a.trivial hu).trans (le_trans ?_ (le_add_of_nonneg_right h0))
  have hin : (K : ℝ) * T = ∑ _j : Fin K, (T : ℝ) := by simp
  rw [hin]
  exact sum_le_sum fun j _ ↦ h _ ((s j).count_pos a.ht) ((s j).count_le _)

theorem Path.Admissible.rate_exact (a : s.Admissible T I κ Q) (g : Guarantee T I κ b)
    (clean : Regular s T I κ) (cv : Convex ℝ Q) (opt : (s.prox T I κ).Optimal T Q) (hu : u ∈ Q) :
    s.regret T u ≤ s.bound T b := by
  simpa using a.rate g clean (a.proximal.exact_certificate cv opt) hu

end
end AdaptiveFTRL
