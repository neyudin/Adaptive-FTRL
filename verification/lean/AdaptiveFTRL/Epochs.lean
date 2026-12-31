import AdaptiveFTRL.TreeTraining

/-!
# Readiness at a deterministic epoch

At epoch `j` the two players use a fresh budget of `2^j` episodes. The confidence level
spent at that epoch is `δ / 2^(j+1)`. We use the exact two-term estimate from the regret
theorem, including the term linear in the observed action counts.
-/

namespace AdaptiveFTRL.Epoch

open Finset Real Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false

def length (j : ℕ) : ℕ := 2^j

def risk (δ : ℝ) (j : ℕ) := δ / 2^(j+1)

def index (H : ℕ) (δ : ℝ) (j : ℕ) := confidence H (length j) (risk δ j)

def bound {H : ℕ} (T : ℕ) (I : ℝ) (v : Fin H → ℕ) :=
  22 * I / √(T : ℝ) * (∑ h, √(v h : ℝ)) + 25 * I ^ 2 / T * ∑ h, (v h : ℝ)

def test {H : ℕ} (δ : ℝ) (j : ℕ) (v : Fin H → ℕ) :=
  bound (length j) (index H δ j) v

def bit {H : ℕ} (δ ε : ℝ) (j : ℕ) (v : Fin H → ℕ) := decide (test δ j v ≤ ε / 2)

def Ready {H : ℕ} (δ ε : ℝ) (A : Fin 2 → Fin H → ℕ) (j : ℕ) :=
  ∀ i, test δ j (A i) ≤ ε / 2

variable {δ ε I C : ℝ} {j H T : ℕ} {v w : Fin H → ℕ}

lemma length_pos (j : ℕ) : 0 < length j := by unfold length; positivity

@[simp] lemma cast_length (j : ℕ) : (length j : ℝ) = 2^j := by simp [length]

lemma risk_pos (hd : 0 < δ) (j : ℕ) : 0 < risk δ j := by unfold risk; positivity

lemma risk_lt (hd : δ < 1) (j : ℕ) : risk δ j < 1 :=
  (div_lt_one (by positivity : (0 : ℝ) < 2^(j+1))).mpr
    (hd.trans_le (one_le_pow₀ (by norm_num)))

lemma index_pos (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1) (j : ℕ) : 0 < index H δ j :=
  lt_trans (by norm_num) (confidence_lower hh (length_pos j) (risk_pos hd j) (risk_lt hd' j)).1

lemma bound_eq (ht : 0 < T) (I : ℝ) (v : Fin H → ℕ) :
    bound T I v = (22 * I * (∑ h, √((T : ℝ) * v h)) + 25 * I ^ 2 * ∑ h, (v h : ℝ)) / T := by
  simp only [bound, sqrt_mul (Nat.cast_nonneg _), ← mul_sum]
  have h : 0 < (T : ℝ) := by positivity
  field_simp
  ring_nf
  rw [sq_sqrt h.le]

lemma monotone (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1) (h : ∀ t, v t ≤ w t) (j : ℕ) :
    test δ j v ≤ test δ j w := by
  have := index_pos hh hd hd' j
  unfold test bound
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ ↦ sqrt_le_sqrt (by exact_mod_cast h t))
      (by positivity))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ ↦ by exact_mod_cast h t) (by positivity))

lemma logb_upper (ht : 0 < T) : logb 2 (8 + 28 * T) ≤ 72 * (T : ℝ) := by
  rw [logb, div_le_iff₀ (by positivity : 0 < log 2)]
  have h : (1 : ℝ) ≤ T := by exact_mod_cast ht
  linarith only [h, log_le_sub_one_of_pos (by positivity : 0 < (8 : ℝ)+28*T),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) T)]

lemma confidence_upper (hh : 0 < H) (ht : 0 < T) (hd : 0 < δ) :
    confidence H T δ ≤ log (288 * (H : ℝ) * T^2 / δ) := by
  have hl : 0 < logb 2 (8 + 28 * T) := by linarith only [logb_factor ht]
  apply log_le_log (by positivity)
  apply div_le_div_of_nonneg_right _ hd.le
  linarith only [mul_le_mul_of_nonneg_left (logb_upper ht) (show 0 ≤ (H : ℝ)*T by positivity)]

lemma index_eq (hh : 0 < H) (hd : 0 < δ) (j : ℕ) :
    index H δ j = confidence H (length j) δ + log (2 * (length j : ℝ)) := by
  have ht := length_pos j
  have hl : 0 < logb 2 (8 + 28 * length j) := by linarith only [logb_factor ht]
  rw [index, risk, confidence, confidence, ← log_mul (by positivity) (by positivity),
    cast_length, pow_succ]
  congr 1
  field_simp

lemma index_upper (hh : 0 < H) (hd : 0 < δ) (hj : 1 ≤ j) :
    index H δ j ≤ (576 * (H : ℝ) / δ + 3) * j := by
  let c := 576 * (H : ℝ) / δ
  have hc : 0 < c := by unfold c; positivity
  have h := confidence_upper hh (length_pos j) (risk_pos hd j)
  refine h.trans ?_
  rw [cast_length, risk, show 288 * (H : ℝ) * (2^j)^2 / (δ / 2^(j+1)) =
      c * (2^j)^3 by unfold c; rw [pow_succ]; field_simp; ring,
    log_mul hc.ne' (by positivity), log_pow, log_pow]
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  push_cast
  change _ ≤ (c + 3) * j
  linarith only [log_le_sub_one_of_pos hc, mul_le_mul_of_nonneg_left hj' hc.le,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (α := ℝ) j)]

lemma index_sq_tendsto (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1) :
    Tendsto (fun j ↦ (index H δ j)^2 / (length j : ℝ)) atTop (𝓝 0) := by
  have ratio := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)
  have lim := ratio.const_mul ((576 * (H : ℝ) / δ + 3)^2)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ ↦ by positivity) ((eventually_ge_atTop 1).mono fun j hj ↦ ?_)
  rw [cast_length, ← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (index_pos hh hd hd' j).le
    (index_upper hh hd hj) _) (by positivity)

lemma test_tendsto (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1) (v : Fin H → ℕ) :
    Tendsto (fun j ↦ test δ j v) atTop (𝓝 0) := by
  have h := index_sq_tendsto hh hd hd'
  have hr := (h.sqrt.const_mul 22).mul_const (∑ t, √(v t : ℝ))
  have hl := (h.const_mul 25).mul_const (∑ t, (v t : ℝ))
  simp only [sqrt_zero, mul_zero, zero_mul] at hr hl
  have lim := hr.add hl
  rw [add_zero] at lim
  refine lim.congr' (Eventually.of_forall fun j ↦ ?_)
  rw [sqrt_div (sq_nonneg _), sqrt_sq (index_pos hh hd hd' j).le]
  unfold test bound
  ring

theorem first (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1) (he : 0 < ε)
    (A : Fin 2 → Fin H → ℕ) :
    ∃ J, Ready δ ε A J ∧ ∀ j < J, ¬ Ready δ ε A j := by
  have ev : ∀ᶠ j in atTop, Ready δ ε A j := by
    unfold Ready
    refine eventually_all.mpr fun i ↦ ?_
    exact ((test_tendsto hh hd hd' (A i)).eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))).mono (fun _ h ↦ le_of_lt h)
  have ex := ev.exists
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ h ↦ Nat.find_min ex h⟩

/-- A deterministic sufficient budget for each player's readiness test. -/
theorem sufficient (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ H)
    (hc : ∑ h, (v h : ℝ) ≤ C) (hb : 8000 * I ^ 2 * H * C / ε^2 ≤ T) :
    bound T I v ≤ ε / 2 := by
  rw [div_le_iff₀ (by positivity)] at hb
  have hH : 0 < (H : ℝ) := he.trans_le he'
  have hc' : 0 ≤ C := le_trans (by positivity) hc
  have cs : (∑ h, √(v h : ℝ))^2 ≤ (H : ℝ) * C := by
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ √(v i : ℝ))
    rw [card_univ, Fintype.card_fin] at h
    simp only [sq_sqrt (Nat.cast_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hc hH.le)
  have h1 : 22 * I / √(T : ℝ) * (∑ h, √(v h : ℝ)) ≤ ε / 4 := by
    apply root_term ht (by positivity)
    linarith only [hb, mul_le_mul_of_nonneg_left cs (sq_nonneg I),
      show 0 ≤ I ^ 2 * H * C by positivity]
  have h2 : 25 * I ^ 2 / T * (∑ h, (v h : ℝ)) ≤ ε / 4 := by
    apply linear_term ht
    apply le_of_mul_le_mul_right _ hH
    linarith only [hb, mul_le_mul_of_nonneg_left hc (show 0 ≤ I ^ 2 * H by positivity),
      mul_le_mul_of_nonneg_right he' (show 0 ≤ ε * T by positivity),
      show 0 ≤ ε * T * H by positivity]
  unfold bound
  linarith

end
end AdaptiveFTRL.Epoch
