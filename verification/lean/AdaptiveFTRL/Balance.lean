import AdaptiveFTRL.Stability

/-!
# Reach balance on the sampled set

Cumulative reach is bounded after weighting by any feasible realization plan. This applies
also to a played plan held fixed while summing over the other episodes.
-/

namespace AdaptiveFTRL.Stage

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {E : Type} (s : Stage E) (T : ℕ) (I κ : ℝ)

structure Balanced [Fintype E] (u : E → ℝ) : Prop where
  box : ∀ e, u e ∈ Set.Icc (0 : ℝ) 1
  mass : ∀ t < T, ∑ e, u e * s.p t e = 1

def reserve := 4 * (1 + I) / κ * √((T : ℝ) * s.count T)

def massCap := 2 * (T : ℝ) + s.reserve T I κ

variable {s T I κ} {u : E → ℝ} {t : ℕ}

lemma Balanced.reach [Fintype E] (b : s.Balanced T u) (h : t ≤ T) :
    ∑ e, u e * s.reach t e = t := by
  simp only [Stage.reach, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ range t, (1 : ℝ) :=
      sum_congr rfl fun _ hi ↦ b.mass _ ((mem_range.mp hi).trans_le h)
    _ = _ := by simp

namespace Valid
variable (a : s.Valid T I κ)
include a

lemma reserve_nn : 0 ≤ s.reserve T I κ := by
  have := a.ip
  have := a.hk
  unfold reserve
  positivity

lemma cap_nn : 0 ≤ s.massCap T I κ :=
  add_nonneg (by positivity) a.reserve_nn

lemma allowance_sum :
    ∑ e ∈ s.seen T, s.allowance T I κ e ≤ s.reserve T I κ := by
  have := a.ip
  have := a.hk
  unfold allowance reserve
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (s.credit_sum T T) (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma balance [Fintype E] (clean : s.Clean T I κ) (b : s.Balanced T u) (h : t ≤ T) :
    ∑ e ∈ s.seen T, u e * s.n t e ≤ s.massCap T I κ := by
  calc
    _ ≤ ∑ e ∈ s.seen T, (2 * (u e * s.reach t e) + s.allowance T I κ e) := by
      refine sum_le_sum fun e _ ↦ ?_
      have he := clean.counts t h e
      have h1 := he.trans (add_le_add_right (min_le_left ..) _)
      refine (mul_le_mul_of_nonneg_left h1 (b.box e).1).trans ?_
      rw [mul_add, mul_left_comm]
      exact add_le_add le_rfl (mul_le_of_le_one_left (a.allowance_nn e) (b.box e).2)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) a.allowance_sum
      calc
        _ ≤ ∑ e, u e * s.reach t e := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun e _ _ ↦ mul_nonneg (b.box e).1 (a.reach_bounds h e).1)
        _ = t := b.reach h
        _ ≤ (T : ℝ) := by exact_mod_cast h

lemma prod_final (v : ℝ) :
    s.r T T * √((T : ℝ) * v) = √((1 + (s.count T : ℝ)) * v) := by
  have ht := a.ht
  rw [r, scale, ← sqrt_mul (by positivity), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

lemma r_budget : s.r T T * T ≤ √2 * √((T : ℝ) * s.count T) := by
  have hc : (1 : ℝ) ≤ s.count T := by exact_mod_cast s.count_pos a.ht
  have he := a.prod_final T
  rw [sqrt_mul_self (by positivity)] at he
  rw [he, ← sqrt_mul (by norm_num)]
  apply sqrt_le_sqrt
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) T)]

lemma r_reserve :
    s.r T T * s.reserve T I κ ≤ 4 * √2 * (1 + I) / κ * s.count T := by
  have hc : (1 : ℝ) ≤ s.count T := by exact_mod_cast s.count_pos a.ht
  have := a.ip
  have := a.hk
  unfold reserve
  rw [mul_left_comm, a.prod_final _]
  have he : √((1 + (s.count T : ℝ)) * s.count T) ≤ √2 * s.count T := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by norm_num)]
    nlinarith
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma r_mass :
    s.r T T * s.massCap T I κ ≤
      2 * √2 * √((T : ℝ) * s.count T) + 4 * √2 * (1 + I) / κ * s.count T := by
  rw [massCap, mul_add, mul_left_comm, mul_assoc (2 : ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left a.r_budget (by norm_num : (0 : ℝ) ≤ 2)) a.r_reserve

lemma shift_n (clean : s.Clean T I κ) (e : E) : shift T I * s.n T e ≤ 14 / 9 * I := by
  have ht := a.ht
  have hi := a.ip
  refine (mul_le_mul_of_nonneg_left (clean.cap T le_rfl e) (shift_pos ht hi).le).trans ?_
  unfold shift
  exact le_of_eq (by field_simp; ring)

lemma q_d (h : t < T) (e : E) :
    s.q t e * s.d T I κ t e ≤ if s.pick t = e then 1 else 0 := by
  unfold d
  split
  · rw [← div_eq_mul_one_div]
    exact (div_le_one (a.den_pos h e)).mpr (le_add_of_nonneg_right (a.g_pos h.le e).le)
  · simp

end Valid
end
end AdaptiveFTRL.Stage
