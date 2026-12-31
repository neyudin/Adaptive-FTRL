import AdaptiveFTRL.Penalty

/-!
# The two estimation errors

The loss removed by the offset admits both a budget bound and a bound from the logarithmic
telescopes. The comparator term uses the uniform excess estimate, so the same event works for
every feasible comparator.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

def removedBound (T : ℕ) (I κ : ℝ) (v : ℕ) :=
  (3 * √2 * κ * logCount v + √(3 * √2 * I * logCount v)) * √((T : ℝ) * v)

def comparatorBound (T : ℕ) (I κ : ℝ) (v : ℕ) :=
  (2 * (1 + I) + 2 * √2 * I) / κ * √((T : ℝ) * v) + 4 * √2 * I * (1 + I) / κ ^ 2 * v

namespace Stage
variable {E : Type} (s : Stage E) (T : ℕ) (I κ : ℝ)

def removed (t : ℕ) (e : E) := s.signal false t e - s.q t e * s.est T I κ t e

def comparator (u : E → ℝ) (t : ℕ) (e : E) :=
  u e * (s.est T I κ t e - s.ell t e)

variable {s T I κ} {t : ℕ} {e : E} {u : E → ℝ}

namespace Valid
variable (a : s.Valid T I κ)
include a

lemma removed_eq (h : t < T) (e : E) : s.removed T I κ t e =
    s.z t * s.g T I κ t e * s.d T I κ t e := by
  have hp := a.den_pos h e
  by_cases he : s.pick t = e
  · simp only [removed, signal, est, d, he, if_true, Bool.false_eq_true, if_false]
    field_simp
    ring
  · simp [removed, signal, est, d, he]

lemma removed_rate (h : t < T) (e : E) :
    s.removed T I κ t e ≤ (3 / √2) *
      (κ * (s.d T I κ t e / s.invRate T (t+1) e) +
        2 * I * (s.r T t * s.d T I κ t e / s.invRate T (t+1) e)) := by
  have h1 := a.inv_pos h.le e
  have h2 := a.inv_pos h e
  have hd := (a.d_bounds h e).1
  have hg := a.g_pos h.le e
  rw [a.removed_eq h]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hg.le (a.hz t h).2) hd).trans ?_
  have hh := a.step_invRate h e
  have ht := mul_le_mul_of_nonneg_left hh (a.num_pos t).le
  have h3 : s.g T I κ t e ≤ (3 / √2) * ((κ + 2 * I * s.r T t) / s.invRate T (t+1) e) := by
    change (κ + 2 * I * s.r T t) / s.invRate T t e ≤ _
    rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]
    linarith only [ht]
  refine (mul_le_mul_of_nonneg_right h3 hd).trans ?_
  exact le_of_eq (by ring)

lemma removed_label (clean : s.Clean T I κ) (he : e ∈ s.seen T) :
    ∑ t ∈ range T, s.removed T I κ t e ≤ (3 / √2) *
      (κ * (s.after T e * logCount (s.count T)) + 2 * I * logCount (s.count T)) := by
  have := a.ip
  refine (sum_le_sum fun t ht ↦ a.removed_rate (mem_range.mp ht) e).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (a.rank_log clean he) a.hk.le)
    (mul_le_mul_of_nonneg_left (a.scale_log clean e) (by positivity))) (by positivity)

variable [Fintype E]

lemma removed_budget :
    (∑ t ∈ range T, ∑ e, s.removed T I κ t e) ≤ T := by
  calc
    _ ≤ ∑ _t ∈ range T, (1 : ℝ) := by
      refine sum_le_sum fun t ht ↦ ?_
      have h := mem_range.mp ht
      have hsum : ∑ e, s.signal false t e = s.z t := by simp [signal]
      simp only [removed, sum_sub_distrib, hsum]
      exact (sub_le_self _ (sum_nonneg fun e _ ↦ mul_nonneg (a.hq _ h e).1
        (a.est_bounds h e).1)).trans (a.hz _ h).2
    _ = _ := by simp

lemma removed_log (clean : s.Clean T I κ) :
    (∑ t ∈ range T, ∑ e, s.removed T I κ t e) ≤
      3 * √2 * κ * logCount (s.count T) * √((T : ℝ) * s.count T) +
      3 * √2 * I * logCount (s.count T) * s.count T := by
  refine (restrict_sum (s := s) _ (by
    intro t h e he
    simp [removed, signal, est, d, miss h he])).trans ?_
  refine (sum_le_sum fun _ he ↦ a.removed_label clean he).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
  have hlog := logCount_nn (s.count T)
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (s.after_sum a.ht T) hlog) a.hk.le
  have heq : (3 : ℝ) / √2 = 3 * √2 / 2 := by
    rw [div_eq_iff (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq]
  change 3 * √2 / 2 * (_ + (s.count T : ℝ) * _) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh (sqrt_nonneg 2)]

theorem removed_bound (clean : s.Clean T I κ) :
    (∑ t ∈ range T, ∑ e, s.removed T I κ t e) ≤ removedBound T I κ (s.count T) := by
  have hl := logCount_nn (s.count T)
  have hi := a.ip
  have hk := a.hk
  have cap : min (T : ℝ) (3 * √2 * I * logCount (s.count T) * s.count T) ≤
      √(3 * √2 * I * logCount (s.count T)) * √((T : ℝ) * s.count T) := by
    rw [← sqrt_mul (by positivity)]
    apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    refine (mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity)
      (Nat.cast_nonneg T)).trans ?_
    exact le_of_eq (by ring)
  rw [removedBound, add_mul, ← sub_le_iff_le_add']
  exact le_trans (le_min ((sub_le_self _ (by positivity)).trans a.removed_budget)
    (sub_le_iff_le_add'.mpr (a.removed_log clean))) cap

lemma comparator_label (clean : s.Clean T I κ) (he : e ∈ s.seen T)
    (b : s.Balanced T u) :
    ∑ t ∈ range T, s.comparator T I κ u t e ≤
      (1 + I) / κ * s.credit T e + I / κ * s.r T T * (u e * s.n T e) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ht.ne'
  have hk := a.hk
  have hi := a.ip
  have hc : 0 ≤ s.credit (t+1) e := (one_div_pos.mpr (s.r_pos a.ht _)).le
  unfold comparator
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (clean.excess t (by omega) e he) (b.box e).1).trans ?_
  rw [mul_add]
  apply add_le_add (mul_le_of_le_one_left (by positivity) (b.box e).2)
  have hh := a.rn_mono (show t + 1 ≤ t + 1 by rfl) (Nat.le_succ t) e
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (div_nonneg hi.le hk.le)) (b.box e).1).trans ?_
  unfold rn
  exact le_of_eq (by ring)

theorem comparator_bound (clean : s.Clean T I κ) (b : s.Balanced T u) :
    (∑ t ∈ range T, ∑ e, s.comparator T I κ u t e) ≤ comparatorBound T I κ (s.count T) := by
  have hk := a.hk
  have hi := a.ip
  refine (restrict_sum (s := s) _ (by
    intro t ht e he
    simp only [comparator, est, d, if_neg (miss ht he), mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (b.box e).1 (sub_nonpos.mpr (a.hv _ ht e).1))).trans ?_
  refine (sum_le_sum fun _ he ↦ a.comparator_label clean he b).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_assoc (I / κ)]
  have hh := (mul_le_mul_of_nonneg_left (a.balance clean b le_rfl)
    (s.r_pos a.ht T).le).trans a.r_mass
  refine (add_le_add (mul_le_mul_of_nonneg_left (s.credit_sum T T) (by positivity))
    (mul_le_mul_of_nonneg_left hh (by positivity))).trans ?_
  unfold comparatorBound
  exact le_of_eq (by ring)

end Valid

/-- What remains after the proximal inequality and the four-term regret decomposition. -/
def charge (s : Stage E) (T : ℕ) (I κ : ℝ) (u : E → ℝ) (t : ℕ) (e : E) :=
  s.penalty T I u t e + s.stability T I κ t e + s.removed T I κ t e + s.comparator T I κ u t e

lemma cost_identity (T : ℕ) (I κ : ℝ) (v : ℕ) :
    penaltyBound T I κ (shift T I) v + logCount v * √((T : ℝ) * v) +
      removedBound T I κ v + comparatorBound T I κ v + √(I/2) * √((T : ℝ) * v) =
      generalBound T I κ v := by
  unfold penaltyBound removedBound comparatorBound generalBound coeff₁ coeff₂
  ring

/-- The complete stage bound, with one stage's share of the sampling fluctuation. -/
theorem Valid.charge_bound [Fintype E] (a : s.Valid T I κ) (clean : s.Clean T I κ)
    (b : s.Balanced T u) (played : ∀ t < T, s.Balanced T (s.q t)) :
    (∑ t ∈ range T, ∑ e, s.charge T I κ u t e) + √((T : ℝ) * I / 2) ≤
      generalBound T I κ (s.count T) := by
  have hc : (1 : ℝ) ≤ s.count T := by exact_mod_cast s.count_pos a.ht
  have hi := a.ip
  rw [← cost_identity]
  simp only [charge, sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add (add_le_add (a.penalty_bound clean b played)
    (a.stability_bound clean)) (a.removed_bound clean)) (a.comparator_bound clean b)) ?_
  rw [← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ (T : ℝ) * I by positivity)]

end Stage
end
end AdaptiveFTRL
