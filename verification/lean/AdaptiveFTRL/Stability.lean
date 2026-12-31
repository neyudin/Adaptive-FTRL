import AdaptiveFTRL.Grid

/-!
# Stability at one stage

The virtual count used in the logarithmic telescope is a proof device. It is absent from
both the loss estimates and the update. At a label's first visit the successor weight already
includes its share of the reciprocal scale.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

lemma logCount_nn (v : ℕ) : 0 ≤ logCount v :=
  log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) v])

lemma logShift_nn {c : ℝ} (hc : 0 < c) : 0 ≤ logShift c :=
  log_nonneg (le_add_of_nonneg_right (by positivity))

namespace Stage
variable {E : Type} (s : Stage E) (T : ℕ) (I κ : ℝ)

/-- The rank-dependent denominator in the proof of stability. -/
def base (e : E) := s.after T e / s.r T T

def floorCount := T / (1 + (s.count T : ℝ))

def stability (t : ℕ) (e : E) :=
  (s.q t e + shift T I) * s.est T I κ t e ^ 2 / (2 * s.wt T (t+1) e)

variable {s T I κ} {t : ℕ} {e : E}

lemma floor_eq (s : Stage E) (T : ℕ) : s.floorCount T = 1 / s.r T T ^ 2 :=
  (s.r_inv_sq T T).symm

lemma floor_pos (s : Stage E) (ht : 0 < T) : 0 < s.floorCount T := by
  unfold floorCount
  positivity

lemma base_eq (_ht : 0 < T) (he : e ∈ s.seen T) :
    s.base T e = T / √((1 + (s.count T : ℝ)) * (1 + ((s.rank e : ℝ) + 1))) := by
  rw [base, after_eq T he, r, scale, sqrt_div (by positivity), sqrt_mul (by positivity),
    add_comm (1 : ℝ) ((s.rank e : ℝ) + 1)]
  field_simp
  simp [sq_sqrt]

lemma base_ge (ht : 0 < T) (he : e ∈ s.seen T) : s.floorCount T ≤ s.base T e := by
  have hr := s.r_pos ht T
  have h := one_div_le_one_div_of_le (s.r_pos ht _) (s.r_mono T (Nat.succ_le_of_lt (first_lt he)))
  rw [floor_eq, sq, ← div_div, base]
  exact div_le_div_of_nonneg_right h hr.le

namespace Valid
variable (a : s.Valid T I κ)
include a

lemma floor_invRate (h : t ≤ T) (e : E) :
    s.r T t * (s.floorCount T + s.n t e) ≤ s.invRate T t e := by
  rw [s.invRate_eq a.ht, floorCount, r_inv_sq]
  have hr := s.r_pos a.ht t
  gcongr
  exact s.count_mono h

lemma rank_invRate (h : t < T) (he : s.pick t = e) :
    s.base T e + s.n (t+1) e ≤ s.after T e * s.invRate T (t+1) e := by
  have hm : e ∈ s.seen (t+1) := by simp [he]
  have hp : 0 ≤ s.after T e := (one_div_pos.mpr (s.r_pos a.ht _)).le
  have h1 := one_div_le_one_div_of_le (s.r_pos a.ht _) (s.r_mono T h)
  have h2 := s.r_mono T (Nat.succ_le_of_lt (first_lt hm))
  have h3 : 1 ≤ s.after T e * s.r T (t+1) := by
    rw [after, one_div, le_inv_mul_iff₀ (s.r_pos a.ht _)]
    simpa using h2
  rw [invRate, inverseRate, mul_add, ← mul_assoc _ (s.r T (t+1)), base, div_eq_mul_one_div]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hp)
    (le_mul_of_one_le_left (a.nn h e) h3)

lemma log_telescope (clean : s.Clean T I κ) {m : ℝ} (hm : s.floorCount T ≤ m) (e : E) :
    ∑ t ∈ range T, s.d T I κ t e / (m + s.n (t+1) e) ≤ logCount (s.count T) := by
  have hp := (s.floor_pos a.ht).trans_le hm
  calc
    _ ≤ ∑ t ∈ range T, (log (m + s.n (t+1) e) - log (m + s.n t e)) := by
      refine sum_le_sum fun t ht ↦ ?_
      have h := mem_range.mp ht
      have h1 := add_pos_of_pos_of_nonneg hp (a.nn h.le e)
      have h2 := add_pos_of_pos_of_nonneg hp (a.nn h e)
      have hlog := log_le_sub_one_of_pos (div_pos h1 h2)
      rw [log_div h1.ne' h2.ne'] at hlog
      have hh : s.d T I κ t e / (m + s.n (t+1) e) +
          (m + s.n t e) / (m + s.n (t+1) e) = 1 := by
        rw [← add_div, div_eq_iff h2.ne', a.step t h]
        ring
      linarith
    _ = log (1 + s.n T e / m) := by
      rw [sum_range_sub (fun t ↦ log (m + s.n t e)), a.init, add_zero,
        ← log_div (add_pos_of_pos_of_nonneg hp (a.nn le_rfl e)).ne' hp.ne',
        add_div, div_self hp.ne']
    _ ≤ _ := by
      have ht := a.ht
      have hn := a.nn le_rfl e
      apply log_le_log (by positivity)
      have h1 := div_le_div₀ (by positivity) (clean.cap T le_rfl e) (s.floor_pos ht) hm
      unfold floorCount at h1
      rw [div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ (by positivity)] at h1
      linarith

lemma rank_log (clean : s.Clean T I κ) (he : e ∈ s.seen T) :
    ∑ t ∈ range T, s.d T I κ t e / s.invRate T (t+1) e ≤
      s.after T e * logCount (s.count T) := by
  have hp : 0 ≤ s.after T e := (one_div_pos.mpr (s.r_pos a.ht _)).le
  have hb := base_ge a.ht he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.log_telescope clean hb e) hp)
  rw [mul_sum]
  refine sum_le_sum fun t ht ↦ ?_
  have h := mem_range.mp ht
  by_cases hh : s.pick t = e
  · have h1 := add_pos_of_pos_of_nonneg ((s.floor_pos a.ht).trans_le hb) (a.nn h e)
    rw [← mul_div_assoc, div_le_div_iff₀ (a.inv_pos h e) h1]
    linarith only [mul_le_mul_of_nonneg_left (a.rank_invRate h hh) (a.d_bounds h e).1]
  · simp [d, hh]

lemma scale_log (clean : s.Clean T I κ) (e : E) :
    ∑ t ∈ range T, s.r T t * s.d T I κ t e / s.invRate T (t+1) e ≤ logCount (s.count T) := by
  refine le_trans (sum_le_sum ?_) (a.log_telescope clean le_rfl e)
  intro t ht
  have h := mem_range.mp ht
  have h1 := add_pos_of_pos_of_nonneg (s.floor_pos a.ht) (a.nn h e)
  rw [div_le_div_iff₀ (a.inv_pos h e) h1]
  have h2 := (mul_le_mul_of_nonneg_right (s.r_mono T (Nat.le_succ t)) h1.le).trans
    (a.floor_invRate h e)
  linarith only [mul_le_mul_of_nonneg_left h2 (a.d_bounds h e).1]

lemma squared_est (clean : s.Clean T I κ) (h : t < T) (e : E) :
    (s.q t e + shift T I) * s.est T I κ t e ^ 2 ≤ s.d T I κ t e := by
  have he := a.est_bounds h e
  have hc := shift_pos a.ht a.ip
  have hq := (a.hq _ h e).1
  have hg := a.g_shift h.le (clean.cap t h.le e)
  have hd := (a.d_bounds h e).1
  calc
    _ ≤ (s.q t e + s.g T I κ t e) * s.d T I κ t e ^ 2 := by
      exact mul_le_mul (by gcongr) (pow_le_pow_left₀ he.1 he.2 _) (by positivity)
        (a.den_pos h e).le
    _ = _ := by
      unfold d
      split
      · have := a.den_pos h e
        field_simp
      · ring

lemma stability_single (clean : s.Clean T I κ) (h : t < T) (e : E) :
    s.stability T I κ t e ≤ (s.d T I κ t e / s.invRate T (t+1) e) / 2 := by
  unfold stability
  by_cases hh : s.pick t = e
  · rw [a.wt_eq h hh, div_div, mul_comm (s.invRate T (t+1) e)]
    exact div_le_div_of_nonneg_right (a.squared_est clean h e)
      (mul_nonneg (by norm_num) (a.inv_pos h e).le)
  · simp [est, d, hh]

omit a in
lemma restrict_sum [Fintype E] (f : ℕ → E → ℝ)
    (ho : ∀ t < T, ∀ e ∉ s.seen T, f t e ≤ 0) :
    (∑ t ∈ range T, ∑ e, f t e) ≤ ∑ e ∈ s.seen T, ∑ t ∈ range T, f t e := by
  rw [sum_comm (s := range T)]
  have H := sum_le_sum_of_subset_of_nonneg (f := fun e ↦ -∑ t ∈ range T, f t e)
    (subset_univ (s.seen T)) (fun e _ he ↦ neg_nonneg.mpr (sum_nonpos fun t ht ↦
      ho _ (mem_range.mp ht) e he))
  simpa only [sum_neg_distrib, neg_le_neg_iff] using H

omit a in
lemma miss (h : t < T) (he : e ∉ s.seen T) : s.pick t ≠ e :=
  fun eq ↦ he (mem_image.mpr ⟨t, mem_range.mpr h, eq⟩)

/-- The successor weight controls the stability cost even on the first visit. -/
theorem stability_bound [Fintype E] (clean : s.Clean T I κ) :
    (∑ t ∈ range T, ∑ e, s.stability T I κ t e) ≤
      logCount (s.count T) * √((T : ℝ) * s.count T) := by
  refine (restrict_sum (s := s) _ (by
    intro t h e he
    simp [stability, est, d, miss h he])).trans ?_
  calc
    _ ≤ ∑ e ∈ s.seen T, (s.after T e * logCount (s.count T)) / 2 := by
      refine sum_le_sum fun e he ↦ ?_
      refine (sum_le_sum fun t ht ↦ a.stability_single clean (mem_range.mp ht) e).trans ?_
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (a.rank_log clean he) (by norm_num)
    _ ≤ _ := by
      rw [← sum_div, ← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right (s.after_sum a.ht T) (logCount_nn (s.count T))]

end Valid
end Stage
end
end AdaptiveFTRL
