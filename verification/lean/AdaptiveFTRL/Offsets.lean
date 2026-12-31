import AdaptiveFTRL.Trajectory

/-!
# Deterministic bounds on the offset

The inverse rate can fall when a new label appears. The proofs use the separate monotonicity
of the scale and the cumulative count, without requiring monotone offsets or weights.
-/

namespace AdaptiveFTRL.Stage

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {E : Type} {s : Stage E} {T t u : ℕ} {I κ : ℝ} {e : E}

lemma r_inv_sq (s : Stage E) (T t : ℕ) :
    1 / (s.r T t) ^ 2 = T / (1 + (s.count t : ℝ)) := by
  rw [r_sq, one_div, inv_div]

lemma r_inv_sq_le (s : Stage E) (T t : ℕ) : 1 / (s.r T t) ^ 2 ≤ T := by
  rw [r_inv_sq]
  exact div_le_self (by positivity) (by simp)

lemma invRate_eq (s : Stage E) (ht : 0 < T) (t : ℕ) (e : E) :
    s.invRate T t e = s.r T t * (1 / (s.r T t) ^ 2 + s.n t e) := by
  have hr := s.r_pos ht t
  unfold invRate inverseRate
  field_simp

namespace Valid
variable (a : s.Valid T I κ)
include a

lemma num_pos (t : ℕ) : 0 < κ + 2 * I * s.r T t := by
  have := a.hk
  have := a.ip
  have := s.r_pos a.ht t
  positivity

omit a in
lemma inv_g (t : ℕ) (e : E) : 1 / s.g T I κ t e =
    s.invRate T t e / (κ + 2 * I * s.r T t) := by
  rw [g, offset, one_div, inv_div, invRate]

lemma g_lower (h : t ≤ T) (e : E) :
    max (κ / s.invRate T t e) (2 * I / (1 / (s.r T t) ^ 2 + s.n t e)) ≤ s.g T I κ t e := by
  have hr := s.r_pos a.ht t
  have hn := a.nn h e
  have hi := a.ip
  have hk := a.hk
  change _ ≤ (κ + 2 * I * s.r T t) / s.invRate T t e
  refine max_le (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (a.inv_pos h e).le) ?_
  rw [s.invRate_eq a.ht]
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp
  linarith

lemma inv_g_le (h : t ≤ T) (e : E) :
    1 / s.g T I κ t e ≤ s.invRate T t e / κ := by
  rw [inv_g]
  have := a.ip
  have := s.r_pos a.ht t
  exact div_le_div_of_nonneg_left (a.inv_pos h e).le a.hk (le_add_of_nonneg_right (by positivity))

lemma inv_g_split (h : t ≤ T) (e : E) :
    1 / s.g T I κ t e ≤
      min ((1 / s.r T t) / κ) ((1 / (s.r T t) ^ 2) / (2 * I)) + s.n t e / (2 * I) := by
  have hr := s.r_pos a.ht t
  have hi := a.ip
  have hk := a.hk
  have hn := a.nn h e
  rw [inv_g, invRate, inverseRate, add_div]
  have hden : 2 * I * s.r T t ≤ κ + 2 * I * s.r T t := le_add_of_nonneg_left hk.le
  apply add_le_add
  · apply le_min
    · exact div_le_div_of_nonneg_left (by positivity) hk (le_add_of_nonneg_right (by positivity))
    · refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) ?_
      exact le_of_eq (by field_simp)
  · refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) ?_
    exact le_of_eq (by field_simp)

lemma first_bound (h : t ≤ T) (he : e ∈ s.seen t) :
    s.d T I κ (s.first e) e ≤
      min (s.credit T e / κ) ((T / (1 + (s.rank e : ℝ))) / (2 * I)) := by
  have hf := (first_lt he).trans_le h
  refine (a.d_bounds hf e).2.trans ((a.inv_g_split hf.le e).trans ?_)
  rw [a.zero_of_unseen hf.le (s.first_new e), zero_div, add_zero, r_inv_sq, credit, rank]

lemma g_ratio (hu : u < T) (htu : t ≤ u) (e : E) :
    s.g T I κ t e ≤ (1 + s.n u e) * s.g T I κ u e := by
  have h := htu.trans hu.le
  have hr := s.r_pos a.ht t
  have hn := a.nn hu.le e
  have hi := a.ip
  have hmon := s.r_mono T htu
  have hs := s.r_le_one (htu.trans_lt hu)
  have ht1 : 1 ≤ 1 / s.r T t := (le_div_iff₀ hr).mpr (by linarith)
  have hr' : s.r T u ≤ 1 / s.r T t := (s.r_le_one hu).trans ht1
  have h1 : s.invRate T u e ≤ (1 + s.n u e) * s.invRate T t e := by
    calc
      _ ≤ 1 / s.r T t + (1 / s.r T t) * s.n u e :=
        add_le_add (one_div_le_one_div_of_le hr hmon) (mul_le_mul_of_nonneg_right hr' hn)
      _ = (1 + s.n u e) * (1 / s.r T t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg hr.le (a.nn h e))) (by positivity)
  change (_ : ℝ) / s.invRate T t e ≤ _ * ((_ : ℝ) / s.invRate T u e)
  rw [← mul_div_assoc, div_le_div_iff₀ (a.inv_pos h e) (a.inv_pos hu.le e)]
  refine (mul_le_mul (show κ + 2 * I * s.r T t ≤ κ + 2 * I * s.r T u by gcongr) h1
    (a.inv_pos hu.le e).le (a.num_pos u).le).trans ?_
  exact le_of_eq (by ring)

lemma g_shift (h : t ≤ T) (hn : s.n t e ≤ 7 / 2 * T) :
    shift T I ≤ s.g T I κ t e := by
  have ht := a.ht
  have hi := a.ip
  have hr := s.r_pos ht t
  have h0 := a.nn h e
  refine le_trans ?_ ((le_max_right _ _).trans (a.g_lower h e))
  unfold shift
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := add_le_add (s.r_inv_sq_le T t) hn
  nlinarith only [mul_le_mul_of_nonneg_left hh hi.le]

lemma step_invRate (h : t < T) (e : E) :
    s.invRate T (t + 1) e ≤ (3 / √2) * s.invRate T t e := by
  have hr := s.r_pos a.ht t
  have h2 : (1 : ℝ) ≤ √2 := by norm_num
  have hprev := a.inv_pos h.le e
  have hd : s.r T t * s.d T I κ t e ≤ s.invRate T t e / 2 := by
    have h1 : 2 * s.r T t ≤ κ + 2 * I * s.r T t := by nlinarith [a.hi, a.hk]
    have h2' := (a.d_bounds h e).2
    rw [inv_g] at h2'
    have hh := h2'.trans (div_le_div_of_nonneg_left hprev.le (by positivity) h1)
    exact (mul_le_mul_of_nonneg_left hh hr.le).trans (le_of_eq (by field_simp))
  have hm := one_div_le_one_div_of_le hr (s.r_mono T (Nat.le_succ t))
  have hb := mul_le_mul_of_nonneg_right (s.r_step T t) (a.nn h e)
  have hc := mul_le_mul_of_nonneg_left hd (sqrt_nonneg 2)
  have ho : 1 / s.r T t ≤ √2 * (1 / s.r T t) :=
    le_mul_of_one_le_left (by positivity) h2
  have h3 : (3 : ℝ) / √2 = √2 * (3/2) := by
    rw [div_eq_iff (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [invRate, inverseRate, h3]
  rw [a.step t h e] at hb ⊢
  unfold invRate inverseRate at hc ⊢
  linarith only [hm, hb, hc, ho]

end Valid
end
end AdaptiveFTRL.Stage
