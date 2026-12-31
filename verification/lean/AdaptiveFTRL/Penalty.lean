import AdaptiveFTRL.Balance

/-!
# Positive increments of a signed regularizer

At discovery the reciprocal scale enters the weight. Thereafter this part of the weight only
decreases. The remainder is a product of two nondecreasing sequences, so its increments can
be bounded separately for the comparator and for the moving centers.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

def penaltyBound (T : ℕ) (I κ c : ℝ) (v : ℕ) :=
  (2 * (1 + c) * logShift c + 2 * √2 * logShift c + 2 + 3 * √2) * √((T : ℝ) * v) +
    (4 * √2 * (1 + I) / κ * (logShift c + 1) + 14 * √2 / 9 * I * logShift c) * v

namespace Stage
variable {E : Type} (s : Stage E) (T : ℕ) (I : ℝ)

def growth (t : ℕ) (e : E) := s.rn T (t+1) e - s.rn T t e

def penalty (u : E → ℝ) (t : ℕ) (e : E) :=
  max (s.wt T (t+1) e - s.wt T t e) 0 *
    divergence (shift T I) (u e) (s.q t e)

variable {s T I} {κ : ℝ} {t : ℕ} {e : E} {u : E → ℝ}

namespace Valid
variable (a : s.Valid T I κ)
include a

lemma growth_nn (h : t < T) (e : E) : 0 ≤ s.growth T t e :=
  sub_nonneg.mpr (a.rn_mono h (Nat.le_succ t) e)

lemma growth_eq (h : t < T) (e : E) :
    s.growth T t e = s.r T (t+1) * s.d T I κ t e +
      (s.r T (t+1) - s.r T t) * s.n t e := by
  rw [growth, rn, rn, a.step t h]
  ring

lemma growth_sum (e : E) : ∑ t ∈ range T, s.growth T t e = s.r T T * s.n T e := by
  unfold growth
  rw [sum_range_sub (fun t ↦ s.rn T t e), rn, rn, a.init, mul_zero, sub_zero]

lemma wt_seen (h : t ≤ T) (he : e ∈ s.seen t) :
    s.wt T t e = 1 / s.r T t + s.rn T t e :=
  if_pos ((a.state h e).2.mpr he)

lemma wt_unseen (h : t ≤ T) (he : e ∉ s.seen t) : s.wt T t e = 0 := by
  simp [wt, weight, a.zero_of_unseen h he]

lemma increment (h : t < T) (e : E) :
    max (s.wt T (t+1) e - s.wt T t e) 0 ≤
      (if t = s.first e then s.after T e else 0) + s.growth T t e := by
  have hg := a.growth_nn h e
  have hpos : 0 ≤ s.after T e := (one_div_pos.mpr (s.r_pos a.ht _)).le
  have hfirst : 0 ≤ if t = s.first e then s.after T e else 0 := ite_nonneg hpos le_rfl
  refine max_le ?_ (add_nonneg hfirst hg)
  by_cases seen : e ∈ s.seen t
  · have seen' := s.seen_mono (Nat.le_succ t) seen
    rw [a.wt_seen h seen', a.wt_seen h.le seen, growth]
    linarith only [one_div_le_one_div_of_le (s.r_pos a.ht t) (s.r_mono T (Nat.le_succ t)), hfirst]
  rw [a.wt_unseen h.le seen, sub_zero]
  by_cases next : e ∈ s.seen (t+1)
  · have hf : t = s.first e := by
      have hp : e = s.pick t := by simpa [seen] using next
      subst e
      exact (first_eq seen).symm
    rw [a.wt_seen h next, if_pos hf, after, growth]
    have h0 : s.rn T t e = 0 := by rw [rn, a.zero_of_unseen h.le seen, mul_zero]
    rw [h0, sub_zero, hf]
  · rw [a.wt_unseen h next]
    exact add_nonneg hfirst hg

lemma penalty_miss (h : t < T) (he : e ∉ s.seen T) (u : E → ℝ) :
    s.penalty T I u t e = 0 := by
  rw [penalty, a.wt_unseen h (fun hm ↦ he (s.seen_mono h hm)),
    a.wt_unseen h.le (fun hm ↦ he (s.seen_mono h.le hm))]
  simp

lemma penalty_single (h : t < T) (hu : u e ∈ Set.Icc (0 : ℝ) 1) :
    s.penalty T I u t e ≤
      (if t = s.first e then s.after T e * ((1 + shift T I) * logShift (shift T I) + 1) else 0) +
      (s.growth T t e * ((u e + shift T I) * logShift (shift T I)) +
        s.growth T t e * s.q t e) := by
  have hc := shift_pos a.ht a.ip
  have hq := a.hq t h e
  have hd := divergence_props hc hu hq.1
  have hg := a.growth_nn h e
  have hp : 0 ≤ s.after T e := (one_div_pos.mpr (s.r_pos a.ht _)).le
  have hbig := hd.2.trans (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add_left hu.2 _) (logShift_nn hc)) hq.2)
  refine (mul_le_mul_of_nonneg_right (a.increment h e) hd.1).trans ?_
  rw [add_mul, ← mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hd.2 hg)
  split
  · exact mul_le_mul_of_nonneg_left hbig hp
  · exact (zero_mul _).le

lemma penalty_label (he : e ∈ s.seen T) (hu : u e ∈ Set.Icc (0 : ℝ) 1) :
    ∑ t ∈ range T, s.penalty T I u t e ≤
      s.after T e * ((1 + shift T I) * logShift (shift T I) + 1) +
      (s.r T T * s.n T e * ((u e + shift T I) * logShift (shift T I)) +
        ∑ t ∈ range T, s.growth T t e * s.q t e) := by
  refine (sum_le_sum fun t ht ↦ a.penalty_single (mem_range.mp ht) hu).trans ?_
  simp only [sum_add_distrib, ← sum_mul, a.growth_sum, sum_ite_eq',
    mem_range.mpr (first_lt he), if_true, le_refl]

variable [Fintype E]

lemma center_step (clean : s.Clean T I κ) (h : t < T) (b : s.Balanced T (s.q t)) :
    ∑ e ∈ s.seen T, s.growth T t e * s.q t e ≤
      s.r T T + (s.r T (t+1) - s.r T t) * s.massCap T I κ := by
  have hr := s.r_pos a.ht (t+1)
  have hdr := sub_nonneg.mpr (s.r_mono T (Nat.le_succ t))
  calc
    _ = ∑ e ∈ s.seen T, (s.r T (t+1) * (s.q t e * s.d T I κ t e) +
        (s.r T (t+1) - s.r T t) * (s.q t e * s.n t e)) := by
      refine sum_congr rfl fun e _ ↦ ?_
      rw [a.growth_eq h]
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (a.balance clean b h.le) hdr)
      have h1 : ∑ e ∈ s.seen T, s.q t e * s.d T I κ t e ≤ 1 := by
        refine (sum_le_sum fun e _ ↦ a.q_d h e).trans ?_
        have hm : s.pick t ∈ s.seen T := mem_image.mpr ⟨t, mem_range.mpr h, rfl⟩
        simp [hm]
      exact (mul_le_of_le_one_right hr.le h1).trans (s.r_mono T h)

lemma centers (clean : s.Clean T I κ) (b : ∀ t < T, s.Balanced T (s.q t)) :
    ∑ e ∈ s.seen T, ∑ t ∈ range T, s.growth T t e * s.q t e ≤
      s.r T T * T + s.r T T * s.massCap T I κ := by
  rw [sum_comm]
  refine (sum_le_sum fun t ht ↦ a.center_step clean (mem_range.mp ht)
    (b _ (mem_range.mp ht))).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm (T : ℝ),
    ← sum_mul, sum_range_sub (s.r T)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_self _ (s.r_pos a.ht 0).le) a.cap_nn)

lemma comparator_growth (clean : s.Clean T I κ) (b : s.Balanced T u) :
    ∑ e ∈ s.seen T, s.r T T * s.n T e * ((u e + shift T I) * logShift (shift T I)) ≤
      (s.r T T * s.massCap T I κ + √2 * (14 / 9 * I * s.count T)) * logShift (shift T I) := by
  have hc := shift_pos a.ht a.ip
  have hp := a.ip
  have hr := s.r_pos a.ht T
  calc
    _ = (s.r T T * (∑ e ∈ s.seen T, u e * s.n T e) +
        s.r T T * (∑ e ∈ s.seen T, shift T I * s.n T e)) * logShift (shift T I) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
      exact sum_congr rfl fun e _ ↦ by ring
    _ ≤ _ := by
      have hh : (∑ e ∈ s.seen T, shift T I * s.n T e) ≤ 14 / 9 * I * s.count T := by
        refine (sum_le_sum fun e _ ↦ a.shift_n clean e).trans ?_
        rw [sum_const, nsmul_eq_mul, count, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (logShift_nn hc)
      exact add_le_add (mul_le_mul_of_nonneg_left (a.balance clean b le_rfl) hr.le)
        ((mul_le_mul_of_nonneg_left hh hr.le).trans
          (mul_le_mul_of_nonneg_right (s.r_final a.ht) (by positivity)))

/-- The stage penalty includes all centers, even at times when the corresponding label
is not drawn. A new discovery changes the weights of previously observed labels as well. -/
theorem penalty_bound (clean : s.Clean T I κ) (b : s.Balanced T u)
    (played : ∀ t < T, s.Balanced T (s.q t)) :
    (∑ t ∈ range T, ∑ e, s.penalty T I u t e) ≤
      penaltyBound T I κ (shift T I) (s.count T) := by
  have hc := shift_pos a.ht a.ip
  have hl := logShift_nn hc
  refine (restrict_sum (s := s) _ fun _ h _ he ↦ (a.penalty_miss h he u).le).trans ?_
  refine (sum_le_sum fun e he ↦ a.penalty_label he (b.box e)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul]
  have hh := mul_le_mul_of_nonneg_right (s.after_sum a.ht T)
    (show 0 ≤ (1 + shift T I) * logShift (shift T I) + 1 by positivity)
  refine (add_le_add hh (add_le_add (a.comparator_growth clean b)
    (a.centers clean played))).trans ?_
  unfold penaltyBound
  linarith only [a.r_budget, a.r_mass, mul_le_mul_of_nonneg_right a.r_mass hl]

end Valid
end Stage
end
end AdaptiveFTRL
