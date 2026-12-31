import AdaptiveFTRL.Schedule

/-!
# A single stage of the adaptive update

A label records one observed action at this stage. It can also stand for a group of forced
descendants. The only numerical state in the reach update is the cumulative estimated reach.
True reaches and losses are used for analysis and need not be available to the player.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

structure Stage (E : Type) where
  pick : ℕ → E
  q : ℕ → E → ℝ
  p : ℕ → E → ℝ
  ell : ℕ → E → ℝ
  z : ℕ → ℝ
  n : ℕ → E → ℝ

namespace Stage
variable {E : Type} (s : Stage E) (T : ℕ) (I κ : ℝ)

def seen (t : ℕ) := (range t).image s.pick

def count (t : ℕ) := (s.seen t).card

def first (e : E) := sInf {t | s.pick t = e}

/-- The paper's rank is one plus this index. Only values on the sampled set matter. -/
def rank (e : E) := s.count (s.first e)

def r (t : ℕ) := scale T (s.count t)

def credit (e : E) := 1 / s.r T (s.first e)

def rn (t : ℕ) (e : E) := s.r T t * s.n t e

def invRate (t : ℕ) (e : E) := inverseRate (s.r T t) (s.n t e)

def g (t : ℕ) (e : E) := offset I κ (s.r T t) (s.n t e)

def d (t : ℕ) (e : E) := if s.pick t = e then 1 / (s.q t e + s.g T I κ t e) else 0

def est (t : ℕ) (e : E) := s.z t * s.d T I κ t e

def wt (t : ℕ) (e : E) := weight (s.r T t) (s.n t e)

def reach (t : ℕ) (e : E) := ∑ i ∈ range t, s.p i e

/-- The two estimators share the same denominator. -/
def signal (b : Bool) (t : ℕ) (e : E) :=
  if s.pick t = e then if b then (1 : ℝ) else s.z t else 0

def truth (b : Bool) (t : ℕ) (e : E) := if b then s.p t e else s.ell t e

def err (b : Bool) (t : ℕ) (e : E) :=
  s.signal b t e / (s.q t e + s.g T I κ t e) - s.truth b t e

/-- Assumptions on a realized path. The probability model is separate. -/
structure Valid : Prop where
  ht : 0 < T
  hi : 3 ≤ I
  hk : 0 < κ
  hq : ∀ t < T, ∀ e, s.q t e ∈ Set.Icc (0 : ℝ) 1
  hz : ∀ t < T, s.z t ∈ Set.Icc (0 : ℝ) 1
  hv : ∀ t < T, ∀ e, 0 ≤ s.ell t e ∧ s.ell t e ≤ s.p t e ∧ s.p t e ≤ 1
  init : ∀ e, s.n 0 e = 0
  step : ∀ t < T, ∀ e, s.n (t + 1) e = s.n t e + s.d T I κ t e

variable {s T I κ} {t u : ℕ} {e : E}

@[simp] lemma seen_zero (s : Stage E) : s.seen 0 = ∅ := by simp [seen]

@[simp] lemma seen_succ (s : Stage E) (t : ℕ) :
    s.seen (t + 1) = insert (s.pick t) (s.seen t) := by
  rw [seen, range_add_one, image_insert, seen]

lemma seen_mono (s : Stage E) : Monotone s.seen :=
  fun _ _ h ↦ image_mono s.pick (range_mono h)

lemma count_mono (s : Stage E) : Monotone s.count :=
  fun _ _ h ↦ card_le_card (s.seen_mono h)

lemma count_step (s : Stage E) (t : ℕ) : s.count (t + 1) ≤ s.count t + 1 := by
  rw [count, count, seen_succ]
  exact card_insert_le ..

lemma count_le (s : Stage E) (t : ℕ) : s.count t ≤ t := by
  unfold count seen
  exact card_image_le.trans (card_range t).le

lemma count_pos (s : Stage E) (ht : 0 < t) : 0 < s.count t :=
  card_pos.mpr ⟨s.pick 0, mem_image.mpr ⟨0, mem_range.mpr ht, rfl⟩⟩

lemma first_lt (h : e ∈ s.seen t) : s.first e < t := by
  obtain ⟨j, hj, he⟩ := mem_image.mp h
  exact lt_of_le_of_lt (Nat.sInf_le (s := {i | s.pick i = e}) he) (mem_range.mp hj)

lemma first_pick (h : e ∈ s.seen t) : s.pick (s.first e) = e := by
  obtain ⟨j, _, he⟩ := mem_image.mp h
  exact Nat.sInf_mem (s := {i | s.pick i = e}) ⟨j, he⟩

lemma first_new (s : Stage E) (e : E) : e ∉ s.seen (s.first e) :=
  fun h ↦ lt_irrefl _ (first_lt h)

lemma first_eq (h : s.pick t ∉ s.seen t) : s.first (s.pick t) = t := by
  have hm : s.pick t ∈ s.seen (t+1) := by simp
  refine le_antisymm (Nat.lt_succ_iff.mp (first_lt hm)) (le_of_not_gt fun hlt ↦ h ?_)
  exact mem_image.mpr ⟨_, mem_range.mpr hlt, first_pick hm⟩

lemma rank_lt_count (h : e ∈ s.seen t) : s.rank e < s.count t := by
  have h1 : s.count (s.first e + 1) = s.rank e + 1 := by
    rw [count, seen_succ, first_pick h, card_insert_of_notMem (s.first_new e)]
    rfl
  apply Nat.succ_le_iff.mp
  rw [← Nat.add_one, ← h1]
  exact s.count_mono (Nat.succ_le_of_lt (first_lt h))

lemma image_rank (s : Stage E) (t : ℕ) : (s.seen t).image s.rank = range (s.count t) := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    by_cases h : s.pick t ∈ s.seen t
    · simp only [count, seen_succ, insert_eq_of_mem h]
      exact ih
    · have eq : s.rank (s.pick t) = s.count t := congrArg s.count (first_eq h)
      have hstep : s.count (t+1) = s.count t + 1 := by
        rw [count, seen_succ, card_insert_of_notMem h, count]
      rw [seen_succ, image_insert, ih, eq, hstep, range_add_one]

lemma rank_injOn (s : Stage E) (t : ℕ) : Set.InjOn s.rank ↑(s.seen t) := by
  apply card_image_iff.mp
  rw [image_rank, card_range]
  rfl

lemma credit_eq (s : Stage E) (T : ℕ) (e : E) :
    s.credit T e = √(T : ℝ) * (1 / √((s.rank e : ℝ) + 1)) := by
  rw [credit, r, scale, sqrt_div (by positivity), one_div, inv_div, rank, add_comm, div_eq_mul_inv,
    one_div]

lemma credit_sum (s : Stage E) (T t : ℕ) :
    ∑ e ∈ s.seen t, s.credit T e ≤ 2 * √((T : ℝ) * s.count t) := by
  simp_rw [credit_eq]
  rw [← mul_sum, ← sum_image (f := fun i : ℕ ↦ 1 / √((i : ℝ) + 1)) (s.rank_injOn t),
    image_rank, sqrt_mul (by positivity)]
  have h := Foundations.Stability.result (s.count t)
  push_cast at h
  linarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg (T : ℝ))]

lemma r_pos (s : Stage E) (ht : 0 < T) (t : ℕ) : 0 < s.r T t := by
  unfold r scale
  positivity

lemma r_sq (s : Stage E) (T t : ℕ) : (s.r T t) ^ 2 = (1 + (s.count t : ℝ)) / T :=
  sq_sqrt (by positivity)

lemma r_mono (s : Stage E) (T : ℕ) : Monotone (s.r T) := by
  intro i j h
  unfold r scale
  gcongr
  exact s.count_mono h

lemma r_ge (s : Stage E) (T t : ℕ) : 1 / √(T : ℝ) ≤ s.r T t := by
  have h := s.r_mono T (Nat.zero_le t)
  simpa [r, scale, count, sqrt_div] using h

lemma r_le_one (s : Stage E) (h : t < T) : s.r T t ≤ 1 := by
  have hc : 1 + (s.count t : ℝ) ≤ T := by
    exact_mod_cast (show 1 + s.count t ≤ T by have := s.count_le t; omega)
  have ht : 0 < T := Nat.zero_lt_of_lt h
  exact sqrt_le_one.mpr ((div_le_iff₀ (by positivity : (0 : ℝ) < T)).mpr (by linarith))

lemma r_step (s : Stage E) (T t : ℕ) : s.r T (t + 1) ≤ √2 * s.r T t := by
  unfold r scale
  rw [← sqrt_mul (by norm_num), ← mul_div_assoc]
  apply sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  have c : (s.count (t + 1) : ℝ) ≤ s.count t + 1 := by exact_mod_cast s.count_step t
  linarith [Nat.cast_nonneg (α := ℝ) (s.count t)]

lemma r_final (s : Stage E) (ht : 0 < T) : s.r T T ≤ √2 := by
  have hc : (s.count T : ℝ) ≤ T := by exact_mod_cast s.count_le T
  have ho : (1 : ℝ) ≤ T := by exact_mod_cast ht
  exact sqrt_le_sqrt ((div_le_iff₀ (by positivity : (0 : ℝ) < T)).mpr (by linarith))

/-- Reciprocal scale immediately after discovery. -/
def after (s : Stage E) (T : ℕ) (e : E) := 1 / s.r T (s.first e + 1)

lemma count_first (h : e ∈ s.seen t) : s.count (s.first e + 1) = s.rank e + 1 := by
  rw [count, seen_succ, first_pick h, card_insert_of_notMem (s.first_new e)]
  rfl

lemma after_eq (T : ℕ) (h : e ∈ s.seen t) :
    s.after T e = √(T : ℝ) * (1 / √((s.rank e : ℝ) + 1 + 1)) := by
  rw [after, r, scale, count_first h, sqrt_div (by positivity), one_div, inv_div,
    Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ), div_eq_mul_inv, one_div]

lemma after_le (s : Stage E) (ht : 0 < T) (e : E) : s.after T e ≤ s.credit T e :=
  one_div_le_one_div_of_le (s.r_pos ht _) (s.r_mono T (Nat.le_succ _))

lemma after_sum (s : Stage E) (ht : 0 < T) (t : ℕ) :
    ∑ e ∈ s.seen t, s.after T e ≤ 2 * √((T : ℝ) * s.count t) :=
  le_trans (sum_le_sum fun e _ ↦ s.after_le ht e) (s.credit_sum T t)

lemma err_reach (s : Stage E) (T : ℕ) (I κ : ℝ) (t : ℕ) (e : E) :
    s.err T I κ true t e = s.d T I κ t e - s.p t e := by
  simp [err, d, signal, truth, ite_div]

lemma err_loss (s : Stage E) (T : ℕ) (I κ : ℝ) (t : ℕ) (e : E) :
    s.err T I κ false t e = s.est T I κ t e - s.ell t e := by
  by_cases h : s.pick t = e <;> simp [err, est, d, signal, truth, h, div_eq_mul_inv]

namespace Valid
variable (a : s.Valid T I κ)
include a

lemma ip : 0 < I := by linarith [a.hi]

lemma state (h : t ≤ T) (e : E) :
    0 ≤ s.n t e ∧ (0 < s.n t e ↔ e ∈ s.seen t) := by
  induction t with
  | zero => simp [a.init]
  | succ t ih =>
    obtain ⟨hn, hh⟩ := ih (by omega)
    rw [a.step t h e, seen_succ, mem_insert, d]
    have hq := (a.hq t h e).1
    have hg : 0 < s.g T I κ t e := offset_pos a.ip a.hk (s.r_pos a.ht _) hn
    by_cases he : s.pick t = e
    · rw [if_pos he, iff_true_intro he.symm, true_or, iff_true]
      have : 0 < s.n t e + 1 / (s.q t e + s.g T I κ t e) := by positivity
      exact ⟨this.le, this⟩
    · simp [he, Ne.symm he, hn, hh]

lemma nn (h : t ≤ T) (e : E) : 0 ≤ s.n t e := (a.state h e).1

lemma zero_of_unseen (h : t ≤ T) (he : e ∉ s.seen t) : s.n t e = 0 :=
  le_antisymm (le_of_not_gt (fun hpos ↦ he ((a.state h e).2.mp hpos))) (a.nn h e)

lemma g_pos (h : t ≤ T) (e : E) : 0 < s.g T I κ t e :=
  offset_pos a.ip a.hk (s.r_pos a.ht _) (a.nn h e)

lemma inv_pos (h : t ≤ T) (e : E) : 0 < s.invRate T t e :=
  inverseRate_pos (s.r_pos a.ht _) (a.nn h e)

lemma den_pos (h : t < T) (e : E) : 0 < s.q t e + s.g T I κ t e :=
  add_pos_of_nonneg_of_pos (a.hq _ h e).1 (a.g_pos h.le e)

lemma sampled_iff (h : t < T) (e : E) : 0 < s.d T I κ t e ↔ s.pick t = e := by
  unfold d
  split_ifs with he
  · exact iff_of_true (one_div_pos.mpr (a.den_pos h e)) he
  · simp [he]

lemma d_bounds (h : t < T) (e : E) : 0 ≤ s.d T I κ t e ∧ s.d T I κ t e ≤ 1 / s.g T I κ t e := by
  have hg := a.g_pos h.le e
  unfold d
  split
  · exact ⟨(one_div_pos.mpr (a.den_pos h e)).le,
      one_div_le_one_div_of_le hg (le_add_of_nonneg_left (a.hq _ h e).1)⟩
  · exact ⟨le_rfl, by positivity⟩

lemma est_bounds (h : t < T) (e : E) :
    0 ≤ s.est T I κ t e ∧ s.est T I κ t e ≤ s.d T I κ t e :=
  ⟨mul_nonneg (a.hz _ h).1 (a.d_bounds h e).1,
   mul_le_of_le_one_left (a.d_bounds h e).1 (a.hz _ h).2⟩

lemma wt_zero (e : E) : s.wt T 0 e = 0 := by simp [wt, weight, a.init]

lemma wt_nn (h : t ≤ T) (e : E) : 0 ≤ s.wt T t e := by
  unfold wt weight
  exact ite_nonneg (a.inv_pos h e).le le_rfl

lemma wt_eq (h : t < T) (he : s.pick t = e) : s.wt T (t+1) e = s.invRate T (t+1) e := by
  have hp := (a.state h e).2.mpr (by simp [he])
  exact if_pos hp

lemma wt_pos (h : t < T) (he : 0 < s.est T I κ t e) : 0 < s.wt T (t+1) e := by
  rw [a.wt_eq h ((a.sampled_iff h e).mp (he.trans_le (a.est_bounds h e).2))]
  exact a.inv_pos h e

lemma n_mono (hu : u ≤ T) (htu : t ≤ u) (e : E) : s.n t e ≤ s.n u e := by
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    rw [a.step u hu e]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (a.d_bounds hu e).1)

lemma rn_mono (hu : u ≤ T) (htu : t ≤ u) (e : E) : s.rn T t e ≤ s.rn T u e :=
  mul_le_mul (s.r_mono T htu) (a.n_mono hu htu e) (a.nn (htu.trans hu) e)
    (s.r_pos a.ht _).le

lemma p_bounds (h : t < T) (e : E) : s.p t e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(a.hv _ h e).1.trans (a.hv _ h e).2.1, (a.hv _ h e).2.2⟩

lemma reach_bounds (h : t ≤ T) (e : E) : s.reach t e ∈ Set.Icc (0 : ℝ) t := by
  refine ⟨sum_nonneg fun j hj ↦ (a.p_bounds ((mem_range.mp hj).trans_le h) e).1, ?_⟩
  calc
    _ ≤ ∑ _i ∈ range t, (1 : ℝ) :=
      sum_le_sum fun j hj ↦ (a.p_bounds ((mem_range.mp hj).trans_le h) e).2
    _ = _ := by simp

lemma sum_d (h : t ≤ T) (e : E) : ∑ j ∈ range t, s.d T I κ j e = s.n t e := by
  induction t with
  | zero => simp [a.init]
  | succ t ih => rw [sum_range_succ, ih (by omega), a.step t h e]

lemma sum_err (h : t ≤ T) (e : E) :
    ∑ j ∈ range t, s.err T I κ true j e = s.n t e - s.reach t e := by
  simp_rw [err_reach]
  rw [sum_sub_distrib, a.sum_d h, reach]

lemma signal_bounds (h : t < T) (b : Bool) (e : E) :
    s.signal b t e ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ s.truth b t e := by
  have hz := a.hz _ h
  have hp := (a.p_bounds h e).1
  have hl := (a.hv _ h e).1
  unfold signal truth
  split_ifs <;> simp [hz, hp, hl]

end Valid
end Stage
end
end AdaptiveFTRL
