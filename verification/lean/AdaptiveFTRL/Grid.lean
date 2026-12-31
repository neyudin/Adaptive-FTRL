import AdaptiveFTRL.Offsets

/-!
# The event at first discovery

For each possible discovery episode and each estimator there is one finite grid. Each level
controls every eligible prefix of the suffix. The argument below upgrades these bounds to all
visited labels, even if the offsets rise and fall.
-/

namespace AdaptiveFTRL.Stage

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {E : Type} (s : Stage E) (T : ℕ) (I κ : ℝ)

def level (τ k : ℕ) := 2 * s.g T I κ (τ+1) (s.pick τ) / 2 ^ k

/-- A prefix whose level never exceeds twice the offset has no crossing. -/
def Grid : Prop :=
  ∀ (b : Bool) (τ : ℕ), τ < T → ∀ k < levels T, ∀ t < T, τ < t →
    (∀ j, τ < j → j ≤ t → s.level T I κ τ k ≤ 2 * s.g T I κ j (s.pick τ)) →
    s.level T I κ τ k * (∑ j ∈ Ico (τ+1) (t+1), s.err T I κ b j (s.pick τ)) < I

def allowance (e : E) := 2 * (1 + I) / κ * s.credit T e

def countBound (t : ℕ) (e : E) :=
  2 * s.reach t e + min (s.allowance T I κ e) (3 / 2 * T)

/-- Counts and loss excess at every prefix, including labels that have yet to appear. -/
structure Clean : Prop where
  counts : ∀ t ≤ T, ∀ e, s.n t e ≤ s.countBound T I κ t e
  cap : ∀ t ≤ T, ∀ e, s.n t e ≤ 7 / 2 * T
  excess : ∀ t < T, ∀ e ∈ s.seen (t+1),
    ∑ j ∈ range (t+1), (s.est T I κ j e - s.ell j e) ≤
      (1 + I) / κ * s.credit T e + I / κ * s.rn T t e

variable {s T I κ} {t u : ℕ} {e : E}

lemma dyadic {x y : ℝ} {m : ℕ} (hp : 0 < x) (hxy : x ≤ y) (h : y ≤ 2 ^ m * x) :
    ∃ k ≤ m, x < 2 * y / 2 ^ k ∧ 2 * y / 2 ^ k ≤ 2 * x := by
  have hex : ∃ k : ℕ, y ≤ 2 ^ k * x := ⟨m, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    cases he : Nat.find hex with
    | zero => simp only [pow_zero, mul_one]; linarith
    | succ k =>
      have hh := lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by omega))
      rw [pow_succ]
      linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith [Nat.find_spec hex]

namespace Valid
variable (a : s.Valid T I κ)
include a

lemma err_upper (h : t < T) (e : E) (b : Bool) :
    s.err T I κ b t e ≤ s.d T I κ t e := by
  cases b
  · rw [err_loss]
    exact (sub_le_self _ (a.hv _ h e).1).trans (a.est_bounds h e).2
  · rw [err_reach]
    exact sub_le_self _ (a.p_bounds h e).1

lemma prefix_first (h : t < T) (he : e ∈ s.seen (t+1)) (b : Bool) :
    ∑ j ∈ range (s.first e + 1), s.err T I κ b j e ≤ s.d T I κ (s.first e) e := by
  have hf : s.first e < T := (first_lt he).trans_le h
  refine le_trans (sum_le_sum fun j hj ↦ a.err_upper ((mem_range.mp hj).trans_le hf) e b) ?_
  rw [sum_range_succ, a.sum_d hf.le, a.zero_of_unseen hf.le (s.first_new e), zero_add]

lemma prefix_estimate (grid : s.Grid T I κ) (h : t < T) (he : e ∈ s.seen (t+1)) (b : Bool)
    (hn : s.n t e ≤ 7 / 2 * T) {B : ℝ} (hb : 0 ≤ B)
    (cap : ∀ j, s.first e < j → j ≤ t → 1 / s.g T I κ j e ≤ B) :
    ∑ j ∈ range (t+1), s.err T I κ b j e ≤ s.d T I κ (s.first e) e + I * B := by
  have hf : s.first e ≤ t := Nat.lt_succ_iff.mp (first_lt he)
  rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ hf)]
  refine add_le_add (a.prefix_first h he b) ?_
  have hi := a.ip
  rcases hf.eq_or_lt with hft | hft
  · rw [hft, Ico_self, sum_empty]
    positivity
  obtain ⟨j, hj, hmin⟩ := exists_min_image (Ico (s.first e + 1) (t+1))
    (fun i ↦ s.g T I κ i e) ⟨t, mem_Ico.mpr ⟨hft, by simp⟩⟩
  have hj₁ : s.first e < j := (mem_Ico.mp hj).1
  have hj₂ : j ≤ t := Nat.lt_succ_iff.mp (mem_Ico.mp hj).2
  have hmin' := hmin _ (mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ hft⟩)
  have hgp := a.g_pos (hj₂.trans h.le) e
  have hratio : s.g T I κ (s.first e + 1) e ≤ 2 ^ (levels T - 1) * s.g T I κ j e := by
    refine (a.g_ratio (hj₂.trans_lt h) hj₁ e).trans (mul_le_mul_of_nonneg_right ?_ hgp.le)
    exact (add_le_add_right ((a.n_mono h.le hj₂ e).trans hn) 1).trans (levels_cover T)
  obtain ⟨k, hk, ha₁, ha₂⟩ := dyadic hgp hmin' hratio
  have hlev : k < levels T := by unfold levels at *; omega
  have hτ := first_pick he
  have hg := grid b (s.first e) (hft.trans h) k hlev t h hft
  simp only [level, hτ] at hg
  have hc := hg fun i h₁ h₂ ↦ ha₂.trans
    (mul_le_mul_of_nonneg_left (hmin i (mem_Ico.mpr ⟨h₁, Nat.lt_succ_of_le h₂⟩)) (by norm_num))
  rw [mul_comm] at hc
  refine ((lt_div_iff₀ (hgp.trans ha₁)).mpr hc).le.trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    ((one_div_le_one_div_of_le hgp ha₁.le).trans (cap j hj₁ hj₂)) hi.le

lemma allowance_nn (e : E) : 0 ≤ s.allowance T I κ e := by
  have := a.hk
  have := a.ip
  have := s.r_pos a.ht (s.first e)
  unfold allowance credit
  positivity

lemma countBound_bounds (h : t ≤ T) (e : E) :
    0 ≤ s.countBound T I κ t e ∧ s.countBound T I κ t e ≤ 7 / 2 * T := by
  obtain ⟨hl, hu⟩ := a.reach_bounds h e
  have hv := a.allowance_nn e
  have ht : (t : ℝ) ≤ T := by exact_mod_cast h
  unfold countBound
  exact ⟨by positivity, by linarith [min_le_right (s.allowance T I κ e) (3 / 2 * T)]⟩

lemma count_step_bound (grid : s.Grid T I κ) (h : t < T) (he : e ∈ s.seen (t+1))
    (hn : s.n t e ≤ 7 / 2 * T) : s.n (t+1) e ≤ s.countBound T I κ (t+1) e := by
  have hi := a.ip
  have hk := a.hk
  have hc := (a.first_bound h he)
  have hr := s.r_pos a.ht (s.first e)
  have hn' := a.nn h e
  have hw : 0 ≤ s.credit T e := (one_div_pos.mpr hr).le
  have ha : 0 ≤ s.after T e := (one_div_pos.mpr (s.r_pos a.ht _)).le
  have hex := a.prefix_estimate grid h he true hn
    (B := min (s.after T e / κ) (T / (1 + ((s.rank e : ℝ) + 1)) / (2 * I)) +
      s.n (t+1) e / (2 * I)) (by positivity) (by
      intro j hj hu
      refine (a.inv_g_split (hu.trans h.le) e).trans (add_le_add ?_ ?_)
      · apply min_le_min
        · exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (s.r_pos a.ht _)
            (s.r_mono T hj)) hk.le
        · rw [r_inv_sq, ← Nat.cast_add_one, ← count_first he]
          gcongr
          exact s.count_mono hj
      · exact div_le_div_of_nonneg_right (a.n_mono h (hu.trans (Nat.le_succ t)) e) (by positivity))
  rw [a.sum_err h] at hex
  have hdivide : I * (s.n (t+1) e / (2 * I)) = s.n (t+1) e / 2 := by field_simp
  rw [mul_add, hdivide] at hex
  rw [countBound, ← sub_le_iff_le_add', le_min_iff]
  constructor
  · have h1 := hc.trans (min_le_left ..)
    have h2 := mul_le_mul_of_nonneg_left
      ((min_le_left _ (T / (1 + ((s.rank e : ℝ) + 1)) / (2 * I))).trans
        (div_le_div_of_nonneg_right (s.after_le a.ht e) hk.le)) hi.le
    have heq : s.allowance T I κ e = 2 * (s.credit T e / κ + I * (s.credit T e / κ)) := by
      unfold allowance
      ring
    linarith only [hex, h1, h2, heq]
  · have h1 := hc.trans (min_le_right ..)
    have h2 := mul_le_mul_of_nonneg_left
      (min_le_right (s.after T e / κ) (T / (1 + ((s.rank e : ℝ) + 1)) / (2 * I))) hi.le
    have h3 : T / (1 + (s.rank e : ℝ)) / (2 * I) ≤ T / (6 : ℝ) :=
      div_le_div₀ (by positivity) (div_le_self (by positivity) (by simp))
        (by norm_num) (by linarith [a.hi])
    have h4 : I * (T / (1 + ((s.rank e : ℝ) + 1)) / (2 * I)) ≤ T / (4 : ℝ) := by
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) (s.rank e), Nat.cast_nonneg (α := ℝ) T]
    linarith only [hex, h1, h2, h3, h4, Nat.cast_nonneg (α := ℝ) T]

lemma count_control (grid : s.Grid T I κ) (h : t ≤ T) (e : E) :
    s.n t e ≤ s.countBound T I κ t e := by
  induction t with
  | zero =>
    rw [a.init]
    exact (a.countBound_bounds h e).1
  | succ t ih =>
    by_cases he : e ∈ s.seen (t+1)
    · exact a.count_step_bound grid h he ((ih (by omega)).trans (a.countBound_bounds (by omega) e).2)
    · rw [a.zero_of_unseen h he]
      exact (a.countBound_bounds h e).1

/-- Lemma on concentration after discovery. The grid is used first for reach counts.
Only the resulting prefix count bound is needed for the loss estimate. -/
theorem clean (grid : s.Grid T I κ) : s.Clean T I κ := by
  have cap : ∀ t ≤ T, ∀ e, s.n t e ≤ 7 / 2 * T :=
    fun _ ht e ↦ (a.count_control grid ht e).trans (a.countBound_bounds ht e).2
  refine ⟨fun _ ht e ↦ a.count_control grid ht e, cap, ?_⟩
  intro t h e he
  have hi := a.ip
  have hk := a.hk
  have hcr : 0 ≤ s.credit T e := (one_div_pos.mpr (s.r_pos a.ht _)).le
  have hrn : 0 ≤ s.rn T t e := mul_nonneg (s.r_pos a.ht t).le (a.nn h.le e)
  have hp := a.prefix_estimate grid h he false (cap _ h.le e)
    (B := (s.credit T e + s.rn T t e) / κ) (by positivity) (by
      intro j hj hu
      exact (a.inv_g_le (hu.trans h.le) e).trans (div_le_div_of_nonneg_right
        (add_le_add (one_div_le_one_div_of_le (s.r_pos a.ht _) (s.r_mono T hj.le))
          (a.rn_mono h.le hu e)) hk.le))
  simp_rw [err_loss] at hp
  have hd := (a.first_bound h he).trans (min_le_left ..)
  refine hp.trans ((add_le_add_left hd _).trans ?_)
  exact le_of_eq (by ring)

end Valid
end
end AdaptiveFTRL.Stage
