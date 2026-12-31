import AdaptiveFTRL.Widths
import AdaptiveFTRL.Foundations.ScoreCuts

/-!
# Depth profiles and the harmonic factor

Stages start at zero, so a decision at stage `j` can affect `H - j.val` payoffs. The
quantities `phi` and `envelope` correspond to the episode and regret criteria, respectively.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev DepthProfile (H : ℕ) := Bool → Fin H → ℕ

def harmonicSum (H : ℕ) : ℝ := ∑ j ∈ range H, 1 / ((j : ℝ)+1)

variable {H T n : ℕ}

def remaining (j : Fin H) : ℕ := H - j.val

lemma remaining_pos (j : Fin H) : 0 < (remaining j : ℝ) := by
  exact_mod_cast Nat.sub_pos_of_lt j.isLt

lemma harmonic_reverse (H : ℕ) : ∑ j : Fin H, 1 / (remaining j : ℝ) = harmonicSum H := by
  rw [harmonicSum, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  have hh : remaining j = j.rev.val + 1 := by rw [remaining, Fin.val_rev]; omega
  simp [hh]

lemma sum_harmonic {f : Fin n → Fin H} (inj : Function.Injective f) (x : Fin n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, remaining (f i) * x i ≤ c) :
    ∑ i, x i ≤ harmonicSum H * c := by
  calc
    _ ≤ ∑ i, 1 / (remaining (f i) : ℝ) * c := by
      apply sum_le_sum
      intro i _
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (remaining_pos _), mul_comm]
      exact h i
    _ = (∑ j ∈ univ.image f, 1 / (remaining j : ℝ)) * c := by
      rw [sum_image inj.injOn, sum_mul]
    _ ≤ _ := by
      rw [← harmonic_reverse]
      exact mul_le_mul_of_nonneg_right (sum_le_univ_sum_of_nonneg fun _ ↦ by positivity) hc

namespace DepthProfile
variable (u : DepthProfile H)

def effective (i : Bool) (j : Fin H) :=
  (Ici j).inf' ⟨j, mem_Ici.mpr le_rfl⟩ (u i)

lemma effective_le (i : Bool) (j : Fin H) : u.effective i j ≤ u i j :=
  inf'_le (u i) (mem_Ici.mpr le_rfl)

lemma effective_mono (i : Bool) : Monotone (u.effective i) := by
  intro j k hjk
  exact le_inf' _ _ fun r hr ↦ inf'_le _ (mem_Ici.mpr (hjk.trans (mem_Ici.mp hr)))

theorem effective_iff (v : DepthProfile H) (hv : ∀ i, Monotone (v i)) :
    (∀ i j, v i j ≤ u i j) ↔ (∀ i j, v i j ≤ u.effective i j) :=
  ⟨fun h i j ↦ le_inf' (s := Ici j) _ _ fun k hk ↦ (hv i (mem_Ici.mp hk)).trans (h i k),
    fun h i j ↦ (h i j).trans (u.effective_le i j)⟩

def phi := univ.sup fun p : Bool × Fin H ↦ (u p.1 p.2 - 1) * (remaining p.2)^2

lemma phi_bound (i : Bool) (j : Fin H) : (u i j - 1) * (remaining j)^2 ≤ u.phi :=
  le_sup (f := fun p : Bool × Fin H ↦ (u p.1 p.2 - 1) * (remaining p.2)^2) (mem_univ (i,j))

lemma phi_zero (hu : ∀ i j, 1 ≤ u i j) : u.phi = 0 ↔ ∀ i j, u i j = 1 := by
  constructor
  · intro h i j
    have bound := u.phi_bound i j
    rw [h, Nat.le_zero, mul_eq_zero] at bound
    rcases bound with ha | ha
    · have := hu i j
      omega
    · exact (pow_ne_zero 2 (Nat.sub_pos_of_lt j.isLt).ne' ha).elim
  · intro h
    simp [phi, h]

lemma local_bound (i : Bool) (j : Fin H) (h : 2 ≤ u i j) {v : ℕ} (hv : v ≤ u i j) :
    (remaining j : ℝ) * √(v : ℝ) ≤ √(2 * (u.phi : ℝ)) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), mul_comm]
  have hh : v * (remaining j)^2 ≤ 2 * u.phi := by
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (u.phi_bound i j))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast hh

def term (T : ℕ) (i : Bool) (j : Fin H) : ℝ :=
  if 2 ≤ u i j then remaining j * min (T : ℝ) (√((u i j : ℝ) * T)) else 0

def envelope (T : ℕ) (i : Bool) :=
  (insert 0 (univ.image (u.term T i))).sup' (insert_nonempty _ _) id

lemma envelope_nn (T : ℕ) (i : Bool) : 0 ≤ u.envelope T i :=
  le_sup' id (mem_insert_self _ _)

lemma envelope_bound (i : Bool) (j : Fin H) (h : 2 ≤ u i j) {v : ℕ} (hv : v ≤ u i j)
    (ht : v ≤ T) : (remaining j : ℝ) * √((T : ℝ) * v) ≤ u.envelope T i := by
  have hh : u.term T i j ≤ u.envelope T i :=
    le_sup' id (show u.term T i j ∈ insert 0 (univ.image (u.term T i)) from
      mem_insert_of_mem (mem_image_of_mem (u.term T i) (mem_univ j)))
  refine le_trans ?_ hh
  rw [term, if_pos h]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
  · rw [sqrt_le_iff, sq]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)⟩
  · rw [mul_comm]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (by positivity))

end DepthProfile
end
end AdaptiveFTRL
