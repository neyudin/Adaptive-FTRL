import AdaptiveFTRL.CapMinimax

/-!
# The large-budget row of Table 1

Here C is the sum of the two action caps, including the H required moves
of each player. The small-accuracy hypothesis uses the entire horizon
because the maximal excess is at least H.
-/

namespace AdaptiveFTRL.Learning
open Finset Real
noncomputable section
set_option autoImplicit false

variable {H C T : ℕ} {pool : Bool} {ε δ : ℝ} {E : Bool → ℕ}

lemma large_budget (sum : H + E false + (H + E true) = C) (large : 4*H ≤ C) :
    H ≤ excessMax E ∧ C ≤ 4*excessMax E ∧ window H E = H ∧
      H*C ≤ 4*capacity H E := by
  have h : H ≤ excessMax E := by unfold excessMax; omega
  have hc : C ≤ 4 * excessMax E := by unfold excessMax; omega
  refine ⟨h,hc,min_eq_left h,?_⟩
  have hd : excessMax E * H ≤ capacity H E := by
    rw [capacity, Fintype.sum_bool]
    unfold excessMax at h ⊢
    rcases le_total (E false) (E true) with ht|hf
    · rw [max_eq_right ht] at h ⊢
      rw [min_eq_right h]
      exact Nat.le_add_right _ _
    · rw [max_eq_left hf] at h ⊢
      rw [min_eq_right h]
      exact Nat.le_add_left _ _
  calc
    H*C ≤ H * (4 * excessMax E) := Nat.mul_le_mul_left _ hc
    _ = 4 * (excessMax E * H) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hd

theorem FullOK.large_lower (ok : FullOK H false pool (caps E) ε δ T)
    (sum : H + E false + (H + E true) = C) (large : 4*H ≤ C)
    (hh : 0 < H) (he : 0 < ε) (he' : ε ≤ H/16) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    (H : ℝ) * C / (2048 * ε^2) * log (1/(4*δ)) ≤ T := by
  obtain ⟨hp, _, hw, lower⟩ := large_budget sum large
  have l := (ok.total_lower hh (hh.trans_le hp) he hd hd').2.2.1
  rw [hw] at l
  refine le_trans ?_ (l he')
  have hn : 0 ≤ log (1/(4*δ)) :=
    log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
  apply mul_le_mul_of_nonneg_right _ hn
  rw [← capacity_eq]
  have bound : (H:ℝ)*C ≤ 4*(capacity H E:ℝ) := by exact_mod_cast lower
  field_simp
  linarith

end
end AdaptiveFTRL.Learning
