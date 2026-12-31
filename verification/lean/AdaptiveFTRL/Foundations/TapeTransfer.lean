import Mathlib

namespace AdaptiveFTRL.Foundations.TapeTransfer
set_option autoImplicit false
open Finset
open scoped Classical

/- A change of policy on histories outside the initial support cannot
   introduce mass on new tapes when the laws agree on the support. -/
theorem result {W : Type} [Fintype W] (p q : W → ℝ) (bad bad' : W → Prop)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (sp : ∑ w, p w = 1) (sq : ∑ w, q w = 1)
    (wt : ∀ w, 0 < p w → q w = p w)
    (same : ∀ w, 0 < p w → (bad' w ↔ bad w)) :
    q = p ∧ (∑ w, if bad' w then q w else 0) = ∑ w, if bad w then p w else 0 := by
  have le (w) : p w ≤ q w := by
    rcases (hp w).eq_or_lt with h|h
    · exact h ▸ hq w
    · exact (wt w h).symm.le
  have eq : q = p := by
    funext w
    by_contra ne
    have lt := lt_of_le_of_ne (le w) (Ne.symm ne)
    have h := sum_lt_sum (s := univ) (fun u _ => le u) ⟨w,mem_univ w,lt⟩
    exact (ne_of_lt h) (sp.trans sq.symm)
  refine ⟨eq,?_⟩
  rw [eq]
  apply sum_congr rfl
  intro w _
  rcases (hp w).eq_or_lt with h|h
  · simp [← h]
  · rw [same w h]

end AdaptiveFTRL.Foundations.TapeTransfer
