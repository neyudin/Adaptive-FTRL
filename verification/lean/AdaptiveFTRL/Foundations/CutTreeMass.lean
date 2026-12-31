import Mathlib

namespace AdaptiveFTRL.Foundations.CutTreeMass
set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset
open scoped Classical

/- The compact flow representation of the Bernoulli trees. The sum of
   all realization masses at every depth equals the root mass. This
   includes levels with no choices and the terminal level. -/
theorem result (H : ℕ) (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1) :
    let parent := fun i t r => if r < a i t then r else 0
    let menu := fun l t r => (range (a l (t+1))).filter fun u => parent l t u = r
    let Q := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
      (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
      ∀ t < H, ∀ r < a l t, ∑ u ∈ menu l t r, x (t+1) u = x t r}
    (∀ i, ∀ x ∈ Q i, ∀ h ≤ H, ∑ r ∈ range (a i h), x h r = 1) ∧
    (∀ k : ℕ, ∀ x : ℕ → ℝ, (∑ r ∈ range k, x r) = ∑ r : Fin k, x r.val) := by
  intro parent menu Q
  refine ⟨?_,fun k x => (Fin.sum_univ_eq_sum_range x k).symm⟩
  intro i x hx h hh
  induction h with
  | zero => simp [root,hx.1]
  | succ h ih =>
    have prior := ih (by omega)
    have pos : 0 < a i h := by
      by_contra hn
      have empty := Nat.eq_zero_of_not_pos hn
      simp [empty] at prior
    have maps : ∀ u ∈ range (a i (h+1)), parent i h u ∈ range (a i h) := by
      intro u _
      apply mem_range.mpr
      unfold parent
      split <;> assumption
    rw [← sum_fiberwise_of_maps_to maps (x (h+1))]
    refine Eq.trans (sum_congr rfl ?_) prior
    intro r hr
    exact hx.2.2 h hh r (mem_range.mp hr)

end AdaptiveFTRL.Foundations.CutTreeMass
