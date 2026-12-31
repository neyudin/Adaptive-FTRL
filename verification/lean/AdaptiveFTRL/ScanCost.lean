import AdaptiveFTRL.MenuForest

/-!
# Menu scans in one solver iteration

A forward or backward pass touches every parent link once. On a menu of size k
there are at most k clipping rounds, each using a bounded number of scans of at
most k entries. The bounds count visits, independently of a hardware cost model.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X D : Type} [Fintype X] [Fintype D] (f : Forest X D)

def width := univ.sup fun x ↦ (f.menu x).card
def squareSum := ∑ x, (f.menu x).card^2

lemma width_upper (x : X) : (f.menu x).card ≤ f.width :=
  le_sup (f := fun x ↦ (f.menu x).card) (mem_univ _)

theorem linear_work : Fintype.card X + Fintype.card D +
    ∑ i, (f.children i).card ≤ 3 * Fintype.card D := by
  have := f.child_total
  have := f.sets_le
  omega

theorem square_work : Fintype.card D ≤ f.squareSum ∧
    f.squareSum ≤ f.width * Fintype.card D := by
  constructor
  · rw [← f.menu_total]
    exact sum_le_sum fun i _ ↦ Nat.le_self_pow (by decide) _
  rw [← f.menu_total,mul_sum]
  exact sum_le_sum fun i _ ↦ by
    rw [sq]
    exact Nat.mul_le_mul_right _ (f.width_upper _)

theorem visits (rounds : X → ℕ) (limit : ∀ x, rounds x ≤ (f.menu x).card) :
    ∑ x, rounds x * (f.menu x).card ≤ f.squareSum :=
  sum_le_sum fun i _ ↦ by rw [sq]; exact Nat.mul_le_mul_right _ (limit _)

theorem iteration_cost (up down : X → ℕ) (hu : ∀ x, up x ≤ (f.menu x).card)
    (hd : ∀ x, down x ≤ (f.menu x).card) :
    let links := Fintype.card X + Fintype.card D + ∑ i, (f.children i).card
    let scans := fun r : X → ℕ ↦ ∑ x, r x * (f.menu x).card
    links + scans up + scans down ≤ 5*f.squareSum ∧
    links + scans up + scans down ≤ (3+2*f.width)*Fintype.card D := by
  intro links scans
  have p := f.square_work
  have a : links ≤ 3 * Fintype.card D := f.linear_work
  have b : scans up ≤ f.squareSum := f.visits up hu
  have c : scans down ≤ f.squareSum := f.visits down hd
  constructor <;> nlinarith

end
end AdaptiveFTRL.Solver.Forest
