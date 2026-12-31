import AdaptiveFTRL.Newton

/-!
# Value of a quadratic subtree

Fix the change in the incoming mass of one information set. Only its descendants
constrain the remaining variables in this subproblem. We compute the value including
its constant term, and construct a single assignment attaining it on the whole subtree.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {X D : Type} [Fintype X] [Fintype D] (f : Forest X D)
variable (g h d : D → ℝ)

def subtreeFlow := f.post (fun _ : ℝ ↦ True)
  (fun x a m ↦ (∑ e ∈ f.menu x, d e) = m ∧
    ∀ e ∈ f.menu x, ∀ y ∈ f.children e, a y (d e))

lemma subtree_flow (x : X) (m : ℝ) :
    f.subtreeFlow d x m ↔ (∑ e ∈ f.menu x, d e) = m ∧
      ∀ e ∈ f.menu x, ∀ y ∈ f.children e, f.subtreeFlow d y (d e) := by
  unfold subtreeFlow
  rw [f.post_eq]
  intro z a b rel
  funext v
  exact propext (and_congr Iff.rfl
    ⟨fun p e he y hy ↦ (rel e he y hy) ▸ p e he y hy,
     fun p e he y hy ↦ (rel e he y hy).symm ▸ p e he y hy⟩)

def subtreeSum (q : X → ℝ) := f.post 0 (fun x a ↦ q x + ∑ i ∈ f.menu x, f.below a i)

lemma subtree_sum (q : X → ℝ) (x : X) :
    f.subtreeSum q x = q x + ∑ i ∈ f.menu x, f.below (f.subtreeSum q) i := by
  unfold subtreeSum
  apply f.post_eq
  intro z a b e
  exact congrArg (q z + ·) (sum_congr rfl fun i hi ↦ sum_congr rfl (e i hi))

def subtreeCost := f.subtreeSum fun x ↦ quad (f.menu x) g h d

def subtreeStep (x : X) (m : ℝ) :=
  splitMass (f.mu g h) (f.chi g h) (price (f.menu x) (f.mu g h) (f.chi g h) m)

def menuCost (x : X) (m : ℝ) :=
  quad (f.menu x) (f.mu g h) (f.chi g h) (f.subtreeStep g h x m)

def constantCost := f.subtreeSum fun x ↦ f.menuCost g h x 0

def valueAt (x : X) (m : ℝ) :=
  f.constantCost g h x + f.nu g h x * m + f.kappa g h x * m^2 / 2

lemma subtree_recursion (hp : ∀ e, 0 < f.chi g h e) (x : X) (m : ℝ) :
    f.valueAt g h x m =
      f.menuCost g h x m + ∑ e ∈ f.menu x, f.below (f.constantCost g h) e := by
  have eq : f.menuCost g h x m = f.menuCost g h x 0 + f.nu g h x * m +
      f.kappa g h x * m^2 / 2 := by
    rw [f.nu_eq, f.kappa_eq]
    exact (schur (f.mu g h) (f.live x) (fun e _ ↦ hp e) m).2.2
  rw [valueAt, eq, constantCost, subtree_sum]
  ring

lemma expand_cost (x : X) :
    quad (f.menu x) g h d +
      (∑ e ∈ f.menu x, ∑ y ∈ f.children e, f.valueAt g h y (d e)) =
    quad (f.menu x) (f.mu g h) (f.chi g h) d +
      ∑ e ∈ f.menu x, f.below (f.constantCost g h) e := by
  simp only [quad, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [valueAt, f.mu_eq, f.chi_eq, below, sum_add_distrib, ← sum_mul, ← sum_div]
  ring

lemma subtree_lower (hp : ∀ e, 0 < f.chi g h e) (x : X) :
    ∀ m, f.subtreeFlow d x m → f.valueAt g h x m ≤ f.subtreeCost g h d x := by
  apply f.post_induction _ _ x
  intro z ih m flow
  obtain ⟨sum_eq, descent⟩ := (f.subtree_flow d z m).mp flow
  have local_min : f.menuCost g h z m ≤ quad (f.menu z) (f.mu g h) (f.chi g h) d :=
    (schur (f.mu g h) (f.live z) (fun e _ ↦ hp e) m).2.1 sum_eq
  rw [f.subtree_recursion g h hp]
  refine (add_le_add local_min le_rfl).trans ?_
  rw [← f.expand_cost]
  unfold subtreeCost
  rw [f.subtree_sum]
  apply add_le_add le_rfl
  exact sum_le_sum fun e he ↦ sum_le_sum fun y hy ↦ ih e he y hy _ (descent e he y hy)

theorem subtree_attained (hp : ∀ e, 0 < f.chi g h e) (x : X) (m : ℝ) :
    ∃ v, f.subtreeFlow v x m ∧ f.subtreeCost g h v x = f.valueAt g h x m := by
  let rule := fun i t ↦ f.subtreeStep g h (f.own i) (if f.own i = x then m else t) i
  let v := f.forward 0 rule
  let change := fun z ↦ if z = x then m else f.incoming 0 v z
  have select (z) (e) (he : e ∈ f.menu z) :
      v e = f.subtreeStep g h z (change z) e := by
    rw [← (f.menu_mem e z).mp he]
    exact f.forward_eq 0 rule e
  have pass : ∀ z, f.height z ≤ f.height x →
      f.subtreeFlow v z (change z) ∧ f.subtreeCost g h v z = f.valueAt g h z (change z) := by
    intro z
    apply f.post_induction _ _ z
    intro a ih le
    have next (e) (he : e ∈ f.menu a) (y) (hy : y ∈ f.children e) :
        f.subtreeFlow v y (v e) ∧ f.subtreeCost g h v y = f.valueAt g h y (v e) := by
      have lt := (f.child_lt he hy).trans_le le
      have ne : y ≠ x := ne_of_apply_ne f.height lt.ne
      have c : change y = v e := by
        simp [change,ne,incoming,(f.child_mem _ _).mp hy]
      rw [← c]
      exact ih e he y hy lt.le
    constructor
    · rw [f.subtree_flow]
      refine ⟨(sum_congr rfl (select a)).trans ?_, fun e he y hy ↦ (next e he y hy).1⟩
      exact price_sum _ (f.live a) (fun e _ ↦ hp e) _
    · have q : quad (f.menu a) (f.mu g h) (f.chi g h) v = f.menuCost g h a (change a) := by
        exact sum_congr rfl fun e he ↦ by rw [select a e he]
      have sums : (∑ e ∈ f.menu a, f.below (f.subtreeCost g h v) e) =
          ∑ e ∈ f.menu a, ∑ y ∈ f.children e, f.valueAt g h y (v e) :=
        sum_congr rfl fun e he ↦ sum_congr rfl fun y hy ↦ (next e he y hy).2
      rw [f.subtree_recursion g h hp, ← q, ← f.expand_cost, ← sums]
      exact f.subtree_sum _ _
  exact ⟨v, by simpa only [change, if_pos rfl] using pass x le_rfl⟩

theorem subtree_value (hp : ∀ e, 0 < f.chi g h e) (x : X) (m : ℝ) :
    IsLeast ((fun v ↦ f.subtreeCost g h v x) '' {v | f.subtreeFlow v x m})
      (f.valueAt g h x m) := by
  obtain ⟨v,hv,eq⟩ := f.subtree_attained g h hp x m
  refine ⟨⟨v,hv,eq⟩, ?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact f.subtree_lower g h d hp x m hd

theorem value_deriv (x : X) (m : ℝ) :
    HasDerivAt (f.valueAt g h x) (f.nu g h x + f.kappa g h x * m) m := by
  unfold valueAt
  convert! ((hasDerivAt_const m (f.constantCost g h x)).add
    ((hasDerivAt_id' m).const_mul (f.nu g h x))).add
    ((((hasDerivAt_id' m).pow 2).const_mul (f.kappa g h x)).div_const 2) using 1
  ring

end
end AdaptiveFTRL.Solver.Forest
