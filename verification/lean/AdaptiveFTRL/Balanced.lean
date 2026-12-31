import AdaptiveFTRL.MenuForest

/-!
# Balanced transitions in Appendix H

The mass sent to child menus is proportional to their numbers of actions,
counting the whole subtree. The reach is the product of these transition
probabilities. It does not depend on a player's behavior.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X D : Type} [Fintype X] [Fintype D] (f : Forest X D)

def sizeStep (x : X) (v : X → ℝ) := ((f.menu x).card : ℝ) + ∑ i ∈ f.menu x, f.below v i

def sizeBelow := f.post 0 f.sizeStep

lemma size_eq (x : X) : f.sizeBelow x =
    ((f.menu x).card : ℝ) + ∑ e ∈ f.menu x, ∑ y ∈ f.children e, f.sizeBelow y := by
  apply f.post_eq 0 (op := f.sizeStep) _ x
  intro y a b eq
  exact congrArg (_ + ·) (sum_congr rfl (fun i hi ↦ sum_congr rfl (eq i hi)))

lemma size_pos (x : X) : 0 < f.sizeBelow x := by
  apply f.post_induction (fun z ↦ 0 < f.sizeBelow z) _ x
  intro z ih
  rw [f.size_eq]
  exact add_pos_of_pos_of_nonneg (by exact_mod_cast card_pos.mpr (f.live z))
    (sum_nonneg fun i hi ↦ sum_nonneg fun y hy ↦ (ih i hi y hy).le)

/-- Each action contributes once to the total over the roots. -/
lemma root_sizes : ∑ x ∈ f.roots, f.sizeBelow x = Fintype.card D := by
  have eq : (∑ x, f.sizeBelow x) = (Fintype.card D : ℝ) + ∑ e, f.below f.sizeBelow e := by
    calc
      _ = ∑ x, (((f.menu x).card : ℝ) + ∑ e ∈ f.menu x, f.below f.sizeBelow e) :=
        sum_congr rfl (fun x _ ↦ f.size_eq x)
      _ = _ := by
        rw [sum_add_distrib]
        have c : ∑ x, ((f.menu x).card : ℝ) = Fintype.card D := by
          simpa [menu] using sum_fiberwise univ f.own (fun _ ↦ (1:ℝ))
        rw [c, show ∑ x, ∑ e ∈ f.menu x, f.below f.sizeBelow e =
          ∑ e, f.below f.sizeBelow e from sum_fiberwise _ _ _]
  have tot := sum_fiberwise univ f.parent f.sizeBelow
  rw [Fintype.sum_option] at tot
  change (∑ x ∈ f.roots, f.sizeBelow x) + (∑ e, f.below f.sizeBelow e) = _ at tot
  exact add_right_cancel (tot.trans eq)

def family (p : Option D) := univ.filter fun x ↦ f.parent x = p
def sizeTotal (p : Option D) := ∑ x ∈ f.family p, f.sizeBelow x
def splitProb (x : X) := f.sizeBelow x / f.sizeTotal (f.parent x)

lemma total_pos (x : X) : 0 < f.sizeTotal (f.parent x) :=
  sum_pos (fun y _ ↦ f.size_pos y) ⟨x, by simp [family]⟩

lemma transition_bounds (x : X) : f.splitProb x ∈ Set.Ioc (0:ℝ) 1 := by
  refine ⟨div_pos (f.size_pos x) (f.total_pos x), (div_le_one (f.total_pos x)).mpr ?_⟩
  exact single_le_sum (f := f.sizeBelow) (fun y _ ↦ (f.size_pos y).le) (by simp [family])

lemma transition_sum (x : X) : ∑ y ∈ f.family (f.parent x), f.splitProb y = 1 := by
  calc
    _ = ∑ y ∈ f.family (f.parent x), f.sizeBelow y / f.sizeTotal (f.parent x) :=
      sum_congr rfl fun y hy ↦ by rw [splitProb, (mem_filter.mp hy).2]
    _ = 1 := by rw [← sum_div]; exact div_self (f.total_pos x).ne'

def balancedReach := sweep f.depth 0 (fun x u ↦
  (f.parent x).elim 1 (fun e ↦ u (f.own e)) * f.splitProb x)

lemma balanced_eq (x : X) : f.balancedReach x =
    (f.parent x).elim 1 (fun i ↦ f.balancedReach (f.own i)) * f.splitProb x := by
  unfold balancedReach
  apply sweep_eq
  intro y a b prev
  cases h : f.parent y
  · rfl
  · exact congrArg (· * f.splitProb y) (prev _ (f.earlier _ _ h))

theorem reach_bounds (x : X) : f.balancedReach x ∈ Set.Ioc (0:ℝ) 1 := by
  apply (measure f.depth).wf.induction x
  intro y ih
  have hs := f.transition_bounds y
  rw [f.balanced_eq]
  cases h : f.parent y with
  | none => simpa using hs
  | some i =>
    have hr := ih _ (f.earlier _ _ h)
    exact ⟨mul_pos hr.1 hs.1,(mul_le_of_le_one_right hr.1.le hs.2).trans hr.2⟩

theorem normalized (x : X) : ∑ y ∈ f.family (f.parent x), f.balancedReach y =
    (f.parent x).elim 1 (fun i ↦ f.balancedReach (f.own i)) := by
  let m := (f.parent x).elim 1 (fun i ↦ f.balancedReach (f.own i))
  calc
    _ = ∑ y ∈ f.family (f.parent x), m * f.splitProb y :=
      sum_congr rfl fun y hy ↦ by rw [f.balanced_eq y, (mem_filter.mp hy).2]
    _ = _ := by rw [← mul_sum,f.transition_sum,mul_one]

end
end AdaptiveFTRL.Solver.Forest
