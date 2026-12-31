import AdaptiveFTRL.MenuForest

/-!
# Restoration of flow and nonnegativity

Negative proposals are clipped before rescaling each menu to the new parent mass.
If every entry vanishes the parent mass is split uniformly. No feasible proposal
is changed by this operation in real arithmetic.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {X D : Type} [Fintype D] (f : Forest X D) (q : D → ℝ)

def kept (x : X) := ∑ i ∈ f.menu x, max 0 (q i)

def fractionAt (i : D) :=
  let x := f.own i
  if 0 < f.kept q x then max 0 (q i) / f.kept q x else 1 / (f.menu x).card

lemma fraction_nn (i : D) : 0 ≤ f.fractionAt q i := by
  dsimp only [fractionAt]
  split
  · exact div_nonneg (le_max_left _ _) (by positivity)
  · positivity

lemma fraction_sum (x : X) : ∑ i ∈ f.menu x, f.fractionAt q i = 1 := by
  by_cases pos : 0 < f.kept q x
  · have h (i) (hi : i ∈ f.menu x) : f.fractionAt q i = max 0 (q i) / f.kept q x := by
      simp [fractionAt,(f.menu_mem i x).mp hi,pos]
    rw [sum_congr rfl h,← sum_div]
    exact div_self pos.ne'
  · have h (i) (hi : i ∈ f.menu x) : f.fractionAt q i = 1 / (f.menu x).card := by
      simp [fractionAt,(f.menu_mem i x).mp hi,pos]
    have hc : (0:ℝ) < (f.menu x).card := Nat.cast_pos.mpr (card_pos.mpr (f.live x))
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc.ne']

def restore := f.forward 1 (fun i m ↦ f.fractionAt q i * m)

lemma restore_eq (i) :
    f.restore q i = f.fractionAt q i * f.incoming 1 (f.restore q) (f.own i) :=
  f.forward_eq _ _ _

theorem restored : f.restore q ∈ f.plans := by
  refine ⟨?_, f.forward_flow 1 _ ?_⟩
  · intro i
    apply f.forward_induction (fun e ↦ 0 ≤ f.restore q e) _ i
    intro e ih
    rw [f.restore_eq q e]
    apply mul_nonneg (f.fraction_nn q e)
    unfold incoming
    cases h : f.parent (f.own e)
    · exact zero_le_one
    · exact ih _ h
  · intro x m
    rw [← sum_mul,f.fraction_sum,one_mul]

theorem fixed_point (hq : q ∈ f.plans) : f.restore q = q := by
  funext i
  apply f.forward_induction (fun e ↦ f.restore q e = q e) _ i
  intro e ih
  have he : f.incoming 1 (f.restore q) (f.own e) = f.kept q (f.own e) := by
    simp only [kept,max_eq_right (hq.1 _),hq.2 (f.own e),incoming]
    cases h : f.parent (f.own e)
    · rfl
    · exact ih _ h
  rw [f.restore_eq q e,he]
  dsimp only [fractionAt]
  split
  next hp => rw [div_mul_cancel₀ _ hp.ne',max_eq_right (hq.1 e)]
  next hp =>
    have le : q e ≤ f.kept q (f.own e) :=
      (le_max_right _ _).trans (single_le_sum (fun _ _ ↦ le_max_left _ _) (f.own_mem e))
    rw [le_antisymm (le_of_not_gt hp) ((hq.1 e).trans le),mul_zero]
    exact le_antisymm (hq.1 e) (le.trans (le_of_not_gt hp))

end
end AdaptiveFTRL.Solver.Forest
