import Mathlib

namespace AdaptiveFTRL.Foundations.Policies
set_option autoImplicit false
open Finset
open scoped Classical

/- A behavioral plan as a probability distribution over pure tables. A
prefix uses each of its information sets once. Its set of visited menus
is S, with prescribed actions a. The other entries of a are irrelevant.
No common menu size or positive lower bound on action masses is needed.
The last conclusion transfers any bound on pure deviations in a finite
payoff table to all behavioral deviations. -/
theorem result {X Z : Type*} [Fintype X] [Fintype Z]
    (A : X → Type*) [∀ i, Fintype (A i)]
    (p : (i : X) → A i → ℝ) (hp : ∀ i j, 0 ≤ p i j) (hn : ∀ i, ∑ j, p i j = 1)
    (menus : Z → Finset X) (choice : Z → ((i : X) → A i)) (c : Z → ℝ) :
    let w := fun f : (i : X) → A i => ∏ i, p i (f i)
    let agrees := fun (S : Finset X) (a f : (i : X) → A i) => ∀ i ∈ S, f i = a i
    let J := fun f => ∑ z, if agrees (menus z) (choice z) f then c z else 0
    let V := ∑ z, (∏ i ∈ menus z, p i (choice z i)) * c z
    (∀ f, 0 ≤ w f) ∧ (∑ f, w f = 1) ∧
    (∀ S a, (∑ f, if agrees S a f then w f else 0) = ∏ i ∈ S, p i (a i)) ∧
    (∑ f, w f * J f) = V ∧
    (∀ b : ℝ, (∀ f, J f ≤ b) → V ≤ b) := by
  intro w agrees J V
  have pos (f) : 0 ≤ w f := prod_nonneg (fun _ _ => hp _ _)
  have total : ∑ f, w f = 1 := by
    unfold w
    rw [← Fintype.prod_sum p]
    simp [hn]
  have proj (S : Finset X) (a : (i : X) → A i) :
      (∑ f, if agrees S a f then w f else 0) = ∏ i ∈ S, p i (a i) := by
    let q := fun i j => if i ∈ S ∧ j ≠ a i then 0 else p i j
    have row (i : X) : (∑ j, q i j) = if i ∈ S then p i (a i) else 1 := by
      by_cases h : i ∈ S
      · simp only [q,h,true_and,if_true]
        rw [sum_eq_single (a i)]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · simp [q,h,hn]
    have col (f : (i : X) → A i) :
        (if agrees S a f then w f else 0) = ∏ i, q i (f i) := by
      by_cases h : agrees S a f
      · rw [if_pos h]
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · simp [q,h i hi]
        · simp [q,hi]
      · rw [if_neg h]
        unfold agrees at h
        push Not at h
        obtain ⟨i,hi,he⟩ := h
        exact (prod_eq_zero (mem_univ i) (by simp [q,hi,he])).symm
    simp_rw [col]
    rw [← Fintype.prod_sum q]
    simp_rw [row]
    rw [← prod_filter]
    simp
  have avg : ∑ f, w f * J f = V := by
    simp only [J,mul_sum]
    rw [sum_comm]
    unfold V
    apply sum_congr rfl
    intro z _
    rw [← proj, sum_mul]
    apply sum_congr rfl
    intro f _
    split <;> simp
  refine ⟨pos,total,proj,avg,?_⟩
  intro b hb
  rw [← avg]
  calc
    _ ≤ ∑ f, w f * b := sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hb f) (pos f))
    _ = b := by rw [← sum_mul,total,one_mul]

end AdaptiveFTRL.Foundations.Policies
