import Mathlib

namespace AdaptiveFTRL.Foundations.RadiusThree
set_option autoImplicit false
open Finset
open scoped Classical
set_option maxHeartbeats 100000

/- Numerical example following Theorem 24. Both budgets have three
   extra coordinates. The two displayed profiles attain all three
   pointwise bounds simultaneously. -/
theorem result :
    let B := fun k : Fin 3 → ℕ => ∑ j, (3-j.val)*k j
    let p := fun (k : Fin 3 → ℕ) (h : Fin 3) =>
      ∏ j : Fin 3, if j ≤ h then 1 / ((k j : ℝ)+1) else 1
    let R := fun k l => ∑ h : Fin 3, (1 - min (p k h) (p l h))
    let k : Fin 3 → ℕ := ![1,0,0]
    let l : Fin 3 → ℕ := ![0,1,1]
    B k = 3 ∧ B l = 3 ∧ R k l = 7/4 ∧
      ∀ a b, B a ≤ 3 → B b ≤ 3 → R a b ≤ 7/4 := by
  intro B p R k l
  have cost (a : Fin 3 → ℕ) : B a = 3 * a 0 + 2 * a 1 + a 2 := by
    unfold B
    rw [Fin.sum_univ_three]
    change 3 * a 0 + 2 * a 1 + 1 * a 2 = _
    rw [one_mul]
  have forms (a : Fin 3 → ℕ) :
      p a 0 = 1 / ((a 0 : ℝ)+1) ∧
      p a 1 = 1 / (((a 0 : ℝ)+1)*(a 1+1)) ∧
      p a 2 = 1 / (((a 0 : ℝ)+1)*(a 1+1)*(a 2+1)) := by
    simp only [p,Fin.prod_univ_three,if_pos (le_refl (0 : Fin 3)),
      if_pos (le_refl (1 : Fin 3)), if_pos (le_refl (2 : Fin 3)),
      if_pos (by decide : (0 : Fin 3) ≤ 1), if_pos (by decide : (0 : Fin 3) ≤ 2),
      if_pos (by decide : (1 : Fin 3) ≤ 2), if_neg (by decide : ¬ (1 : Fin 3) ≤ 0),
      if_neg (by decide : ¬ (2 : Fin 3) ≤ 0), if_neg (by decide : ¬ (2 : Fin 3) ≤ 1),
      mul_one,div_mul_div_comm,and_self,eq_self]
  have bound (a : Fin 3 → ℕ) (ha : B a ≤ 3) :
      1/2 ≤ p a 0 ∧ 1/2 ≤ p a 1 ∧ 1/4 ≤ p a 2 := by
    rw [cost] at ha
    have first : a 0 + 1 ≤ 2 := by omega
    have other : (a 0 + 1)*(a 1 + 1) ≤ 2 ∧ (a 0 + 1)*(a 1 + 1)*(a 2 + 1) ≤ 4 := by
      by_cases x : a 0 = 0
      · by_cases y : a 1 = 0
        · rw [x,y]
          omega
        · have e : a 1 = 1 := by omega
          rw [x,e]
          omega
      · have y : a 1 = 0 := by omega
        have z : a 2 = 0 := by omega
        rw [y,z]
        omega
    obtain ⟨f,g,h⟩ := forms a
    rw [f,g,h]
    refine ⟨one_div_le_one_div_of_le (by positivity) ?_,
      one_div_le_one_div_of_le (by positivity) ?_,one_div_le_one_div_of_le (by positivity) ?_⟩
    · exact_mod_cast first
    · exact_mod_cast other.1
    · exact_mod_cast other.2
  refine ⟨?_,?_,?_,?_⟩
  · rw [cost]
    rfl
  · rw [cost]
    rfl
  · obtain ⟨f,g,h⟩ := forms k
    obtain ⟨u,v,w⟩ := forms l
    unfold R
    rw [Fin.sum_univ_three,f,g,h,u,v,w]
    rw [show k 0 = 1 by rfl,show k 1 = 0 by rfl,show k 2 = 0 by rfl,
      show l 0 = 0 by rfl,show l 1 = 1 by rfl,show l 2 = 1 by rfl]
    norm_num [min_def]
  · intro a b ha hb
    obtain ⟨a₀,a₁,a₂⟩ := bound a ha
    obtain ⟨b₀,b₁,b₂⟩ := bound b hb
    unfold R
    rw [Fin.sum_univ_three]
    linarith only [le_min a₀ b₀,le_min a₁ b₁,le_min a₂ b₂]

end AdaptiveFTRL.Foundations.RadiusThree
