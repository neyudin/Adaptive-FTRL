import Mathlib

namespace AdaptiveFTRL.Foundations.Game
set_option autoImplicit false
open Finset

/- Equation (3). X and Y are the ambient realization-plan spaces. J is an
arbitrary bilinear payoff. The two best responses are given only for the
average plans. We prove that they attain the full external regrets and
that their sum is precisely T times the gap. -/
theorem part1 {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (Q : Set X) (P : Set Y) (hQ : Convex ℝ Q) (hP : Convex ℝ P)
    (J : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (T : ℕ) (hT : 0 < T)
    (x : Fin T → X) (y : Fin T → Y) (hx : ∀ t, x t ∈ Q) (hy : ∀ t, y t ∈ P)
    (u : X) (v : Y) (hu : u ∈ Q) (hv : v ∈ P) :
    let a := ∑ t, (T:ℝ)⁻¹ • x t
    let b := ∑ t, (T:ℝ)⁻¹ • y t
    let RX := fun w => ∑ t, (J w (y t) - J (x t) (y t))
    let RY := fun w => ∑ t, (J (x t) (y t) - J (x t) w)
    (∀ w ∈ Q, J w b ≤ J u b) → (∀ w ∈ P, J a v ≤ J a w) →
    a ∈ Q ∧ b ∈ P ∧ IsGreatest (RX '' Q) (RX u) ∧ IsGreatest (RY '' P) (RY v) ∧
    T * (J u b - J a v) = RX u + RY v := by
  intro a b RX RY mx mn
  have pos : 0 < (T : ℝ) := by exact_mod_cast hT
  have norm : (∑ _t : Fin T, (T:ℝ)⁻¹) = 1 := by
    simp [pos.ne']
  have xb (w : X) : T * J w b = ∑ t, J w (y t) := by
    simp only [b, map_sum, map_smul, smul_eq_mul, ← mul_sum]
    rw [← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul]
  have ya (w : Y) : T * J a w = ∑ t, J (x t) w := by
    simp only [a, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      ← mul_sum]
    rw [← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul]
  refine ⟨hQ.sum_mem (fun _ _ => by positivity) norm (fun i _ => hx i),
    hP.sum_mem (fun _ _ => by positivity) norm (fun i _ => hy i), ⟨⟨u,hu,rfl⟩,?_⟩,
    ⟨⟨v,hv,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    simp only [RX,sum_sub_distrib,← xb]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (mx w hw) pos.le) le_rfl
  · rintro _ ⟨w, hw, rfl⟩
    simp only [RY,sum_sub_distrib,← ya]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (mn w hw) pos.le)
  · simp only [RX,RY,sum_sub_distrib,mul_sub,xb,ya]
    ring

/- Sections 2 and 4. A forced suffix multiplies a realization mass by ones.
An empty strategic prefix has mass one. -/
theorem part2 (p : ℕ → ℝ) (s h : ℕ) (sh : s ≤ h)
    (forced : ∀ j, s ≤ j → j < h → p j = 1) :
    ∏ j ∈ range h, p j = ∏ j ∈ range s, p j := by
  induction h with
  | zero => obtain rfl : s = 0 := by omega
            rfl
  | succ h ih =>
    by_cases e : s = h+1
    · rw [e]
    rw [prod_range_succ, forced h (by omega) (by omega),mul_one]
    exact ih (by omega) (fun j a b => forced j a (by omega))

/- Proposition 5. At any depth, E enumerates histories, S the last strategic
actions, and f assigns the labels. For each label, a plan can be chosen that
plays its prescribed earlier actions with certainty (witness). The assumption
total is the ordinary sampling law before grouping. Conditional expected
loss z may vary within a label. -/
theorem part3 {E S : Type*} [Fintype E] [Fintype S] [DecidableEq S] (f : E → S)
    (Q : Set (S → ℝ)) (nz : ∀ q ∈ Q, ∀ s, 0 ≤ q s)
    (witness : ∀ s, ∃ q ∈ Q, q s = 1)
    (r z : E → ℝ) (hr : ∀ e, 0 ≤ r e) (hz : ∀ e, z e ∈ Set.Icc (0:ℝ) 1)
    (total : ∀ q ∈ Q, ∑ e, q (f e)*r e = 1) :
    let P := fun s => ∑ e with f e = s, r e
    let L := fun s => ∑ e with f e = s, r e*z e
    (∀ s, 0 ≤ L s ∧ L s ≤ P s ∧ P s ≤ 1) ∧
    (∀ q ∈ Q, ∑ s, q s*P s = 1) ∧
    (∀ q ∈ Q, ∑ s, q s*L s = ∑ e, q (f e)*r e*z e) ∧
    (∀ seen : Finset E, (seen.image f).card ≤ seen.card) := by
  intro P L
  have both (w : E → ℝ) (q : S → ℝ) :
      ∑ s, q s*(∑ e with f e = s, w e) = ∑ e, q (f e)*w e := by
    rw [← sum_fiberwise univ f (fun e => q (f e)*w e)]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [(mem_filter.mp he).2]
  have norm (q : S → ℝ) (hq : q ∈ Q) : ∑ s, q s*P s = 1 :=
    (both r q).trans (total q hq)
  refine ⟨?_, norm, ?_, fun _ => card_image_le⟩
  · intro s
    obtain ⟨q,hq,hs⟩ := witness s
    refine ⟨sum_nonneg (fun e _ => mul_nonneg (hr e) (hz e).1),
      sum_le_sum (fun e _ => mul_le_of_le_one_right (hr e) (hz e).2), ?_⟩
    have le : q s*P s ≤ ∑ j, q j*P j :=
      single_le_sum (f:=fun j => q j*P j)
        (fun j _ => mul_nonneg (nz q hq j) (sum_nonneg fun e _ => hr e)) (mem_univ s)
    rwa [norm q hq,hs,one_mul] at le
  · intro q _
    simpa only [L,mul_assoc] using both (fun e => r e*z e) q

/- Affine image of the feasible plans and equivalence of minimization for a
pooled loss-plus-penalty objective, without ignoring equality constraints. -/
theorem result {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (Q : Set X) (hQ : Convex ℝ Q) (f : X →ₗ[ℝ] Y) (F : Y → ℝ) (x : X) :
    Convex ℝ (f '' Q) ∧
    ((∀ z ∈ Q, F (f x) ≤ F (f z)) ↔ ∀ y ∈ f '' Q, F (f x) ≤ F y) := by
  refine ⟨hQ.linear_image f, ?_, ?_⟩
  · rintro h _ ⟨z,hz,rfl⟩
    exact h z hz
  · exact fun h z hz => h _ ⟨z,hz,rfl⟩

end AdaptiveFTRL.Foundations.Game
