import Mathlib

namespace AdaptiveFTRL.Foundations.Coefficients
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Finset

/- Equation (3) from the leaf table of a finite game. L indexes leaves.
   The final coordinates ix and iy include all preceding own actions
   through their realization masses. The complete-play law is specified
   by chance, ix, iy and normalization on the feasible plan sets.
   reward is the row player's total reward, so total losses are H-reward
   and reward. Feasibility of the played plans and T > 0 give nonemptiness.
   Compactness and convexity suffice even if a best response is not unique. -/
theorem part1 {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y]
    (ix : L → X) (iy : L → Y) (chance reward : L → ℝ) (H : ℕ)
    (Q : Set (X → ℝ)) (P : Set (Y → ℝ))
    (hQ : Convex ℝ Q) (hP : Convex ℝ P) (cQ : IsCompact Q) (cP : IsCompact P)
    (law : ∀ u ∈ Q, ∀ v ∈ P, ∑ z, chance z * u (ix z) * v (iy z) = 1)
    (T : ℕ) (hT : 0 < T) (x : Fin T → X → ℝ) (y : Fin T → Y → ℝ)
    (hx : ∀ t, x t ∈ Q) (hy : ∀ t, y t ∈ P) :
    let prob := fun (u : X → ℝ) (v : Y → ℝ) z => chance z * u (ix z) * v (iy z)
    let J := fun u v => ∑ z, prob u v z * reward z
    let lossX := fun u v => ∑ z, prob u v z * (H - reward z)
    let a := ∑ t, (T:ℝ)⁻¹ • x t
    let b := ∑ t, (T:ℝ)⁻¹ • y t
    let RX := fun w => ∑ t, (lossX (x t) (y t) - lossX w (y t))
    let RY := fun w => ∑ t, (J (x t) (y t) - J (x t) w)
    let gap := sSup ((fun w => J w b) '' Q) - sInf (J a '' P)
    (∃ B : (X → ℝ) →ₗ[ℝ] (Y → ℝ) →ₗ[ℝ] ℝ, ∀ u v, B u v = J u v) ∧
    a ∈ Q ∧ b ∈ P ∧
    (∃ u ∈ Q, ∃ v ∈ P, IsGreatest ((fun w => J w b) '' Q) (J u b) ∧
      IsLeast (J a '' P) (J a v) ∧ IsGreatest (RX '' Q) (RX u) ∧
      IsGreatest (RY '' P) (RY v) ∧ T * gap = RX u + RY v) ∧
    T * gap = sSup (RX '' Q) + sSup (RY '' P) := by
  intro prob J lossX a b RX RY gap
  let B : (X → ℝ) →ₗ[ℝ] (Y → ℝ) →ₗ[ℝ] ℝ := by
    refine LinearMap.mk₂ ℝ J ?_ ?_ ?_ ?_
    all_goals
      intros
      simp only [J,prob,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro z _
      ring
  have eq (u v) : J u v = B u v := rfl
  have pos : 0 < (T : ℝ) := by exact_mod_cast hT
  have norm : (∑ _t : Fin T, (T:ℝ)⁻¹) = 1 := by simp [pos.ne']
  have ha : a ∈ Q := hQ.sum_mem (fun _ _ => by positivity) norm (fun i _ => hx i)
  have hb : b ∈ P := hP.sum_mem (fun _ _ => by positivity) norm (fun i _ => hy i)
  obtain ⟨u,hu,mx⟩ := cQ.exists_isMaxOn ⟨a,ha⟩
    (B.flip b).continuous_of_finiteDimensional.continuousOn
  obtain ⟨v,hv,mn⟩ := cP.exists_isMinOn ⟨b,hb⟩
    (B a).continuous_of_finiteDimensional.continuousOn
  have uj : IsGreatest ((fun w => J w b) '' Q) (J u b) := by
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact mx hw
  have vj : IsLeast (J a '' P) (J a v) := by
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact mn hw
  have xb (w : X → ℝ) : T * J w b = ∑ t, J w (y t) := by
    simp only [eq,b,map_sum,map_smul,smul_eq_mul,← mul_sum]
    rw [← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
  have ya (w : Y → ℝ) : T * J a w = ∑ t, J (x t) w := by
    simp only [eq,a,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,← mul_sum]
    rw [← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
  have lx (w) (hw : w ∈ Q) (t) : lossX w (y t) = H - J w (y t) := by
    simp only [lossX,J,mul_sub,sum_sub_distrib,← sum_mul]
    rw [show ∑ z, prob w (y t) z = 1 from law w hw _ (hy t),one_mul]
  let played := ∑ t, J (x t) (y t)
  have rx (w) (hw : w ∈ Q) : RX w = T * J w b - played := by
    rw [xb]
    unfold played RX
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    rw [lx _ (hx t),lx w hw]
    ring
  have ry (w) : RY w = played - T * J a w := by
    rw [ya]
    unfold played RY
    rw [sum_sub_distrib]
  have ur : IsGreatest (RX '' Q) (RX u) := by
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [rx w hw,rx u hu]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (uj.2 ⟨w,hw,rfl⟩) pos.le) le_rfl
  have vr : IsGreatest (RY '' P) (RY v) := by
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [ry,ry]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (vj.2 ⟨w,hw,rfl⟩) pos.le)
  have identity : T * gap = RX u + RY v := by
    unfold gap
    rw [uj.csSup_eq,vj.csInf_eq,rx u hu,ry]
    ring
  exact ⟨⟨B,fun _ _ => rfl⟩,ha,hb,⟨u,hu,v,hv,uj,vj,ur,vr,identity⟩,
    by rw [ur.csSup_eq,vr.csSup_eq,identity]⟩

/- Compactness and convexity for the feasible sets above. X includes
   the empty sequence, I indexes information sets. Every nonempty
   sequence has an incoming menu at a strictly smaller parent depth. -/
theorem result {X I : Type*} [Fintype X] (root : X) (depth : X → ℕ)
    (parent : I → X) (menu : I → Finset X)
    (cover : ∀ e, e ≠ root → ∃ i, e ∈ menu i ∧ depth (parent i) < depth e) :
    let Q := {q : X → ℝ | q root = 1 ∧ (∀ e, 0 ≤ q e) ∧
                           ∀ i, ∑ e ∈ menu i, q e = q (parent i)}
    Convex ℝ Q ∧ IsCompact Q ∧ ∀ q ∈ Q, ∀ e, q e ≤ 1 := by
  intro Q
  have bound (q) (hq : q ∈ Q) (e) : q e ≤ 1 := by
    induction e using WellFounded.induction (measure depth).wf with
    | h e ih =>
      by_cases he : e = root
      · exact he ▸ hq.1.le
      obtain ⟨i,hi,lt⟩ := cover e he
      have le : q e ≤ ∑ j ∈ menu i, q j := single_le_sum (fun j _ => hq.2.1 j) hi
      rw [hq.2.2 i] at le
      exact le.trans (ih _ lt)
  have closed : IsClosed Q := by
    unfold Q
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_eq (continuous_apply root) continuous_const).inter
      ((isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
        (isClosed_iInter fun i => isClosed_eq
          (continuous_finsetSum _ (fun e _ => continuous_apply e)) (continuous_apply _)))
  refine ⟨?_,?_,bound⟩
  · intro p hp q hq a b ha hb hab
    refine ⟨?_,?_,?_⟩
    · simp [hp.1,hq.1,hab]
    · intro e
      exact add_nonneg (mul_nonneg ha (hp.2.1 e)) (mul_nonneg hb (hq.2.1 e))
    · intro i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
        hp.2.2 i,hq.2.2 i]
  · apply (isCompact_Icc (a := (0 : X → ℝ)) (b := (1 : X → ℝ))).of_isClosed_subset closed
    exact fun q hq => ⟨hq.2.1,bound q hq⟩

end AdaptiveFTRL.Foundations.Coefficients
