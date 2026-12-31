import Mathlib

namespace AdaptiveFTRL.Foundations.RadiusGap
set_option autoImplicit false
set_option maxHeartbeats 100000
open scoped Classical

/- Theorem 24. Here E i is the type of action coordinates and Q i is
   the realization polytope. The only property of Q used in passing to
   extrema is feasibility of the given uniform profile. -/
theorem result (E : Bool → Type) (Q : ∀ i, Set (E i → ℝ)) (u : ∀ i, E i → ℝ)
    (hu : ∀ i, u i ∈ Q i) (J : (∀ i, E i → ℝ) → ℝ) (R : ℝ)
    (dev : ∀ q : ∀ i, E i → ℝ, (∀ i, q i ∈ Q i) →
      J (Function.update q true (u true)) - J (Function.update q false (u false)) ≤ R) :
    let row := fun a => J (Function.update u false a)
    let col := fun b => J (Function.update u true b)
    let gap := sSup (row '' Q false) - sInf (col '' Q true)
    0 ≤ gap ∧ gap ≤ R := by
  intro row col gap
  have pair (x) (hx : x ∈ row '' Q false) (y) (hy : y ∈ col '' Q true) :
      x - y ≤ R := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    let q := Function.update (Function.update u false a) true b
    have hq : ∀ i, q i ∈ Q i := by
      intro i
      cases i
      · simpa [q] using ha
      · simpa [q] using hb
    have xeq : Function.update q true (u true) = Function.update u false a := by
      funext i
      cases i <;> simp [q]
    have yeq : Function.update q false (u false) = Function.update u true b := by
      funext i
      cases i <;> simp [q]
    have bound := dev q hq
    rw [xeq,yeq] at bound
    exact bound
  have xr : J u ∈ row '' Q false := ⟨u false,hu false,by simp [row]⟩
  have yc : J u ∈ col '' Q true := ⟨u true,hu true,by simp [col]⟩
  constructor
  · have upper : BddAbove (row '' Q false) :=
      ⟨R + J u,fun x hx => sub_le_iff_le_add.mp (pair x hx _ yc)⟩
    have lower : BddBelow (col '' Q true) := by
      refine ⟨J u - R,fun y hy => ?_⟩
      linarith only [pair _ xr y hy]
    exact sub_nonneg.mpr ((csInf_le lower yc).trans (le_csSup upper xr))
  · apply sub_le_iff_le_add.mpr
    refine csSup_le ⟨_,xr⟩ (fun x hx => ?_)
    have bound : x - R ≤ sInf (col '' Q true) := by
      refine le_csInf ⟨_,yc⟩ (fun y hy => ?_)
      linarith only [pair x hx y hy]
    linarith only [bound]

end AdaptiveFTRL.Foundations.RadiusGap
