import Mathlib

namespace AdaptiveFTRL.Foundations.FullGap
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
open Finset Real
open scoped Classical

/- Terminal realization masses of full and projected plans agree, even
   after averaging. A missing terminal coordinate always has unit mass.
   Identifying both unilateral payoff sets proves equality of the gaps. -/
theorem result {E Z : Type} [Fintype Z] (T : ℕ) (ht : 0 < T)
    (K : Fin 2 → ℕ) (D : Bool → Type)
    (U : (i : Bool) → Set (D i → ℝ))
    (project : (i : Fin 2) → (D (i == 1) → ℝ) → Fin (K i) × E → ℝ)
    (ix : (i : Fin 2) → Z → Option (Fin (K i) × E))
    (act : ∀ i, Z → D i)
    (terminal : ∀ i u, u ∈ U (i == 1) → ∀ y, (ix i y).elim (1:ℝ) (project i u) = u (act (i == 1) y))
    (chance reward : Z → ℝ)
    (p : (i : Bool) → Fin T → D i → ℝ)
    (feas : ∀ i t, p i t ∈ U i) :
    let Q := fun i => project i '' U (i==1)
    let avg := fun i => ∑ t : Fin T, (T:ℝ)⁻¹ • project i (p (i==1) t)
    let full := fun i => ∑ t : Fin T, (T:ℝ)⁻¹ • p i t
    let J := fun (u : Fin (K 0) × E → ℝ) (b : Fin (K 1) × E → ℝ) =>
      ∑ y, chance y * (ix 0 y).elim (1:ℝ) u * (ix 1 y).elim (1:ℝ) b * reward y
    let J₀ := fun (u : D false → ℝ) (b : D true → ℝ) =>
      ∑ y, chance y * u (act false y) * b (act true y) * reward y
    (sSup ((fun u => J u (avg 1)) '' Q 0) - sInf (J (avg 0) '' Q 1)) =
      (sSup ((fun u => J₀ u (full true)) '' U false) - sInf (J₀ (full false) '' U true)) := by
  intro Q avg full J J₀
  have pos : 0 < (T : ℝ) := by exact_mod_cast ht
  have readout (i y) :
      (ix i y).elim (1:ℝ) (avg i) = full (i==1) (act (i==1) y) := by
    have eq (t) := terminal i _ (feas (i==1) t) y
    cases h : ix i y with
    | none =>
      change 1 = full (i==1) (act (i==1) y)
      have e (t) : 1 = p (i==1) t (act (i==1) y) := by
        simpa only [h, Option.elim_none] using eq t
      simp only [full,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← e,mul_one]
      simp [pos.ne']
    | some a =>
      change avg i a = full (i==1) (act (i==1) y)
      simp only [avg,full,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      refine sum_congr rfl fun t _ => congrArg ((T:ℝ)⁻¹ * ·) ?_
      simpa only [h, Option.elim_some] using eq t
  have row : (fun u => J u (avg 1)) '' Q 0 = (fun u => J₀ u (full true)) '' U false := by
    unfold Q
    rw [Set.image_image]
    apply Set.EqOn.image_eq
    intro u hu
    change J (project 0 u) (avg 1) = J₀ u (full true)
    unfold J J₀
    apply sum_congr rfl
    intro y _
    rw [terminal 0 u hu y, readout 1 y]
    rfl
  have col : J (avg 0) '' Q 1 = J₀ (full false) '' U true := by
    unfold Q
    rw [Set.image_image]
    apply Set.EqOn.image_eq
    intro b hb
    change J (avg 0) (project 1 b) = J₀ (full false) b
    unfold J J₀
    apply sum_congr rfl
    intro y _
    rw [readout 0 y, terminal 1 b hb y]
    rfl
  rw [row,col]

end AdaptiveFTRL.Foundations.FullGap
