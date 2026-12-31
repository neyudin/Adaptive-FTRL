import Mathlib

namespace AdaptiveFTRL.Foundations.Prefix
set_option autoImplicit false
open Finset
open scoped Classical in

/- The conditional sampling identity and the input hcell of Concentration.lean, at any fixed
depth, episode and history cell. The elements of Ω are complete runs.
The map path selects the prefix through the current reward, taking values
in X. Prefixes include chance and opponent moves, whether private or
public. The player's observed coordinate is coord (path ω). The loss
is the realized loss, so it may differ across prefixes with the same
coordinate. The factor r contains the probabilities due to chance and
the opponent. Under the plan q that is actually played, hpath factors
the mass of each individual prefix, before grouping by the player's
coordinate. Valid plans have normalized path laws. No division by the
mass of the history cell or by an action probability is used. -/
theorem result {Ω X E : Type*} [Fintype X] [Fintype E]
    (cell : Finset Ω) (w : Ω → ℝ) (path : Ω → X)
    (coord : X → E) (r loss : X → ℝ) (hr : ∀ x, 0 ≤ r x)
    (hl : ∀ x, loss x ∈ Set.Icc (0:ℝ) 1)
    (Q : Set (E → ℝ)) (nz : ∀ u ∈ Q, ∀ e, 0 ≤ u e)
    (witness : ∀ e, ∃ u ∈ Q, u e = 1)
    (valid : ∀ u ∈ Q, ∑ x, u (coord x) * r x = 1)
    (q : E → ℝ) (hq : q ∈ Q)
    (hpath : ∀ x, ∑ ω ∈ cell with path ω = x, w ω =
      (∑ ω ∈ cell, w ω) * (q (coord x) * r x)) :
    let p := fun e => ∑ x with coord x = e, r x
    let ℓ := fun e => ∑ x with coord x = e, r x * loss x
    let v := fun (k : Bool) e => if k then p e else ℓ e
    let z := fun (k : Bool) e ω =>
      if coord (path ω) = e then (if k then (1:ℝ) else loss (path ω)) else 0
    (∀ e, 0 ≤ ℓ e ∧ ℓ e ≤ p e ∧ p e ≤ 1) ∧
    (∀ u ∈ Q, ∑ e, u e * p e = 1) ∧
    (∀ e, 0 ≤ q e) ∧
    (∀ k e, 0 ≤ v k e) ∧
    (∀ k e, ∑ ω ∈ cell, w ω * z k e ω =
       ∑ ω ∈ cell, w ω * (q e * v k e)) ∧
    (∑ ω ∈ cell, w ω * loss (path ω) =
       ∑ ω ∈ cell, w ω * (∑ e, q e * ℓ e)) := by
  classical
  intro p ℓ v z
  have law (f : X → ℝ) :
      ∑ ω ∈ cell, w ω * f (path ω) =
        (∑ ω ∈ cell, w ω) * ∑ x, q (coord x) * r x * f x := by
    rw [← sum_fiberwise cell path, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← mul_assoc, ← hpath x, sum_mul]
    refine sum_congr rfl fun ω hω => ?_
    rw [(mem_filter.mp hω).2]
  have regroup (u : E → ℝ) (f : X → ℝ) :
      ∑ e, u e * (∑ x with coord x = e, f x) = ∑ x, u (coord x) * f x := by
    rw [← sum_fiberwise univ coord (fun x => u (coord x) * f x)]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2]
  have norm (u) (hu : u ∈ Q) : ∑ e, u e * p e = 1 :=
    (regroup u r).trans (valid u hu)
  have pl (e : E) : 0 ≤ p e := sum_nonneg fun x _ => hr x
  have ll (e : E) : 0 ≤ ℓ e :=
    sum_nonneg fun x _ => mul_nonneg (hr x) (hl x).1
  refine ⟨?_,norm,nz q hq,?_,?_,?_⟩
  · intro e
    obtain ⟨u,hu,he⟩ := witness e
    refine ⟨ll e, sum_le_sum (fun x _ => mul_le_of_le_one_right (hr x) (hl x).2), ?_⟩
    have le := single_le_sum (f := fun a => u a*p a)
        (fun a _ => mul_nonneg (nz u hu a) (pl a)) (mem_univ e)
    rwa [norm u hu, he, one_mul] at le
  · intro k e
    cases k
    · exact ll e
    · exact pl e
  · intro k e
    let f := fun x => if k then (1:ℝ) else loss x
    have vk : v k e = ∑ x with coord x = e, r x * f x := by
      cases k <;> simp [v,p,ℓ,f]
    let F := fun x => if coord x = e then f x else 0
    have cond : (∑ x, q (coord x) * r x * F x) = q e * v k e := by
      rw [vk, mul_sum, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      unfold F
      by_cases h : coord x = e
      · rw [if_pos h,if_pos h,h,mul_assoc]
      · simp [h]
    change (∑ ω ∈ cell, w ω * F (path ω)) = _
    rw [law F,cond,sum_mul]
  · have eq := regroup q (fun x => r x * loss x)
    simp only [← mul_assoc] at eq
    rw [law loss,← eq,sum_mul]

end AdaptiveFTRL.Foundations.Prefix
