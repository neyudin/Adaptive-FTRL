import Mathlib

namespace AdaptiveFTRL.Foundations.RadiusProduct
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 9800
open Finset
open scoped Classical

/- Theorem 24. Both players' chains form a product tree with deterministic
   transitions. At each depth the joint mass factors into the two private
   masses. A plan that always follows the designated chain is a best
   response for the maximizing player, and likewise for the minimizer. -/
theorem result (H : ℕ) (_hH : 0 < H) :
    ∀ (E : Bool → Type) (level : ∀ i, ℕ → Finset (E i)) (prev : ∀ i, E i → E i)
      (live : ∀ i, ℕ → E i) (Q : ∀ i, Set (E i → ℝ)) (π : ∀ i, (E i → ℝ) → E i → ℝ)
      (f : ∀ i, E i → ℝ) (row : Fin H → Prop),
    (∀ i t, t ≤ H → live i t ∈ level i t) →
    let law := fun i (g : E i → ℝ) => Nat.rec (motive := fun _ => E i → ℝ)
      (fun _ => 1) (fun _ prevLaw e => prevLaw (prev i e) * g e)
    let ok := fun i g => ∀ j : Fin H,
      (∑ e ∈ level i (j.val+1), law i g (j.val+1) e) = 1 ∧
      law i g (j.val+1) (live i (j.val+1)) ∈ Set.Icc (0:ℝ) 1
    (∀ i u, u ∈ Q i → ok i (π i u)) →
    (∀ i, ∃ u ∈ Q i, ∀ j : Fin H, law i (π i u) (j.val+1) (live i (j.val+1)) = 1) →
    (∀ i, ok i (f i)) →
    let Z := ℕ × E false × E true
    let nodes := fun t => ((level false t) ×ˢ (level true t)).image (fun x => (t,x))
    let up := fun z : Z => (z.1-1, prev false z.2.1, prev true z.2.2)
    let reward := fun z : Z =>
      if h : z.1 - 1 < H then
        if row ⟨z.1 - 1,h⟩ then if z.2.1 = live false z.1 then (1:ℝ) else 0
        else if z.2.2 = live true z.1 then 0 else 1
      else 0
    let payoff := fun (a : E false → ℝ) (b : E true → ℝ) =>
      let joint := Nat.rec (motive := fun _ => Z → ℝ) (fun _ => (1:ℝ)) (fun _ prevLaw z =>
        prevLaw (up z) * a z.2.1 * b z.2.2 * 1)
      ∑ h : Fin H, ∑ z ∈ nodes (h.val+1), joint (h.val+1) z * reward z
    (∑ j : Fin H, (1 - if row j then law false (f false) (j.val+1) (live false (j.val+1))
        else law true (f true) (j.val+1) (live true (j.val+1)))) ≤
      sSup ((fun x => payoff (π false x) (f true)) '' Q false) -
      sInf ((fun y => payoff (f false) (π true y)) '' Q true) := by

  intro E level prev live Q π f row hlive law ok feasible pure hf Z nodes up reward payoff
  let val := fun i g (j : Fin H) => law i g (j.val+1) (live i (j.val+1))
  have reduced (a b) (ha : ok false a) (hb : ok true b) :
      payoff a b = ∑ j : Fin H, if row j then val false a j else 1 - val true b j := by
    let joint := Nat.rec (motive := fun _ => Z → ℝ) (fun _ => (1:ℝ)) (fun _ prevLaw z =>
        prevLaw (up z) * a z.2.1 * b z.2.2 * 1)
    have factor (t) (x : E false) (y : E true) :
        joint t (t,x,y) = law false a t x * law true b t y := by
      induction t generalizing x y with
      | zero => exact (one_mul (1:ℝ)).symm
      | succ t ih =>
        change joint t (t,prev false x,prev true y) * a x * b y * 1 =
          law false a t (prev false x) * a x * (law true b t (prev true y) * b y)
        rw [ih]
        ring
    change (∑ j : Fin H, ∑ z ∈ nodes (j.val+1), joint (j.val+1) z * reward z) = _
    refine sum_congr rfl ?_
    intro j _
    let t := j.val+1
    let p := law false a t
    let q := law true b t
    have ps : ∑ x ∈ level false t, p x = 1 := (ha j).1
    have qs : ∑ y ∈ level true t, q y = 1 := (hb j).1
    have rl : live false t ∈ level false t := hlive false t j.isLt
    have cl : live true t ∈ level true t := hlive true t j.isLt
    have value (x : E false) (y : E true) :
        reward (t,x,y) = if row j then if x = live false t then (1:ℝ) else 0
          else if y = live true t then 0 else 1 := by
      simp only [reward,t,Nat.add_sub_cancel,j.isLt,dif_pos,Fin.eta]
    have inj : Function.Injective (fun w : E false × E true => (t,w)) :=
      fun x y h => congrArg Prod.snd h
    change (∑ z ∈ ((level false t) ×ˢ (level true t)).image (fun w => (t,w)),
      joint t z * reward z) = _
    rw [sum_image inj.injOn,sum_product]
    by_cases h : row j
    · rw [if_pos h]
      have one (x : E false) :
          (∑ y ∈ level true t, joint t (t,x,y) * reward (t,x,y)) =
            if x = live false t then p x else 0 := by
        simp_rw [factor,value,if_pos h]
        by_cases hit : x = live false t
        · simp only [if_pos hit,mul_one]
          rw [← mul_sum,show (∑ y ∈ level true t, law true b t y) = 1 from qs,mul_one]
        · simp only [if_neg hit,mul_zero,sum_const_zero]
      simp_rw [one]
      exact (sum_ite_eq' _ _ p).trans (if_pos rl)
    · rw [if_neg h]
      have one (x : E false) :
          (∑ y ∈ level true t, joint t (t,x,y) * reward (t,x,y)) =
            p x * (1-q (live true t)) := by
        calc
          _ = ∑ y ∈ level true t, (p x * q y - p x * (if y = live true t then q y else 0)) := by
            refine sum_congr rfl ?_
            intro y _
            simp only [factor t x y,value x y,if_neg h]
            by_cases hit : y = live true t
            · rw [if_pos hit,if_pos hit,mul_zero,sub_self]
            · rw [if_neg hit,if_neg hit,mul_one,mul_zero,sub_zero]
          _ = _ := by
            rw [sum_sub_distrib,← mul_sum,← mul_sum,qs,sum_ite_eq',if_pos cl,mul_sub]
      simp_rw [one]
      rw [← sum_mul,ps,one_mul]
  obtain ⟨x,hx,ax⟩ := pure false
  obtain ⟨y,hy,ay⟩ := pure true
  let upper := fun u => payoff (π false u) (f true)
  let lower := fun v => payoff (f false) (π true v)
  have maxi : IsGreatest (upper '' Q false) (upper x) := by
    refine ⟨Set.mem_image_of_mem _ hx,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    unfold upper
    rw [reduced _ _ (feasible false _ hu) (hf true), reduced _ _ (feasible false _ hx) (hf true)]
    apply sum_le_sum
    intro j _
    by_cases h : row j
    · rw [if_pos h,if_pos h,show val false (π false x) j = 1 from ax j]
      exact (feasible false _ hu j).2.2
    · rw [if_neg h,if_neg h]
  have mini : IsLeast (lower '' Q true) (lower y) := by
    refine ⟨Set.mem_image_of_mem _ hy,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    unfold lower
    rw [reduced _ _ (hf false) (feasible true _ hy), reduced _ _ (hf false) (feasible true _ hv)]
    apply sum_le_sum
    intro j _
    by_cases h : row j
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,show val true (π true y) j = 1 from ay j]
      exact sub_le_sub_left (feasible true _ hv j).2.2 _
  change _ ≤ sSup (upper '' Q false) - sInf (lower '' Q true)
  rw [maxi.csSup_eq,mini.csInf_eq]
  unfold upper lower
  rw [reduced _ _ (feasible false _ hx) (hf true),
      reduced _ _ (hf false) (feasible true _ hy), ← sum_sub_distrib]
  apply le_of_eq
  refine sum_congr rfl ?_
  intro j _
  unfold val
  by_cases h : row j
  · rw [if_pos h,if_pos h,if_pos h,ax j]
  · rw [if_neg h,if_neg h,if_neg h,ay j,sub_self,sub_zero]

end AdaptiveFTRL.Foundations.RadiusProduct
