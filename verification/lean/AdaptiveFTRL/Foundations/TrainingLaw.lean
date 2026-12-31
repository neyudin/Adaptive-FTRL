import Mathlib

namespace AdaptiveFTRL.Foundations.TrainingLaw
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 6000
open Finset
open scoped Classical

/- The training probability space in the analysis of the unit prior.
   A tape records the terminal history of each episode. The policy q₀
   and coefficients v₀ may use any functions of the earlier tape entries,
   so this also covers decision rules using only each player's private
   record. k = true denotes reach, k = false denotes expected loss.
   The one-episode law has the product form derived in PlayLaw.lean,
   with unit mass for a player who has no retained coordinates. The
   only moment input concerns a single episode played at a fixed pair
   of plans. The conclusion constructs the joint law by multiplication,
   removes the zero-mass tapes, and proves normalization, predictability
   and the conditional identities for all history cells. In particular
   the outcomes across episodes need not be independent. -/
theorem result {E Z : Type} [Fintype E] [Fintype Z] [Inhabited Z] [DecidableEq E]
    (T : ℕ) (K : Fin 2 → ℕ)
    (Q : (i : Fin 2) → Set (Fin (K i) × E → ℝ))
    (ix : (i : Fin 2) → Z → Option (Fin (K i) × E)) (chance : Z → ℝ)
    (pick : (i : Fin 2) → Fin (K i) → Z → E)
    (loss : (i : Fin 2) → Fin (K i) → Z → ℝ)
    (q₀ : (i : Fin 2) → ℕ → (Fin T → Option Z) → Fin (K i) × E → ℝ)
    (v₀ : Bool → (i : Fin 2) → ℕ → (Fin T → Option Z) → Fin (K i) × E → ℝ)
    (feas : ∀ i t, t ≤ T → ∀ σ, q₀ i t σ ∈ Q i)
    (box : ∀ i u, u ∈ Q i → ∀ e, 0 ≤ u e)
    (cn : ∀ z, 0 ≤ chance z)
    (norm : ∀ u ∈ Q 0, ∀ v ∈ Q 1,
      ∑ z, chance z * (ix 0 z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) v = 1) :
    let S := Fin T → Option Z
    let P := fun t (σ : S) z =>
      chance z * (ix 0 z).elim (1:ℝ) (q₀ 0 t σ) * (ix 1 z).elim (1:ℝ) (q₀ 1 t σ)
    (∀ i (k : Bool) h e t, t < T → ∀ σ,
       (∑ z, P t σ z * (if pick i h z = e then (if k then (1:ℝ) else loss i h z) else 0)) =
         q₀ i t σ (h,e) * v₀ k i t σ (h,e)) →
    let Tape := Fin T → Z
    let past := fun t (x : Tape) j => if j.val < t then some (x j) else none
    let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else default
    let wt := fun n (x : Tape) => ∏ t ∈ range n, P t (past t x) (draw t x)
    let Ω := {x : Tape // 0 < wt T x}
    let w := fun ω : Ω => wt T ω.val
    let hist := fun t (ω : Ω) => past t ω.val
    let a := fun i (ω : Ω) t h => pick i h (draw t ω.val)
    let z := fun i (ω : Ω) t h => loss i h (draw t ω.val)
    let q := fun i (ω : Ω) t => q₀ i t (hist t ω)
    let v := fun k i (ω : Ω) t => v₀ k i t (hist t ω)
    (∀ ω, 0 < w ω) ∧ (∑ ω, w ω = 1) ∧
    (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ r < t, hist r ω = hist r η ∧
       ∀ i, ∀ h, a i ω r h = a i η r h ∧ z i ω r h = z i η r h) ∧
    (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ i k e,
       q i ω t e = q i η t e ∧ v k i ω t e = v k i η t e) ∧
    (∀ t < T, ∀ σ : S, ∀ F : Z → ℝ,
       (∑ ω with hist t ω = σ, w ω * F (draw t ω.val)) =
       (∑ ω with hist t ω = σ, w ω) * ∑ y, P t σ y * F y) ∧
    (∀ i k h e t, t < T → ∀ σ,
       (∑ ω with hist t ω = σ, w ω * (if a i ω t h = e then (if k then (1:ℝ) else z i ω t h) else 0)) =
       ∑ ω with hist t ω = σ, w ω * (q i ω t (h,e) * v k i ω t (h,e))) := by
  intro S P moment Tape past draw wt Ω w hist a z q v
  have pn (t) (ht : t < T) (σ y) : 0 ≤ P t σ y := by
    have nonneg (i) : 0 ≤ (ix i y).elim (1:ℝ) (q₀ i t σ) := by
      cases ix i y with
      | none => exact zero_le_one
      | some e => exact box i _ (feas i t ht.le σ) e
    exact mul_nonneg (mul_nonneg (cn y) (nonneg 0)) (nonneg 1)
  have ps (t) (ht : t < T) (σ) : (∑ y, P t σ y) = 1 :=
    norm _ (feas 0 t ht.le σ) _ (feas 1 t ht.le σ)
  have pos (x : Tape) : 0 ≤ wt T x :=
    prod_nonneg (fun t ht => pn t (mem_range.mp ht) _ _)
  let C := (Fintype.card Z : ℝ)
  have cp : 0 < C := by unfold C; exact_mod_cast (Fintype.card_pos (α:=Z))
  let rep := fun (t : Fin T) (x : Tape) (y : Z) => Function.update x t y
  have old (t : Fin T) (x : Tape) (y) (r : ℕ) (le : r ≤ t.val) :
      past r (rep t x y) = past r x := by
    funext j
    by_cases h : j.val < r
    · have ne : j ≠ t := fun jt => by rw [jt] at h; omega
      simp only [past,rep,Function.update_apply,ne,if_false]
    · simp [past,h]
  have before (t : Fin T) (x : Tape) (y) (r : ℕ) (lt : r < t.val) :
      draw r (rep t x y) = draw r x := by
    have hr : r < T := lt.trans t.isLt
    have ne : (⟨r,hr⟩:Fin T) ≠ t := fun eq => by
      have e : r = t.val := congrArg Fin.val eq
      omega
    simp [draw,hr,rep,ne]
  have frozen (t : Fin T) (x : Tape) (y) :
      wt t.val (rep t x y) = wt t.val x := by
    apply prod_congr rfl
    intro r hr
    rw [old t x y r (mem_range.mp hr).le,before t x y r (mem_range.mp hr)]
  have now (t : Fin T) (x : Tape) (y) : draw t.val (rep t x y) = y := by
    simp [draw,t.isLt,rep]
  have exchange (t : Fin T) (f : Tape → ℝ) :
      C * ∑ x, f x = ∑ x, ∑ y : Z, f (rep t x y) := by
    let g := fun p : Tape × Z => (rep t p.1 p.2, p.1 t)
    have inv : Function.Involutive g := by
      rintro ⟨x,y⟩
      simp [g,rep]
    have eq := Fintype.sum_equiv (inv.toPerm g) (fun p => f (rep t p.1 p.2))
      (fun p => f p.1) (fun _ => rfl)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
    simpa only [C,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using eq.symm
  have one (t : Fin T) (f : Tape → ℝ) :
      C * ∑ x, wt (t.val+1) x * f x =
        ∑ x, wt t.val x * ∑ y, P t.val (past t.val x) y * f (rep t x y) := by
    rw [exchange t]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    have upd (u : Tape) : wt (t.val+1) u = wt t.val u * P t.val (past t.val u) (draw t.val u) :=
      prod_range_succ _ _
    rw [upd,frozen,old t x y _ le_rfl,now,mul_assoc]
  have projection (s : ℕ) (hs : s ≤ T) (f : Tape → ℝ)
      (hp : ∀ j : Fin T, s ≤ j.val → ∀ x y, f (rep j x y) = f x) :
      C^(T-s) * ∑ x, wt T x * f x = ∑ x, wt s x * f x := by
    have pastOnly (t : Fin T) (le : s ≤ t.val) :
        C * ∑ x, wt (t.val+1) x * f x = ∑ x, wt t.val x * f x := by
      rw [one t f]
      refine sum_congr rfl fun x _ => ?_
      simp only [hp t le,← sum_mul,ps _ t.isLt,one_mul]
    have aux (n) (hn : s ≤ n) (hu : n ≤ T) :
        C^(n-s) * ∑ x, wt n x * f x = ∑ x, wt s x * f x := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n le ih =>
        rw [show n+1-s=n-s+1 by omega, pow_succ,mul_assoc]
        exact (congrArg (C^(n-s)*·) (pastOnly ⟨n,hu⟩ le)).trans (ih (by omega))
    exact aux T hs le_rfl
  have full : (∑ x, wt T x) = 1 := by
    have id := projection 0 (Nat.zero_le T) (fun _ => 1) (fun _ _ _ _ => rfl)
    apply mul_left_cancel₀ (pow_pos cp T).ne'
    have raw (x) : wt 0 x = 1 := by simp [wt]
    simpa only [Nat.sub_zero,mul_one,raw,sum_const,card_univ,nsmul_eq_mul,Tape,
       Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,C] using id
  have support (f : Tape → ℝ) :
      ∑ ω, w ω * f ω.val = ∑ x, wt T x * f x := by
    have eq := Fintype.sum_subtype_add_sum_subtype (fun x => 0 < wt T x) (fun x => wt T x * f x)
    have zero : ∑ x : {x : Tape // ¬0 < wt T x}, wt T x.val * f x.val = 0 := by
      refine sum_eq_zero fun x _ => ?_
      exact mul_eq_zero_of_left (le_antisymm (not_lt.mp x.property) (pos x.val)) _
    rw [zero,add_zero] at eq
    exact eq
  have cell (t : ℕ) (lt : t < T) (σ : S) (F : Z → ℝ) :
      (∑ ω with hist t ω = σ, w ω * F (draw t ω.val)) =
       (∑ ω with hist t ω = σ, w ω) * ∑ y, P t σ y * F y := by
    let j : Fin T := ⟨t,lt⟩
    let b := ∑ y, P t σ y * F y
    let f := fun x => if past t x = σ then F (draw t x) else 0
    let g := fun x => if past t x = σ then b else 0
    have localEq (x) :
        ∑ y, P t (past t x) y * f (rep j x y) =
        ∑ y, P t (past t x) y * g (rep j x y) := by
      have stable (y) : past t (rep j x y) = past t x := old j x y t le_rfl
      have present (y) : draw t (rep j x y) = y := now j x y
      simp only [f,g,stable,present]
      by_cases h : past t x = σ
      · simp only [h,if_true,← sum_mul,ps t lt,one_mul]
        rfl
      · simp [h]
    have fixed : ∑ x, wt (t+1) x * f x = ∑ x, wt (t+1) x * g x := by
      apply mul_left_cancel₀ cp.ne'
      refine (one j f).trans (Eq.trans ?_ (one j g).symm)
      refine sum_congr rfl fun x _ => ?_
      exact congrArg (wt t x * ·) (localEq x)
    have first := projection (t+1) lt f (by
      intro r le x y
      unfold f
      rw [old r x y t (by omega),before r x y t le])
    have second := projection (t+1) lt g (by
      intro r le x y
      unfold g
      rw [old r x y t (by omega)])
    have terminal := mul_left_cancel₀ (pow_pos cp (T-(t+1))).ne'
      (first.trans (fixed.trans second.symm))
    have top := (support f).trans (terminal.trans (support g).symm)
    rw [sum_mul]
    simpa only [sum_filter,f,g,hist,b,mul_ite,mul_zero] using top
  refine ⟨fun ω => ω.property,?_,?_,?_,cell,?_⟩
  · simpa only [mul_one] using (support (fun _ => 1)).trans
      (by simpa only [mul_one] using full)
  · intro t lt ω η same r hr
    have earlier (j : Fin T) (hj : j.val < t) : ω.val j = η.val j := by
      have eq := congrFun same j
      simpa only [hist,past,if_pos hj,Option.some.injEq] using eq
    have atR : draw r ω.val = draw r η.val := by
      have le := hr.trans lt
      simp only [draw,dif_pos le, earlier ⟨r,le⟩ hr]
    constructor
    · funext j
      by_cases jh : j.val < r
      · simp only [hist,past,earlier j (jh.trans hr)]
      · simp [hist,past,jh]
    · intro i h
      simp only [a,z,atR,and_self]
  · intro t _ ω η same i k e
    simp only [q,v,same,and_self]
  · intro i k h e t lt σ
    let F := fun y => if pick i h y = e then (if k then (1:ℝ) else loss i h y) else 0
    refine (cell t lt σ F).trans ?_
    unfold F
    rw [moment i k h e t lt σ,sum_mul]
    refine sum_congr rfl fun ω hω => ?_
    rw [← (mem_filter.mp hω).2]

end AdaptiveFTRL.Foundations.TrainingLaw
