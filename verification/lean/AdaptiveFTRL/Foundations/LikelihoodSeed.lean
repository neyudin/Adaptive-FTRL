import Mathlib

namespace AdaptiveFTRL.Foundations.LikelihoodSeed
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8000
open Finset MeasureTheory
open Real (log)
open scoped Classical

/- Theorem 15. An adaptive learner has an arbitrary random seed and a common
   recommendation rule on terminal-history tapes. Conditional on the seed,
   the next terminal history has a probability kernel depending on earlier
   entries. The alternatives differ in one Bernoulli transition. The proof
   derives all product normalizations, the full likelihood identity and the
   fair-coin mass at each queried arm. The seed need not be discrete.
   Any integrable upper bounds on the failure probabilities can be used,
   including the conditional risks of an excessive Nash gap. The proof
   selects a seed by averaging their sum across all alternatives. -/
theorem result {Z S : Type} [Fintype Z] [Nonempty Z] [MeasurableSpace S]
    (k T : ℕ) (hk : 2 ≤ k)
    (ε d δ : ℝ) (he : 0 < ε) (hd : 0 < d) (he' : ε ≤ d / 16)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (r : Z → Fin k) (b : Z → Bool)
    (P : Option (Fin k) → S → ℕ → (Fin T → Option Z) → Z → ℝ)
    (nn : ∀ i s t, t < T → ∀ σ y, 0 ≤ P i s t σ y)
    (norm : ∀ i s t, t < T → ∀ σ, ∑ y, P i s t σ y = 1)
    (factor : ∀ j s t, t < T → ∀ σ y, P (some j) s t σ y =
      P none s t σ y * (if r y = j then (if b y then 1+8*ε/d else 1-8*ε/d) else 1))
    (out : S → (Fin T → Z) → Fin k → ℝ)
    (hn : ∀ s x j, 0 ≤ out s x j) (hs : ∀ s x, ∑ j, out s x j ≤ 1) :
    let past := fun (t : ℕ) (x : Fin T → Z) (j : Fin T) => if j.val < t then some (x j) else none
    let wt := fun i s (x : Fin T → Z) => ∏ t : Fin T, P i s t.val (past t.val x) (x t)
    let fail := fun j s => ∑ x, if out s x j < 3/4 then wt (some j) s x else 0
    ∀ risk : Fin k → S → ℝ, (∀ j s, fail j s ≤ risk j s) →
    (∀ j, Integrable (risk j) μ) → (∀ j, (∫ s, risk j s ∂μ) ≤ δ) →
    ((k:ℝ)-1)*d^2 / (128*ε^2)* log (1/δ) ≤ (T:ℝ) := by
  have testing {Ω : Type} [Fintype Ω] (k T : ℕ) (hk : 2 ≤ k)
      (ε d δ : ℝ) (he : 0 < ε) (hd : 0 < d) (he' : ε ≤ d / 16)
      (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
      (w : Ω → ℝ) (p : Fin k → Ω → ℝ)
      (r : Ω → Fin T → Fin k) (b : Ω → Fin T → Bool)
      (out : Ω → Fin k → ℝ)
      (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
      (hpnorm : ∀ j, ∑ ω, p j ω = 1)
      (hn : ∀ ω j, 0 ≤ out ω j) (hs : ∀ ω, ∑ j, out ω j ≤ 1)
      (ratio : ∀ j ω, p j ω = w ω * ∏ t : Fin T,
        if r ω t = j then (if b ω t then 1+8*ε/d else 1-8*ε/d) else 1)
      (fair : ∀ (t : Fin T) (j : Fin k),
        (∑ ω, if r ω t = j ∧ b ω t = true then w ω else 0) =
        (∑ ω, if r ω t = j ∧ b ω t = false then w ω else 0))
      (accuracy : (∑ j, ∑ ω, if out ω j < 3/4 then p j ω else 0) ≤ k*δ) :
      ((k:ℝ)-1)*d^2 / (128*ε^2)* log (1/δ) ≤ (T:ℝ) := by
    let z := 8*ε/d
    let R := fun t ω => if b ω t then 1+z else 1-z
    let u := fun j t ω => if r ω t = j then R t ω else 1
    let L := fun j ω => ∏ t : Fin T, u j t ω
    let fail := fun j => ∑ ω, if out ω j < 3/4 then w ω * L j ω else 0
    have law (j : Fin k) (ω : Ω) : p j ω = w ω * L j ω := ratio j ω
    have hacc : ∑ j, fail j ≤ k*δ := by
      simpa only [fail,law] using accuracy
    have zp : 0 < z := by dsimp [z]; positivity
    have zsmall : z ≤ 1 / 2 := (div_le_iff₀ hd).mpr (by linarith)
    have rp (j : Fin k) (t : Fin T) (ω : Ω) : 0 < u j t ω := by
      unfold u R
      split_ifs <;> linarith
    have lp (j : Fin k) (ω : Ω) : 0 < L j ω :=
      Finset.prod_pos fun i _ => rp j i ω
    have norm (j : Fin k) : ∑ ω, w ω * L j ω = 1 := by
      simpa only [law] using hpnorm j
    have one (t : Fin T) (ω : Ω) : ∑ j : Fin k, log (u j t ω) = log (R t ω) := by
      have e (j : Fin k) : log (u j t ω) = if r ω t = j then log (R t ω) else 0 := by
        by_cases hj : r ω t = j <;> simp [u,hj]
      simp only [e, sum_ite_eq, mem_univ, if_true]
    have ltape (ω : Ω) : ∑ j : Fin k, log (L j ω) = ∑ t : Fin T, log (R t ω) := by
      have e (j : Fin k) : log (L j ω) = ∑ t : Fin T, log (u j t ω) :=
        Real.log_prod fun t _ => (rp j t ω).ne'
      simp only [e]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => one t ω
    have p1 : 0 < 1-z := by linarith
    have p2 : 0 < 1+z := by positivity
    have balance (t : Fin T) :
        (∑ ω, if b ω t = true then w ω else 0) =
        (∑ ω, if b ω t = false then w ω else 0) := by
      have split (a : Bool) (ω : Ω) :
          (if b ω t = a then w ω else 0) =
          ∑ j : Fin k, if r ω t = j ∧ b ω t = a then w ω else 0 := by
        by_cases e : b ω t = a <;> simp [e]
      simp only [split]
      rw [sum_comm,sum_comm (s := (univ : Finset Ω))]
      exact sum_congr rfl fun j _ => fair t j
    have flog (t : Fin T) :
        ∑ ω, w ω * log (R t ω) = log (1-z^2)/2 := by
      let m := fun a => ∑ ω, if b ω t = a then w ω else 0
      have pair : m true = m false := balance t
      have total : m true + m false = 1 := by
        unfold m
        rw [← sum_add_distrib,← hnorm]
        exact sum_congr rfl fun ω _ => by cases b ω t <;> simp
      have val : m true = 1/2 := by linarith
      have ev : ∑ ω, w ω * log (R t ω) =
          m true * log (1+z) + m false * log (1-z) := by
        unfold m
        rw [sum_mul,sum_mul,← sum_add_distrib]
        apply sum_congr rfl
        intro ω _
        cases h : b ω t <;> simp [R,h]
      rw [ev,←pair,val,show 1-z^2=(1-z)*(1+z) by ring,Real.log_mul p1.ne' p2.ne']
      ring
    let D := fun j => ∑ ω, w ω * log (L j ω)
    have agg : ∑ j, D j = T * (log (1-z^2)/2) := by
      unfold D
      rw [sum_comm]
      simp only [← mul_sum, ltape]
      simp only [mul_sum]
      rw [sum_comm]
      exact (sum_congr rfl (fun t _ => flog t)).trans
        (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
    -- Variational testing argument, applied to each alternative.
    let M := log (1/δ)
    have plus : 0 < 1 / δ := by positivity
    have high : 8 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
    have hm : 0 ≤ M := Real.log_nonneg (by linarith)
    have h2 : 3 * log 2 ≤ M := by
      have a := Real.log_le_log (x := (2:ℝ)^3) (by norm_num)
        (show (2:ℝ)^3 ≤ 1/δ by rw [show (2:ℝ)^3 = 8 by norm_num]; exact high)
      rw [Real.log_pow] at a
      rw [show ((3:ℕ):ℝ) = 3 by norm_num] at a
      exact a
    let bad := fun j ω => out ω j < 3/4
    let score := fun j ω => if bad j ω then M else 0
    let B := fun j => ∑ ω, w ω * score j ω
    have test (j : Fin k) : D j + B j ≤ log 2 - 1/2 + fail j / (2*δ) := by
      have point (ω : Ω) :
          w ω * log (L j ω) + w ω * score j ω ≤
          w ω * log 2 + w ω * L j ω / 2 +
            (if bad j ω then w ω * L j ω else 0) / (2*δ) - w ω := by
        have l := lp j ω
        have h := hw ω
        by_cases fail : bad j ω
        · have a := Real.log_le_sub_one_of_pos
            (show 0 < L j ω*(1/δ)/2 by positivity)
          rw [Real.log_div (by positivity) (by norm_num),Real.log_mul l.ne' plus.ne'] at a
          have aa := mul_le_mul_of_nonneg_left a h
          have b : w ω * (L j ω*(1/δ)/2 - 1) = w ω * L j ω / (2*δ) - w ω := by ring
          rw [b] at aa
          simp only [score,fail,if_true,M]
          linarith [mul_nonneg h l.le]
        · have a := Real.log_le_sub_one_of_pos (show 0 < L j ω/2 by positivity)
          rw [Real.log_div l.ne' (by norm_num)] at a
          simp only [score,fail,if_false,mul_zero,zero_div]
          linarith [mul_le_mul_of_nonneg_left a h]
      have a := sum_le_sum (s := univ) (fun ω _ => point ω)
      simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul,
        hnorm,norm j] at a
      unfold D B fail
      unfold bad at a
      linarith only [a]
    -- At most one coordinate of the recommendation can carry mass ≥ 3/4.
    have count (ω : Ω) : ((k:ℝ)-1) * M ≤ ∑ j, score j ω := by
      have low (j : Fin k) (h : ¬bad j ω) : 3/4 ≤ out ω j := le_of_not_gt h
      by_cases heavy : ∃ j, ¬bad j ω
      · obtain ⟨i,hi⟩ := heavy
        have eval' (j : Fin k) : score j ω = M - (if i = j then M else 0) := by
          by_cases ij : i = j
          · subst j; simp [score,hi]
          have hj : bad j ω := by
            by_contra n
            have a : ∑ l ∈ ({i,j} : Finset (Fin k)), out ω l ≤ ∑ l, out ω l :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => hn ω l)
            rw [sum_pair ij] at a
            have := hs ω
            linarith [low i hi,low j n]
          simp [score,ij,hj]
        simp only [eval',sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
          sum_ite_eq,mem_univ,if_true]
        exact le_of_eq (by ring)
      · have a : ∀ j, bad j ω := by simpa using heavy
        simp only [score,a,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        linarith
    have count' : ((k:ℝ)-1) * M ≤ ∑ j, B j := by
      have a := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (count ω) (hw ω))
      unfold B
      rw [sum_comm]
      simpa only [← sum_mul, hnorm, one_mul, ← mul_sum] using a
    have sumtest := sum_le_sum (s := univ) (fun j _ => test j)
    rw [sum_add_distrib, agg, sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sumtest
    have failB : (∑ j, fail j) / (2*δ) ≤ (k:ℝ)/2 :=
      (div_le_iff₀ (by positivity)).mpr (by rw [show (k:ℝ)/2*(2*δ) = k*δ by ring]; exact hacc)
    -- Exact numerical constants.
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have info : ((k:ℝ)-1) * M ≤ 3 * T * (-log (1-z^2)/2) := by
      linarith only [sumtest, failB, count', mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (sub_nonneg.mpr hk') hm]
    have zsq : z^2 ≤ 1 / 4 := by nlinarith
    have pos : 0 < 1-z^2 := by linarith
    have dkl : -log (1-z^2)/2 ≤ (2/3)*z^2 := by
      have q := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
      rw [Real.log_inv] at q
      have a : (1-z^2)⁻¹ ≤ 1+(4/3)*z^2 := by
        rw [← one_div,div_le_iff₀ pos]
        linarith [mul_nonneg (sub_nonneg.mpr zsq) (sq_nonneg z)]
      linarith
    have tot := info.trans (mul_le_mul_of_nonneg_left dkl (by positivity))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have t := mul_le_mul_of_nonneg_right tot (sq_nonneg d)
    have e : 3 * T * (2/3*z^2) * d^2 = T * (128*ε^2) := by
      unfold z
      field_simp
      ring
    rw [e] at t
    change ((k:ℝ)-1)*d^2 * M ≤ (T:ℝ) * (128*ε^2)
    linarith only [t]

  intro past wt fail risk major hint accuracy
  have int : Integrable (fun s => ∑ j, risk j s) μ :=
    integrable_finsetSum univ (fun j _ => hint j)
  obtain ⟨s,hseed⟩ := exists_le_integral int
  have hacc : (∑ j, fail j s) ≤ k*δ := by
    refine le_trans (sum_le_sum (s := univ) (fun j _ => major j s)) (le_trans hseed ?_)
    rw [integral_finsetSum univ (fun j _ => hint j)]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      using sum_le_sum (s := univ) (fun j _ => accuracy j)
  let Ω := Fin T → Z
  let W := fun (q : ℕ → Option (Fin k)) (ω : Ω) =>
    ∏ t : Fin T, P (q t.val) s t.val (past t.val ω) (ω t)
  have total (q : ℕ → Option (Fin k)) : (∑ ω, W q ω) = 1 := by
    let _ : Inhabited Z := Classical.inhabited_of_nonempty inferInstance
    let Tape := Fin T → Z
    let K := fun t => P (q t) s t
    let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else default
    let wt := fun n (x : Tape) => ∏ t ∈ range n, K t (past t x) (draw t x)
    have ps (t) (ht : t < T) (σ) : (∑ y, K t σ y) = 1 :=
      norm _ s t ht σ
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
          ∑ x, wt t.val x * ∑ y, K t.val (past t.val x) y * f (rep t x y) := by
      rw [exchange t]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      have upd (u : Tape) : wt (t.val+1) u = wt t.val u * K t.val (past t.val u) (draw t.val u) :=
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
    refine (sum_congr rfl ?_).trans full
    intro x _
    unfold wt
    rw [Finset.prod_range]
    exact prod_congr rfl fun t _ => by simp [K,draw,t.isLt]
  let w := W (fun _ => none)
  let p := fun j => W (fun _ => some j)
  let z := 8 * ε / d
  let rate := fun j (y : Z) => if r y = j then (if b y then 1+z else 1-z) else 1
  have ratio (j : Fin k) (ω : Ω) :
      p j ω = w ω * ∏ t : Fin T, rate j (ω t) := by
    unfold p w W
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun t _ => factor j s t.val t.isLt _ _
  have balanced (t : Fin T) (j : Fin k) :
      (∑ ω : Ω, if r (ω t) = j ∧ b (ω t) = true then w ω else 0) =
      (∑ ω : Ω, if r (ω t) = j ∧ b (ω t) = false then w ω else 0) := by
    -- Change a single episode's kernel, leaving all other kernels intact.
    let q := fun n : ℕ => if n = t.val then some j else none
    have single (ω : Ω) : W q ω = w ω * rate j (ω t) := by
      have step (u : Fin T) :
          P (q u.val) s u.val (past u.val ω) (ω u) =
          P none s u.val (past u.val ω) (ω u) *
            (if u = t then rate j (ω u) else 1) := by
        by_cases e : u = t
        · subst u
          rw [if_pos rfl,show q t.val = some j from if_pos rfl]
          exact factor j s _ t.isLt _ _
        · have ne : u.val ≠ t.val := fun h => e (Fin.ext h)
          simp [q,ne,e]
      unfold w W
      simp only [step,prod_mul_distrib,Finset.prod_ite_eq',mem_univ,if_true]
    have diff (ω : Ω) : W q ω - w ω = z *
        ((if r (ω t) = j ∧ b (ω t) = true then w ω else 0) -
        (if r (ω t) = j ∧ b (ω t) = false then w ω else 0)) := by
      rw [single]
      by_cases h : r (ω t) = j <;> cases b' : b (ω t) <;> simp [rate,b',h] <;> ring
    have sum := sum_congr (s₁ := univ) rfl (fun ω _ => diff ω)
    have hw : (∑ ω, w ω) = 1 := total (fun _ => none)
    rw [sum_sub_distrib,total,hw,sub_self,← mul_sum,sum_sub_distrib] at sum
    have zp : 0 < z := by unfold z; positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp sum.symm).resolve_left zp.ne')
  exact testing k T hk ε d δ he hd he' hδ hδ' w p (fun ω t => r (ω t))
    (fun ω t => b (ω t)) (out s)
    (fun ω => prod_nonneg fun t _ => nn _ _ _ t.isLt _ _)
    (total (fun _ => none)) (fun j => total (fun _ => some j)) (hn s) (hs s)
    ratio balanced hacc

end AdaptiveFTRL.Foundations.LikelihoodSeed
