import Mathlib

namespace AdaptiveFTRL.Foundations.LikelihoodSearch
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8000
open Finset MeasureTheory
open Real (log)
open scoped Classical

/- Theorem 18, intermediate accuracies. On any transcript avoiding a
   target arm, the null game and its alternative have identical weights.
   Under the null at most T arms are played, and at most one more arm can
   receive strictly more than half of the terminal recommendation mass.
   Summing over alternatives bounds the success probabilities by T+1.
   The seed has an arbitrary probability law. -/
theorem result {Z S : Type} [Fintype Z] [Nonempty Z] [MeasurableSpace S]
    (k T : ℕ) (hk : 2 ≤ k)
    (ε d δ : ℝ) (_he : 0 < ε) (_hd : 0 < d) (_he' : ε < d / 2)
    (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (r : Z → Fin k)
    (P : Option (Fin k) → S → ℕ → (Fin T → Option Z) → Z → ℝ)
    (nn : ∀ i s t, t < T → ∀ σ y, 0 ≤ P i s t σ y)
    (norm : ∀ i s t, t < T → ∀ σ, ∑ y, P i s t σ y = 1)
    (factor : ∀ j s t, t < T → ∀ σ y, r y ≠ j →
      P (some j) s t σ y = P none s t σ y)
    (out : S → (Fin T → Z) → Fin k → ℝ)
    (hn : ∀ s x j, 0 ≤ out s x j) (hs : ∀ s x, ∑ j, out s x j ≤ 1) :
    let past := fun (t : ℕ) (x : Fin T → Z) (j : Fin T) => if j.val < t then some (x j) else none
    let wt := fun i s (x : Fin T → Z) => ∏ t : Fin T, P i s t.val (past t.val x) (x t)
    let fail := fun j s => ∑ x, if out s x j ≤ 1/2 then wt (some j) s x else 0
    ∀ risk : Fin k → S → ℝ, (∀ j s, fail j s ≤ risk j s) →
    (∀ j, Integrable (risk j) μ) → (∀ j, (∫ s, risk j s ∂μ) ≤ δ) →
    3 * ((k:ℝ)-1) / 4 ≤ (T:ℝ) := by
  clear _he _hd _he' _hδ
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
  have nw : ∑ x, w x = 1 := total (fun _ => none)
  have wp (x : Ω) : 0 ≤ w x := prod_nonneg fun t _ => nn _ _ _ t.isLt _ _
  let played (x : Ω) := univ.image (fun t => r (x t))
  let heavy (x : Ω) := univ.filter (fun j => 1/2 < out s x j)
  let missed (x : Ω) := (univ : Finset (Fin k)) \ (played x ∪ heavy x)
  have count (x : Ω) : (k:ℝ) - T - 1 ≤ (missed x).card := by
    have cp : (played x).card ≤ T := card_image_le.trans (by simp)
    have ch : (heavy x).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra e
      have l := (mem_filter.mp hi).2
      have r' := (mem_filter.mp hj).2
      have a : ∑ l ∈ ({i,j} : Finset (Fin k)), out s x l ≤ ∑ l, out s x l :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => hn s x l)
      rw [sum_pair e] at a
      linarith only [l,r',a,hs s x]
    have cu := card_union_le (played x) (heavy x)
    have eq : (missed x).card = k - (played x ∪ heavy x).card := by
      unfold missed
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have step : k ≤ (missed x).card + T + 1 := by omega
    have step' : (k:ℝ) ≤ (missed x).card + (T:ℝ) + 1 := by exact_mod_cast step
    linarith only [step']
  have bound (x : Ω) : ((k:ℝ) - T - 1) * w x ≤
      ∑ j, if out s x j ≤ 1/2 then wt (some j) s x else 0 := by
    calc
      _ ≤ ((missed x).card : ℝ) * w x := mul_le_mul_of_nonneg_right (count x) (wp x)
      _ = ∑ _j ∈ missed x, w x := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ j ∈ missed x, if out s x j ≤ 1/2 then wt (some j) s x else 0 := by
        apply sum_congr rfl
        intro j hj
        have miss := (mem_sdiff.mp hj).2
        have untried (t : Fin T) : r (x t) ≠ j := by
          intro h
          apply miss
          exact mem_union_left _ (mem_image.mpr ⟨t,mem_univ _,h⟩)
        have notHeavy : out s x j ≤ 1/2 := by
          apply le_of_not_gt
          intro h
          apply miss
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
        rw [if_pos notHeavy]
        exact prod_congr rfl fun t _ => (factor j s t.val t.isLt _ (x t) (untried t)).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro j _ _
        split
        · exact prod_nonneg fun t _ => nn _ _ _ t.isLt _ _
        · exact le_rfl
  have v := sum_le_sum (s := univ) (fun x _ => bound x)
  rw [← mul_sum,nw,mul_one,sum_comm] at v
  have hh : (k:ℝ) - T - 1 ≤ k*δ := v.trans hacc
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hk',hh,mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg (α := ℝ) k)]

end AdaptiveFTRL.Foundations.LikelihoodSearch
