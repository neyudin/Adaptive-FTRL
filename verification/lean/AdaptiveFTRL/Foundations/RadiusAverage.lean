import Mathlib

namespace AdaptiveFTRL.Foundations.RadiusAverage
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 12000
open Finset MeasureTheory
open scoped Classical

/- Averaging over hidden sequences. At each prefix, the normalized
   probabilities can depend on all earlier choices. The radius follows
   by integrating only the upper envelopes for individual sequence
   pairs, without assuming measurability of each prefix probability.
   The averaging identity holds for any widths, independently of X and Y. -/
theorem result (H _X _Y : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k l : Fin H → ℕ) (r : ℝ) :
    let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
    let p := fun (k : Fin H → ℕ) (h : Fin H) =>
      ∏ j : Fin H, if j ≤ h then 1 / ((k j : ℝ)+1) else 1
    let R := fun k l => ∑ h : Fin H, (1 - min (p k h) (p l h))
    let cut := fun (u : Fin H → ℕ) (n : ℕ) (x : P u) (j : Fin H) =>
      if j.val < n then x j else 0
    (∀ (u : Fin H → ℕ) (q : (j : Fin H) → P u → Fin (u j+1) → ℝ),
      (∀ j z, ∑ a, q j z a = 1) → ∀ j : Fin H,
        (∑ s : P u, ∏ i : Fin H, if i ≤ j then q i (cut u i.val s) (s i) else 1) =
          Fintype.card (P u) * p u j) ∧
    ∀ (a : Ω → P k → Fin H → ℝ) (b : Ω → P l → Fin H → ℝ),
      (∀ w j, (∑ s, a w s j) = Fintype.card (P k) * p k j) →
      (∀ w j, (∑ t, b w t j) = Fintype.card (P l) * p l j) →
      (∀ s t, ∃ f : Ω → ℝ, Integrable f μ ∧ (∫ w, f w ∂μ) ≤ r ∧
        ∀ w, (∑ j, (1 - if p k j ≤ p l j then a w s j else b w t j)) ≤ f w) →
      R k l ≤ r := by
  intro P p R cut
  constructor
  · intro u q hq j
    have eqcut (u : Fin H → ℕ) (n : ℕ) (x s : P u) :
        cut u n x = cut u n s ↔ ∀ i : Fin H, i.val < n → x i = s i := by
      constructor
      · intro he i hi
        simpa only [cut, hi, if_true] using congrFun he i
      · intro he
        funext i
        by_cases hi : i.val < n
        · simp [cut, hi, he i hi]
        · simp [cut, hi]
    have old (u : Fin H → ℕ) (x : P u) (j : Fin H) (b : Fin (u j + 1))
        (n : ℕ) (hn : n ≤ j.val) :
        cut u n (Function.update x j b) = cut u n x := by
      apply (eqcut _ _ _ _).mpr
      intro i hi
      exact Function.update_of_ne (by intro h; subst i; omega) _ _
    let C (j : Fin H) := (u j : ℝ) + 1
    have cp (j : Fin H) : 0 < C j := by unfold C; positivity
    let wt (n : ℕ) (x : P u) :=
      ∏ i : Fin H, if i.val < n then q i (cut u i.val x) (x i) else 1 / C i
    have initial : (∑ x : P u, wt 0 x) = 1 := by
      simp only [wt,Nat.not_lt_zero,if_false,sum_const,card_univ,nsmul_eq_mul]
      change (Fintype.card ((j : Fin H) → Fin (u j + 1)) : ℝ) * _ = _
      rw [Fintype.card_pi,Nat.cast_prod,← prod_mul_distrib]
      apply prod_eq_one
      intro i _
      simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
      exact mul_one_div_cancel (cp i).ne'
    have upd (j : Fin H) (x : P u) :
        wt (j.val+1) x = wt j.val x * (C j * q j (cut u j.val x) (x j)) := by
      have prod : C j * q j (cut u j.val x) (x j) =
          ∏ i : Fin H, if i = j then C j * q j (cut u j.val x) (x j) else 1 := by simp
      rw [prod]
      unfold wt
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases e : i = j
      · subst i
        simp only [Nat.lt_add_one,if_true,lt_self_iff_false,if_false,← mul_assoc]
        rw [one_div,inv_mul_cancel₀ (cp j).ne',one_mul]
      · have ine : i.val ≠ j.val := fun h => e (Fin.ext h)
        simp [e,show i.val < j.val+1 ↔ i.val < j.val by omega]
    have frozen (j : Fin H) (x : P u) (b : Fin (u j+1)) :
        wt j.val (Function.update x j b) = wt j.val x := by
      apply prod_congr rfl
      intro i _
      by_cases h : i.val < j.val
      · have ne : i ≠ j := by intro e; subst i; omega
        simp only [h, if_true, old u x j b _ h.le, Function.update_of_ne ne]
      · simp only [h,if_false]
    have exchange (j : Fin H) (f : P u → ℝ) :
        C j * ∑ x, f x = ∑ x, ∑ b : Fin (u j + 1), f (Function.update x j b) := by
      let g := fun z : P u × Fin (u j+1) => (Function.update z.1 j z.2, z.1 j)
      have inv : Function.Involutive g := by
        rintro ⟨x,b⟩
        simp [g]
      have eq := Fintype.sum_equiv (inv.toPerm g) (fun z => f (Function.update z.1 j z.2))
        (fun z => f z.1) (fun _ => rfl)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
      simpa only [C,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
        Fintype.card_fin,Nat.cast_add,Nat.cast_one] using eq.symm
    have advance (j : Fin H) (f : P u → ℝ) :
        (∑ x, wt (j.val+1) x * f x) =
        ∑ x, wt j.val x * ∑ b, q j (cut u j.val x) b * f (Function.update x j b) := by
      apply mul_left_cancel₀ (cp j).ne'
      rw [exchange j,mul_sum]
      apply sum_congr rfl
      intro x _
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro b _
      rw [upd,frozen,old u x j b _ le_rfl,Function.update_self]
      ring
    have preserve (n m : ℕ) (nm : n ≤ m) (mh : m ≤ H) (f : P u → ℝ)
        (hp : ∀ j : Fin H, n ≤ j.val → ∀ x b, f (Function.update x j b) = f x) :
        (∑ x, wt m x * f x) = ∑ x, wt n x * f x := by
      induction m, nm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        let j : Fin H := ⟨m,mh⟩
        rw [advance j,← ih (by omega)]
        apply sum_congr rfl
        intro x _
        simp only [hp j hm,← sum_mul,hq,one_mul]
        rfl
    have norm := preserve 0 (j.val+1) (by omega) j.isLt (fun _ => 1) (fun _ _ _ _ => rfl)
    simp only [mul_one,initial] at norm
    let preMass := fun s : P u =>
      ∏ i : Fin H, if i ≤ j then q i (cut u i.val s) (s i) else 1
    have coeff :
        (Fintype.card (P u) : ℝ) * p u j =
          ∏ i : Fin H, if i ≤ j then (1:ℝ) else C i := by
      change (Fintype.card ((i : Fin H) → Fin (u i + 1)) : ℝ) * _ = _
      unfold p
      rw [Fintype.card_pi,Nat.cast_prod,← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
      by_cases h : i ≤ j
      · rw [if_pos h,if_pos h]
        exact mul_one_div_cancel (cp i).ne'
      · rw [if_neg h,if_neg h,mul_one]
    have scale (s : P u) : preMass s = Fintype.card (P u) * p u j * wt (j.val+1) s := by
      unfold preMass wt
      rw [coeff,← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases h : i ≤ j
      · have hn : i.val < j.val+1 := Nat.lt_succ_iff.mpr h
        rw [if_pos h,if_pos h,if_pos hn,one_mul]
      · have hn : ¬ i.val < j.val+1 := fun e => h (Nat.lt_succ_iff.mp e)
        rw [if_neg h,if_neg h,if_neg hn]
        exact (mul_one_div_cancel (cp i).ne').symm
    change (∑ s, preMass s) = _
    simp_rw [scale]
    rw [← mul_sum,norm,mul_one]
  · intro a b ha hb control
    choose f integ bound dominates using control
    let A (u : Fin H → ℕ) (f : P u → ℝ) := (∑ x, f x) / Fintype.card (P u)
    have size (u : Fin H → ℕ) : 0 < (Fintype.card (P u) : ℝ) := by
      have : Nonempty (P u) := ⟨fun _ => 0⟩
      exact_mod_cast Fintype.card_pos
    have avg_const (u : Fin H → ℕ) (c : ℝ) : A u (fun _ => c) = c := by
      unfold A
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (size u).ne']
    have avg_sub (u : Fin H → ℕ) (c : ℝ) (f : P u → ℝ) :
        A u (fun z => c - f z) = c - A u f := by
      unfold A
      rw [sum_sub_distrib,sub_div,show (∑ _z : P u, c) / (Fintype.card (P u) : ℝ) = c from avg_const u c]
    have exch {ι : Type} [Fintype ι] (u : Fin H → ℕ) (F : P u → ι → ℝ) :
        A u (fun z => ∑ i, F z i) = ∑ i, A u (fun z => F z i) := by
      unfold A
      rw [sum_comm, sum_div]
    have am (w) (h) : A k (fun s => a w s h) = p k h := by
      unfold A
      rw [ha,mul_comm,mul_div_cancel_right₀ _ (size k).ne']
    have bm (w) (h) : A l (fun t => b w t h) = p l h := by
      unfold A
      rw [hb,mul_comm,mul_div_cancel_right₀ _ (size l).ne']
    let g := fun w (s : P k) (t : P l) =>
      ∑ j, (1 - if p k j ≤ p l j then a w s j else b w t j)
    have avg_gap (w : Ω) : A k (fun s => A l (fun t => g w s t)) = R k l := by
      simp only [g,exch]
      apply sum_congr rfl
      intro h _
      by_cases test : p k h ≤ p l h
      · simp only [test,if_true,avg_const,avg_sub,am,min_eq_left test]
      · simp only [test,if_false,avg_const,avg_sub,bm,min_eq_right (le_of_not_ge test)]
    have all (w : Ω) : (∑ z : P k × P l, R k l) ≤ ∑ z : P k × P l, f z.1 z.2 w := by
      have e := avg_gap w
      unfold A at e
      rw [← sum_div,div_eq_iff (size k).ne',div_eq_iff (size l).ne'] at e
      have same : (∑ z : P k × P l, g w z.1 z.2) = ∑ _z : P k × P l, R k l := by
        rw [Fintype.sum_prod_type,e,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
        ring
      rw [← same]
      exact sum_le_sum (fun z _ => dominates z.1 z.2 w)
    have total : (∑ _z : P k × P l, R k l) ≤ ∑ _z : P k × P l, r := by
      have add := integral_finsetSum (μ := μ) univ
        (f := fun z : P k × P l => f z.1 z.2) (fun z _ => integ z.1 z.2)
      have good : Integrable (fun w : Ω => ∑ z : P k × P l, f z.1 z.2 w) μ :=
        integrable_finsetSum _ (fun z _ => integ z.1 z.2)
      have h := integral_mono (integrable_const (μ := μ) (∑ _z : P k × P l, R k l)) good all
      rw [integral_const,probReal_univ,one_smul,add] at h
      exact h.trans (sum_le_sum (fun z _ => bound z.1 z.2))
    have : Nonempty (P k × P l) := ⟨⟨fun _ => 0,fun _ => 0⟩⟩
    obtain ⟨z,_,h⟩ := exists_le_of_sum_le univ_nonempty total
    exact h

end AdaptiveFTRL.Foundations.RadiusAverage
