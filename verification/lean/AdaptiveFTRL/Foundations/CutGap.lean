import Mathlib

namespace AdaptiveFTRL.Foundations.CutGap
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Finset
open scoped Classical

/- The cut experiment in the profile and terminal lower bounds.
   Flow constraints are indexed by the level and the prefix number.
   J integrates the two possible Bernoulli outcomes at every joint leaf.
   The row player is false. For either choice of the active player we
   identify the full best-response gap with a strict deviation test on
   the active player's cut probabilities. The means may be arbitrary. -/
theorem result (H h : ℕ) (_hh : 1 ≤ h) (le : h ≤ H)
    (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
    (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (i : Bool) (g : ℕ → ℝ) :
    let parent := fun l t r => if r < a l t then r else 0
    let menu := fun l t r => (range (a l (t+1))).filter fun u => parent l t u = r
    let U := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
      (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
      ∀ t < H, ∀ r < a l t, ∑ u ∈ menu l t r, x (t+1) u = x t r}
    let purePlan := fun l j t r => if r = parent l t j then (1:ℝ) else 0
    let d := ((H-h+1:ℕ):ℝ)
    let w := fun r s => g (parent i h (if i then s else r))
    let J := fun x y : ℕ → ℕ → ℝ =>
      ∑ r ∈ range (a false H), ∑ s ∈ range (a true H),
        x H r * y H s * (w r s * (if i then 0 else d) + (1-w r s) * (if i then d else 0))
    let price := fun r => ∑ _ ∈ Icc h H, if i then 1-g r else g r
    let value := fun x : ℕ → ℕ → ℝ => ∑ r ∈ range (a i h), x h r * price r
    let gap := fun x y => sSup ((fun v => J v y) '' U false) - sInf (J x '' U true)
    (∀ l j, purePlan l j ∈ U l) ∧
    (∀ l, ∀ x ∈ U l, ∀ t ≤ H, ∑ r ∈ range (a l t), x t r = 1) ∧
    ∀ x ∈ U false, ∀ y ∈ U true,
      J x y = value (if i then y else x) ∧
      ∀ ε : ℝ, ε < gap x y ↔
        ∃ r < a i h, ε < if i then value y - price r else price r - value x := by
  intro parent menu U purePlan d w J price value gap
  have grow (l t s) (ht : t ≤ s) (hs : s ≤ H) : a l t ≤ a l s := by
    induction s,ht using Nat.le_induction with
    | base => exact le_rfl
    | succ s _ ih => exact (ih (by omega)).trans (mono l s hs)
  have size (l t) (ht : t ≤ H) : 0 < a l t := by
    have e := grow l 0 t (Nat.zero_le _) ht
    rw [root l] at e
    exact e
  have valid (l t) (ht : t ≤ H) (r) : parent l t r < a l t := by
    have p := size l t ht
    unfold parent
    split <;> omega
  have link (l t s) (ht : t ≤ s) (hs : s ≤ H) (r) :
      parent l t (parent l s r) = parent l t r := by
    have gl := grow l t s ht hs
    unfold parent
    split_ifs <;> omega
  have pure (l j) : purePlan l j ∈ U l := by
    refine ⟨?_,?_,?_⟩
    · have hj := valid l 0 (Nat.zero_le _) j
      rw [root l] at hj
      exact if_pos (by omega)
    · intro t _ r _
      unfold purePlan
      split <;> norm_num
    · intro t ht r _
      unfold purePlan
      rw [sum_ite_eq']
      have hm : parent l (t+1) j ∈ menu l t r ↔ r = parent l t j := by
        simp only [menu,mem_filter,mem_range,valid l (t+1) ht j,true_and,
          link l t (t+1) (by omega) ht j,eq_comm]
      by_cases e : r = parent l t j
      · rw [if_pos (hm.mpr e),if_pos e]
      · rw [if_neg (fun m => e (hm.mp m)),if_neg e]
  have project (l) (x) (hx : x ∈ U l) (t s) (ts : t ≤ s) (hs : s ≤ H) (f : ℕ → ℝ) :
      (∑ r ∈ range (a l s), x s r * f (parent l t r)) =
        ∑ r ∈ range (a l t), x t r * f r := by
    induction s,ts using Nat.le_induction with
    | base =>
      apply sum_congr rfl
      intro r hr
      rw [show parent l t r = r from if_pos (mem_range.mp hr)]
    | succ s ts ih =>
      have map : ∀ r ∈ range (a l (s+1)), parent l s r ∈ range (a l s) :=
        fun r _ => mem_range.mpr (valid l s (by omega) r)
      refine Eq.trans ?_ (ih (by omega))
      rw [← sum_fiberwise_of_maps_to map (fun r => x (s+1) r * f (parent l t r))]
      refine sum_congr rfl fun r hr => ?_
      rw [← hx.2.2 s hs r (mem_range.mp hr),sum_mul]
      refine sum_congr rfl fun b hb => ?_
      rw [← (mem_filter.mp hb).2,link l t s ts (by omega) b]
  have unit (l) (x) (hx : x ∈ U l) (t) (ht : t ≤ H) :
      (∑ r ∈ range (a l t), x t r) = 1 := by
    simpa [root,hx.1] using project l x hx 0 t (Nat.zero_le _) ht (fun _ => 1)
  have atPure (r) (hr : r < a i h) : value (purePlan i r) = price r := by
    unfold value purePlan
    rw [show parent i h r = r from if_pos hr]
    simp [ite_mul,hr]
  have reaches (x y) (hx : x ∈ U false) (hy : y ∈ U true) :
      J x y = value (if i then y else x) := by
    have pr (r) : price r = d * (if i then 1-g r else g r) := by
      simp only [price,sum_const,Nat.card_Icc,nsmul_eq_mul,d,show H+1-h=H-h+1 by omega]
    have eq (r s) : (w r s * (if i then 0 else d) + (1-w r s) * (if i then d else 0)) =
        price (parent i h (if i then s else r)) := by
      rw [pr]
      unfold w
      split <;> ring
    simp only [J,eq]
    cases i
    · refine Eq.trans ?_ (project false x hx h H le le_rfl price)
      refine sum_congr rfl fun r _ => ?_
      simp only [Bool.false_eq_true,if_false,← sum_mul,← mul_sum,unit true y hy H le_rfl,mul_one]
    · refine Eq.trans ?_ (project true y hy h H le le_rfl price)
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      simp only [if_true,← sum_mul,unit false x hx H le_rfl,one_mul]
  have interval (x) (hx : x ∈ U i) (lo hi : ℝ)
      (hlo : ∀ j ∈ range (a i h), lo ≤ price j)
      (hhi : ∀ j ∈ range (a i h), price j ≤ hi) :
      lo ≤ value x ∧ value x ≤ hi := by
    have same (r : ℝ) : ∑ j ∈ range (a i h), x h j * r = r := by
      rw [← sum_mul,unit i x hx h le,one_mul]
    exact ⟨(same lo).symm.trans_le (sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hlo j hj) (hx.2.1 h le j (mem_range.mp hj))),
      (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hhi j hj)
        (hx.2.1 h le j (mem_range.mp hj))).trans_eq (same hi)⟩
  have ne : (range (a i h)).Nonempty := ⟨0,mem_range.mpr (size i h le)⟩
  obtain ⟨u,hu,low⟩ := Finset.exists_min_image _ price ne
  obtain ⟨v,hv,high⟩ := Finset.exists_max_image _ price ne
  have bound (z) (hz : z ∈ U i) := interval z hz _ _ low high
  refine ⟨pure,unit,?_⟩
  intro x hx y hy
  refine ⟨reaches x y hx hy,?_⟩
  intro ε
  cases i
  · have row : IsGreatest ((fun q => J q y) '' U false) (price v) := by
      refine ⟨⟨purePlan false v,pure false v,(reaches _ _ (pure _ _) hy).trans (atPure v (mem_range.mp hv))⟩,?_⟩
      rintro _ ⟨q,hq,rfl⟩
      exact (reaches _ _ hq hy).trans_le (bound q hq).2
    have col : IsLeast (J x '' U true) (value x) := by
      refine ⟨⟨y,hy,reaches x y hx hy⟩,?_⟩
      rintro _ ⟨q,hq,rfl⟩
      exact (reaches _ _ hx hq).ge
    unfold gap
    rw [row.csSup_eq,col.csInf_eq]
    constructor
    · exact fun e => ⟨v,mem_range.mp hv,e⟩
    · rintro ⟨r,hr,e⟩
      exact e.trans_le (sub_le_sub_right (high r (mem_range.mpr hr)) _)
  · have row : IsGreatest ((fun q => J q y) '' U false) (value y) := by
      refine ⟨⟨x,hx,reaches x y hx hy⟩,?_⟩
      rintro _ ⟨q,hq,rfl⟩
      exact (reaches _ _ hq hy).le
    have col : IsLeast (J x '' U true) (price u) := by
      refine ⟨⟨purePlan true u,pure true u,(reaches _ _ hx (pure _ _)).trans (atPure u (mem_range.mp hu))⟩,?_⟩
      rintro _ ⟨q,hq,rfl⟩
      exact (reaches _ _ hx hq).ge.trans' (bound q hq).1
    unfold gap
    rw [row.csSup_eq,col.csInf_eq]
    constructor
    · exact fun e => ⟨u,mem_range.mp hu,e⟩
    · rintro ⟨r,hr,e⟩
      exact e.trans_le (sub_le_sub_left (low r (mem_range.mpr hr)) _)

end AdaptiveFTRL.Foundations.CutGap
