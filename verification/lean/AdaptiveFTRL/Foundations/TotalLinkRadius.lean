import Mathlib

namespace AdaptiveFTRL.Foundations.TotalLinkRadius
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Finset
open scoped Classical

/- Appendices D and F. If the two total action budgets are
   H + E and H in either order, with E ≤ H, the sharp radius for
   uniform play is E / 2. A single binary choice with E stages left
   attains the upper bound. The last conclusion checks the inclusion
   of all positive accuracies below d/2 in the two lower-bound ranges. -/
theorem result (H E : ℕ) (fits : E ≤ H) :
    let B := fun k : Fin H → ℕ => ∑ j, (H-j.val)*k j
    let p := fun (k : Fin H → ℕ) (h : Fin H) =>
      ∏ j : Fin H, if j ≤ h then 1 / ((k j : ℝ)+1) else 1
    let R := fun k l => ∑ h : Fin H, (1 - min (p k h) (p l h))
    let vals := fun X Y : ℕ => {r : ℝ | ∃ k l, B k ≤ X ∧ B l ≤ Y ∧ R k l = r}
    (∀ k l, R k l ≤ ((B k:ℝ) + B l)/2) ∧
    IsGreatest (vals E 0) ((E:ℝ)/2) ∧
    IsGreatest (vals 0 E) ((E:ℝ)/2) ∧
    sSup (vals E 0) = (E:ℝ)/2 ∧ sSup (vals 0 E) = (E:ℝ)/2 ∧
    (∀ k : ℕ, 2 ≤ k →
      let θ := 1 - 1 / (((k/2 : ℕ) : ℝ) + 1)
      1/2 ≤ θ ∧ ∀ d ε : ℝ, 0 < d → 0 < ε → ε < d/2 →
        (0 < ε ∧ ε ≤ d/16) ∨ (d/16 ≤ ε ∧ ε < θ*d)) := by
  intro B p R vals
  have single (k : Fin H → ℕ) :
      (∀ h, p k h ≤ 1) ∧ ∑ h, (1 - p k h) ≤ (B k:ℝ)/2 := by
    let f := fun h j : Fin H => if j ≤ h then 1 / ((k j : ℝ)+1) else 1
    let g := fun h j : Fin H => if j ≤ h then (k j:ℝ)/2 else 0
    have localBound (h j) : 0 ≤ f h j ∧ f h j ≤ 1 ∧ 1 - f h j ≤ g h j := by
      by_cases hj : j ≤ h
      · simp only [f,g,if_pos hj]
        have den : 0 < (k j:ℝ)+1 := by positivity
        have unit : 1 ≤ (k j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) (k j)]
        refine ⟨by positivity, (div_le_one den).mpr unit,?_⟩
        by_cases z : k j = 0
        · simp [z]
        have one : 1 ≤ (k j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
        calc
          _ = (k j:ℝ) / ((k j:ℝ)+1) := by field_simp; ring
          _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by linarith)
      · simp [f,g,hj]
    have estimate (h) (s : Finset (Fin H)) :
        ∏ j ∈ s, f h j ≤ 1 ∧
        1 - ∏ j ∈ s, f h j ≤ ∑ j ∈ s, g h j := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [prod_insert hj,sum_insert hj]
        obtain ⟨nn,le,cost⟩ := localBound h j
        refine ⟨(mul_le_mul_of_nonneg_left ih.1 nn).trans (by simpa using le),?_⟩
        calc
          _ = (1 - f h j) + f h j * (1 - ∏ a ∈ s, f h a) := by ring
          _ ≤ _ := add_le_add cost
            ((mul_le_of_le_one_left (sub_nonneg.mpr ih.1) le).trans ih.2)
    refine ⟨fun h => (estimate h univ).1,?_⟩
    refine le_trans (sum_le_sum (s := univ) (fun h _ => (estimate h univ).2)) (le_of_eq ?_)
    unfold B
    rw [sum_comm,Nat.cast_sum,Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    have eq : univ.filter (fun h : Fin H => j ≤ h) = Ici j := by ext h; simp
    unfold g
    rw [← sum_filter,eq,sum_const,Fin.card_Ici,nsmul_eq_mul,Nat.cast_mul,mul_div_assoc]
  have upper (k l) : R k l ≤ ((B k:ℝ) + B l)/2 := by
    rw [add_div]
    refine le_trans ?_ (add_le_add (single k).2 (single l).2)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro h _
    rcases le_total (p k h) (p l h) with e | e
    · rw [min_eq_left e]
      exact le_add_of_nonneg_right (sub_nonneg.mpr ((single l).1 h))
    · rw [min_eq_right e]
      exact le_add_of_nonneg_left (sub_nonneg.mpr ((single k).1 h))
  let z : Fin H → ℕ := fun _ => 0
  have bz : B z = 0 := by simp [B,z]
  have pz (h) : p z h = 1 := by simp [p,z]
  have attain : ∃ k, B k = E ∧ R k z = (E:ℝ)/2 := by
    by_cases empty : E = 0
    · exact ⟨z,bz.trans empty.symm,by simp [R,pz,empty]⟩
    let i : Fin H := ⟨H-E,by omega⟩
    let k := fun j : Fin H => if j = i then 1 else 0
    have len : H - i.val = E := by change H - (H - E) = E; omega
    refine ⟨k,?_,?_⟩
    · unfold B
      rw [sum_eq_single i]
      · simp [k,len]
      · intro j _ hj
        simp [k,hj]
      · simp
    have pk (h) : p k h = if i ≤ h then 1/2 else 1 := by
      unfold p
      rw [prod_eq_single i]
      · norm_num [k]
      · intro j _ hj
        simp [k,hj]
      · simp
    have eq : univ.filter (fun h : Fin H => i ≤ h) = Ici i := by ext h; simp
    calc
      _ = ∑ h : Fin H, if i ≤ h then (1:ℝ)/2 else 0 := by
        apply sum_congr rfl
        intro h _
        rw [pz,pk]
        split_ifs <;> norm_num
      _ = _ := by
        rw [← sum_filter,eq,sum_const,Fin.card_Ici,len,nsmul_eq_mul]
        ring
  obtain ⟨k,hk,hval⟩ := attain
  have comm (u v) : R u v = R v u := by
    unfold R
    exact sum_congr rfl fun h _ => by rw [min_comm]
  have greatest (X Y : ℕ) (add : X+Y=E) (mem : (E:ℝ)/2 ∈ vals X Y) :
      IsGreatest (vals X Y) ((E:ℝ)/2) := by
    refine ⟨mem,?_⟩
    rintro r ⟨u,v,hu,hv,rfl⟩
    have cap : (B u:ℝ) + B v ≤ (E:ℝ) := by exact_mod_cast (Nat.add_le_add hu hv).trans_eq add
    exact (upper u v).trans (div_le_div_of_nonneg_right cap (by norm_num))
  have g₁ := greatest E 0 (Nat.add_zero _) ⟨k,z,hk.le,bz.le,hval⟩
  have g₂ := greatest 0 E (Nat.zero_add _) ⟨z,k,bz.le,hk.le,(comm z k).trans hval⟩
  refine ⟨upper,g₁,g₂,g₁.csSup_eq,g₂.csSup_eq,?_⟩
  intro n hn θ
  have half : (1:ℝ)/2 ≤ θ := by
    have low : (1:ℝ) ≤ ((n/2 : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n/2 by omega)
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ ((n/2 : ℕ):ℝ)+1 by linarith)
    unfold θ
    linarith
  refine ⟨half,?_⟩
  intro d ε hd he he'
  rcases le_total ε (d/16) with lo | hi
  · exact Or.inl ⟨he,lo⟩
  · exact Or.inr ⟨hi,he'.trans_le (by linarith [mul_le_mul_of_nonneg_right half hd.le])⟩

end AdaptiveFTRL.Foundations.TotalLinkRadius
