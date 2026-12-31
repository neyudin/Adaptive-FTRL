import Mathlib

namespace AdaptiveFTRL.Foundations.Ranks
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Finset Real

/- From the actual offset and reach update to the indexing used in Charges
and the normalized recursion used in Regret. At each depth pick is the
sampled coordinate. k counts prior distinct samples. A fresh sample can
have A(t)=k(t). The count m can be any positive virtual count here. -/
theorem result {E : Type*} [DecidableEq E] (T : ℕ) (pick : ℕ → E)
    (q n : ℕ → E → ℝ) (I κ m : ℝ)
    (ht : 0 < T) (hi : 0 < I) (hk : 0 ≤ κ) (hm : 0 < m)
    (hq : ∀ t < T, ∀ e, 0 ≤ q t e) (hinit : ∀ e, n 0 e = 0) :
    let S := fun t => (range t).image pick
    let k := fun t => (S t).card
    let b := fun t => 4*I + κ / √((1+(k t:ℝ))/T)
    let g := fun t e => b t / (m+n t e)
    let β := fun t => 4*I + κ * √(T:ℝ) / √((k t:ℝ)+1)
    (∀ t < T, ∀ e, n (t+1) e = n t e + if pick t = e then 1/(q t e+g t e) else 0) →
    Monotone k ∧ 1 ≤ k T ∧ k T ≤ T ∧
    ∃ idx : ℕ → E, ∃ A : ℕ → ℕ,
      Set.InjOn idx (Set.Iio (k T)) ∧
      (∀ t < T, A t < k T ∧ A t ≤ k t ∧ idx (A t) = pick t) ∧
      (∀ t ≤ T, ∀ j < k T, 0 < n t (idx j) ↔ j < k t) ∧
      (∀ e, e ∈ S T ↔ ∃ j < k T, idx j = e) ∧
      (∀ t < T, g t (pick t) = β t / (m*(1+n t (idx (A t))/m))) ∧
      (∀ j < k T, ∀ t < T,
        n (t+1) (idx j)/m = n t (idx j)/m + if A t = j then
          1 / (m*q t (pick t) + β t / (1 + n t (idx j)/m)) else 0) := by
  intro S k b g β update
  have rank (T : ℕ) (pick : ℕ → E)
      (d n : ℕ → E → ℝ)
      (hinit : ∀ e, n 0 e = 0)
      (hd : ∀ t < T, ∀ e, 0 < d t e)
      (hstep : ∀ t < T, ∀ e, n (t+1) e = n t e + if pick t = e then d t e else 0) :
      let S := fun t => (range t).image pick
      let k := fun t => (S t).card
      Monotone k ∧ k T ≤ T ∧
      ∃ idx : ℕ → E, ∃ A : ℕ → ℕ,
        Set.InjOn idx (Set.Iio (k T)) ∧
        (∀ t < T, A t < k T ∧ A t ≤ k t ∧ idx (A t) = pick t) ∧
        (∀ t ≤ T, ∀ j < k T, 0 < n t (idx j) ↔ j < k t) ∧
        (∀ e, e ∈ S T ↔ ∃ j < k T, idx j = e) := by
    intro S k
    have sm : Monotone S := fun _ _ h => image_mono pick (range_mono h)
    have km : Monotone k := fun _ _ h => card_le_card (sm h)
    have ss (t : ℕ) : S (t+1) = insert (pick t) (S t) := by
      simp [S, range_add_one]
    have small (t : ℕ) : k t ≤ t := card_image_le.trans (card_range t).le
    have add (t : ℕ) : k (t+1) ≤ k t + 1 := by
      unfold k
      rw [ss]
      exact card_insert_le _ _
    have enum (s : ℕ) : ∃ f : ℕ → E, ∀ t ≤ s, (range (k t)).image f = S t := by
      induction s with
      | zero =>
        refine ⟨pick, ?_⟩
        intro t ht
        have : t = 0 := by omega
        simp [this,S,k]
      | succ s ih =>
        obtain ⟨f,hf⟩ := ih
        by_cases existsAlready : pick s ∈ S s
        · have same : S (s+1) = S s := (ss s).trans (insert_eq_of_mem existsAlready)
          refine ⟨f,fun t ht => ?_⟩
          rcases ht.eq_or_lt with rfl | lt
          · unfold k; rw [same]; exact hf _ le_rfl
          exact hf _ (Nat.le_of_lt_succ lt)
        · let g := Function.update f (k s) (pick s)
          have eqold (t : ℕ) (ht : t ≤ s) : (range (k t)).image g = S t := by
            rw [← hf t ht]
            apply image_congr
            intro j hj
            exact Function.update_of_ne (ne_of_lt ((mem_range.mp hj).trans_le (km ht))) _ _
          refine ⟨g,fun t ht => ?_⟩
          rcases ht.eq_or_lt with rfl | lt
          · have next : k (s+1) = k s+1 := by
              unfold k; rw [ss,card_insert_of_notMem existsAlready]
            rw [next,range_add_one,image_insert,eqold s le_rfl,ss]
            simp [g]
          exact eqold _ (Nat.le_of_lt_succ lt)
    obtain ⟨f,hf⟩ := enum T
    have inj : Set.InjOn f (↑(range (k T))) := by
      apply card_image_iff.mp
      rw [hf T le_rfl,card_range]
    have loc (t : ℕ) (ht : t < T) : ∃ j, j < k (t+1) ∧ f j = pick t := by
      have mem : pick t ∈ S (t+1) := by rw [ss]; simp
      rw [← hf (t+1) ht] at mem
      simpa using mem_image.mp mem
    let A := fun t => if ht : t < T then (loc t ht).choose else 0
    have sign (t : ℕ) (ht : t ≤ T) (e : E) :
        0 ≤ n t e ∧ (0 < n t e ↔ e ∈ S t) := by
      induction t with
      | zero => simp [hinit,S]
      | succ t ih =>
        obtain ⟨pos,eq⟩ := ih (by omega)
        rw [hstep t ht,ss]
        by_cases hit : pick t = e
        · rw [if_pos hit,hit]
          simp only [mem_insert_self]
          exact ⟨add_nonneg pos (hd t ht e).le,iff_true_intro (add_pos_of_nonneg_of_pos pos (hd t ht e))⟩
        · simp [hit,Ne.symm hit,eq,pos]
    refine ⟨km,small T,f,A,by simpa using inj,?_,?_,?_⟩
    · intro t ht
      simp only [A,dif_pos ht]
      obtain ⟨hj,eq⟩ := (loc t ht).choose_spec
      exact ⟨hj.trans_le (km ht),Nat.le_of_lt_succ (hj.trans_le (add t)),eq⟩
    · intro t ht j hj
      rw [(sign t ht (f j)).2,← hf t ht,mem_image]
      constructor
      · rintro ⟨i,hi,eq⟩
        have h := inj (mem_range.mpr ((mem_range.mp hi).trans_le (km ht))) (mem_range.mpr hj) eq
        exact h ▸ mem_range.mp hi
      · intro lt; exact ⟨j,mem_range.mpr lt,rfl⟩
    · intro e
      rw [← hf T le_rfl,mem_image]
      simp
  let d := fun t e => 1/(q t e + g t e)
  have dp (t) (lt : t < T) (e) (hn : 0 ≤ n t e) : 0 < d t e := by
    have := hq t lt e
    unfold d g b
    positivity
  have pos (t : ℕ) (le : t ≤ T) (e) : 0 ≤ n t e := by
    induction t with
    | zero => rw [hinit]
    | succ t ih =>
      have hn := ih (by omega)
      rw [update t le]
      apply add_nonneg hn
      split
      · exact (dp t le e hn).le
      · exact le_rfl
  obtain ⟨mono,cap,idx,A,inj,hit,seen,full⟩ :=
    rank T pick d n hinit (fun t l e => dp t l e (pos t l.le e)) (by simpa only [d] using update)
  have eq (t) : b t = β t := by
    unfold b β
    rw [add_comm (1:ℝ), Real.sqrt_div (by positivity),div_div_eq_mul_div]
  refine ⟨mono,Nat.succ_le_iff.mpr (lt_of_le_of_lt (Nat.zero_le _) (hit 0 ht).1),cap,idx,A,inj,hit,seen,full,?_,?_⟩
  · intro t lt
    rw [(hit t lt).2.2]
    unfold g
    rw [eq,mul_add,mul_one,mul_div_cancel₀ _ hm.ne']
  · intro j hj t lt
    have iff : pick t = idx j ↔ A t = j := by
      rw [← (hit t lt).2.2]
      exact ⟨fun h => inj (hit t lt).1 hj h,congrArg idx⟩
    rw [update t lt,add_div]
    simp only [iff]
    by_cases h : A t = j
    · have he := iff.mpr h
      rw [if_pos h,if_pos h,he]
      unfold g
      have hn := pos t lt.le (idx j)
      have rat : β t / (1+n t (idx j)/m) = m*(β t/(m+n t (idx j))) := by
        field_simp
      rw [eq,rat,← mul_add,div_div,mul_comm m]
    · simp [h]

end AdaptiveFTRL.Foundations.Ranks
