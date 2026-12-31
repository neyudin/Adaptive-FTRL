import Mathlib

namespace AdaptiveFTRL.Foundations.PrivateTape
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
open Finset
open scoped Classical

/- Theorem 24. A private rule on the hidden games chooses q at full
   menus after its own observed prefix. A departure leaves one legal
   action at each later stage. The same distribution on full-menu
   tapes works simultaneously for every hidden sequence s. Its image
   under play has the stipulated transition law at every legal prefix,
   including the first departure and prefixes of probability zero. -/
theorem result (H : ℕ) :
    let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
    let cut := fun (u : Fin H → ℕ) (n : ℕ) (x : P u) (j : Fin H) =>
      if j.val < n then x j else 0
    let menu := fun (u : Fin H → ℕ) (s x : P u) (j : Fin H) =>
      if cut u j.val x = cut u j.val s then (univ : Finset (Fin (u j+1))) else {0}
    let play := fun (u : Fin H → ℕ) (s x : P u) (j : Fin H) =>
      if cut u j.val x = cut u j.val s then x j else 0
    let Q := fun u => {d : P u → ℝ | (∀ x, 0 ≤ d x) ∧ (∑ x, d x) = 1}
    let realPlan := fun u (s : P u) (d : P u → ℝ) (n : ℕ) (z : P u) =>
      ∑ x, if cut u n (play u s x) = z then d x else 0
    let beh := fun (u : Fin H → ℕ) (q : (j : Fin H) → P u → Fin (u j+1) → ℝ) (x : P u) =>
      ∏ j, q j (cut u j.val x) (x j)
    ∀ u (q : (j : Fin H) → P u → Fin (u j+1) → ℝ),
      (∀ j z a, 0 ≤ q j z a) → (∀ j z, ∑ a, q j z a = 1) →
      beh u q ∈ Q u ∧
      ∀ s, realPlan u s (beh u q) 0 (cut u 0 s) = 1 ∧
        (∀ x j, play u s x j ∈ menu u s (play u s x) j) ∧
        (∀ x, (∀ j, x j ∈ menu u s x j) → play u s x = x) ∧
        ∀ x (j : Fin H),
          realPlan u s (beh u q) (j.val+1) (cut u (j.val+1) (play u s x)) =
          realPlan u s (beh u q) j.val (cut u j.val (play u s x)) *
            (if cut u j.val (play u s x) = cut u j.val s
             then q j (cut u j.val (play u s x)) (play u s x j) else 1) := by
  intro P cut menu play Q realPlan beh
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
  have next (u : Fin H → ℕ) (j : Fin H) (x s : P u) :
      cut u (j.val+1) x = cut u (j.val+1) s ↔
      cut u j.val x = cut u j.val s ∧ x j = s j := by
    rw [eqcut, eqcut]
    refine ⟨fun h => ⟨fun i hi => h i (by omega), h j (by omega)⟩, ?_⟩
    rintro ⟨h,hj⟩ i hi
    by_cases e : i = j
    · exact e.symm ▸ hj
    · have hne : i.val ≠ j.val := fun he => e (Fin.ext he)
      exact h i (by omega)
  have match_play (u : Fin H → ℕ) (s x : P u) (n : ℕ) (hn : n ≤ H) :
      cut u n (play u s x) = cut u n s ↔ cut u n x = cut u n s := by
    induction n with
    | zero => simp [cut]
    | succ n ih =>
      let j : Fin H := ⟨n,hn⟩
      change cut u (j.val+1) _ = cut u (j.val+1) _ ↔ cut u (j.val+1) _ = cut u (j.val+1) _
      rw [next,next,ih (by omega)]
      by_cases e : cut u j.val x = cut u j.val s
      · have en : cut u n x = cut u n s := e
        simp [play,e,en]
      · have en : cut u n x ≠ cut u n s := e
        simp [e,en]
  have legal (u : Fin H → ℕ) (s x : P u) (j : Fin H) :
      play u s x j ∈ menu u s (play u s x) j := by
    simp only [menu, match_play u s x j.val j.isLt.le]
    split
    · exact mem_univ _
    · rename_i h
      simp [play,h]
  have fixed (u : Fin H → ℕ) (s x : P u) (hx : ∀ j, x j ∈ menu u s x j) :
      play u s x = x := by
    funext j
    by_cases he : cut u j.val x = cut u j.val s
    · simp [play,he]
    · have hz : x j = 0 := by simpa [menu,he] using hx j
      simp [play,he,hz]
  have old (u : Fin H → ℕ) (x : P u) (j : Fin H) (b : Fin (u j + 1))
      (n : ℕ) (hn : n ≤ j.val) :
      cut u n (Function.update x j b) = cut u n x := by
    apply (eqcut _ _ _ _).mpr
    intro i hi
    exact Function.update_of_ne (by intro h; subst i; omega) _ _
  intro u q hn hq
  have tape :
      beh u q ∈ Q u ∧
      ∀ (j : Fin H) (s : P u),
        (∑ x, beh u q x * if cut u (j.val+1) x = cut u (j.val+1) s then (1:ℝ) else 0) =
        (∑ x, beh u q x * if cut u j.val x = cut u j.val s then (1:ℝ) else 0) *
          q j (cut u j.val s) (s j) := by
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
    have terminal : beh u q = wt H := by
      funext x
      simp only [wt,beh,Fin.isLt,if_true]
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
    have norm := preserve 0 H (by omega) le_rfl (fun _ => 1) (fun _ _ _ _ => rfl)
    simp only [mul_one,initial] at norm
    refine ⟨⟨fun x => prod_nonneg (fun _ _ => hn _ _ _), by rw [terminal]; exact norm⟩,?_⟩
    intro j s
    let test (n : ℕ) (x : P u) := if cut u n x = cut u n s then (1:ℝ) else 0
    have project (n : ℕ) (nh : n ≤ H) :
        (∑ x, beh u q x * test n x) = ∑ x, wt n x * test n x := by
      rw [terminal]
      apply preserve n H nh le_rfl
      intro i hi x b
      simp only [test,old u x i b n hi]
    change (∑ x, beh u q x * test (j.val+1) x) =
      (∑ x, beh u q x * test j.val x) * q j (cut u j.val s) (s j)
    rw [project _ j.isLt,project _ j.isLt.le,advance j,sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases h : cut u j.val x = cut u j.val s
    · simp [test,next,old u x j _ _ le_rfl,h]
    · simp [test,next,old u x j _ _ le_rfl,h]
  refine ⟨tape.1,?_⟩
  intro s
  have root : realPlan u s (beh u q) 0 (cut u 0 s) = 1 := by
    refine Eq.trans ?_ tape.1.2
    unfold realPlan
    apply sum_congr rfl
    intro x _
    simp [cut]
  refine ⟨root,legal u s,fixed u s,?_⟩
  intro x j
  by_cases full : cut u j.val (play u s x) = cut u j.val s
  · rw [if_pos full]
    have before (z : P u) :
        cut u j.val (play u s z) = cut u j.val (play u s x) ↔
        cut u j.val z = cut u j.val (play u s x) := by
      rw [full]
      exact match_play u s z _ j.isLt.le
    have after (z : P u) :
        cut u (j.val+1) (play u s z) = cut u (j.val+1) (play u s x) ↔
        cut u (j.val+1) z = cut u (j.val+1) (play u s x) := by
      rw [next,next,before,full]
      by_cases good : cut u j.val z = cut u j.val s
      · have take : play u s z j = z j := by simp [play,good]
        rw [take]
      · simp only [good,false_and]
    have eq := tape.2 j (play u s x)
    simp only [mul_ite,mul_one,mul_zero] at eq
    simp only [realPlan,after,before]
    exact eq
  · rw [if_neg full,mul_one]
    have forced (z : P u) (hz : cut u j.val (play u s z) = cut u j.val (play u s x)) :
        play u s z j = 0 := by
      have off : cut u j.val (play u s z) ≠ cut u j.val s := fun he => full (hz.symm.trans he)
      simpa only [menu,if_neg off,mem_singleton] using legal u s z j
    have after (z : P u) :
        cut u (j.val+1) (play u s z) = cut u (j.val+1) (play u s x) ↔
        cut u j.val (play u s z) = cut u j.val (play u s x) := by
      rw [next]
      exact ⟨And.left,fun hz => ⟨hz,(forced z hz).trans (forced x rfl).symm⟩⟩
    simp only [realPlan,after]

end AdaptiveFTRL.Foundations.PrivateTape
