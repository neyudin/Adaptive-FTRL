import Mathlib

namespace AdaptiveFTRL.Foundations.RadiusPath
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 19000
open Finset
open scoped Classical

/- A live path may lose k j branches at stage j. Each discarded branch
   then carries exactly one coordinate at every later stage. Coordinate
   zero denotes the continuing path, and the menu numbering gives it
   the prescribed hidden choice s j. -/
theorem result (H : ℕ) (hH : 0 < H) :
    let Record := ℕ × (Fin H → ℕ × ℕ)
    let B := fun k : Fin H → ℕ => ∑ j, (H-j.val)*k j
    let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
    let cut := fun (u : Fin H → ℕ) (n : ℕ) (x : P u) (j : Fin H) =>
      if j.val < n then x j else 0
    let record := fun (u : Fin H → ℕ) (j : Fin H) (z : P u) =>
      ((0:ℕ), fun i : Fin H => if i.val < j.val then (u i+1, (z i).val) else (0,0))
    let PathData := fun (k : Fin H → ℕ) (s : P k)
        (O E : Type) (ft : Fintype E) (own : E → O) (par : O → Option E)
        (dep : O → ℕ) (level : ℕ → Finset E) (prev : E → E) (next : ℕ → E → O)
        (live : ℕ → E) (code : O → Record) (num : E → ℕ) =>
      letI : Fintype E := ft
      let menu := fun x => univ.filter (fun e => own e = x)
      (∀ x, ∃ e, own e = x) ∧
      (∀ x, dep x < H) ∧
      (∀ x e, par x = some e → dep (own e) < dep x) ∧
      level 0 = {live 0} ∧
      (∀ t ≤ H, live t ∈ level t) ∧
      (∀ t < H, prev (live (t+1)) = live t) ∧
      (∀ t < H, ∀ e ∈ level (t+1), prev e ∈ level t ∧ own e = next t (prev e)) ∧
      (∀ t < H, ∀ e ∈ level t, par (next t e) = if t=0 then none else some e) ∧
      (∀ t < H, ∀ e ∈ level t, ∀ a, own a = next t e → a ∈ level (t+1) ∧ prev a = e) ∧
      (∑ j : Fin H, (level (j.val+1)).card) ≤ H + B k ∧
      (∀ x, Set.BijOn num (menu x : Set E) (Set.Iio (menu x).card)) ∧
      (∀ j : Fin H, (menu (own (live (j.val+1)))).card = k j + 1 ∧
        code (own (live (j.val+1))) = record k j (cut k j.val s) ∧
        num (live (j.val+1)) = (s j).val)
    ∀ (k : Fin H → ℕ) (s : P k), ∃ (O E : Type) (ft : Fintype E), ∃ own par dep level prev next live code num,
      PathData k s O E ft own par dep level prev next live code num := by
  have numbering (H : ℕ) (k : Fin H → ℕ) (s : (j : Fin H) → Fin (k j + 1))
      (O E : Type) [Fintype E] (own : E → O) (live : ℕ → E) (dep : O → ℕ) :
      let menu := fun x => univ.filter (fun e => own e = x)
      (∀ j : Fin H, dep (own (live (j.val+1))) = j.val) →
      (∀ j : Fin H, (menu (own (live (j.val+1)))).card = k j + 1) →
      ∃ num : E → ℕ, (∀ x, Set.BijOn num (menu x : Set E) (Set.Iio (menu x).card)) ∧
        ∀ j : Fin H, num (live (j.val+1)) = (s j).val := by
    intro menu level size
    have label (x : O) : ∃ f : ↥(menu x) ≃ Fin (menu x).card,
        ∀ j : Fin H, ∀ h : live (j.val+1) ∈ menu x,
        (f ⟨live (j.val+1),h⟩).val = (s j).val := by
      let g : ↥(menu x) ≃ Fin (menu x).card :=
        Fintype.equivFinOfCardEq (Fintype.card_coe (menu x))
      by_cases h : ∃ j : Fin H, live (j.val+1) ∈ menu x
      · obtain ⟨j,hj⟩ := h
        have ex : own (live (j.val+1)) = x := (mem_filter.mp hj).2
        have len : (menu x).card = k j + 1 := ex ▸ size j
        let v : Fin (menu x).card := ⟨(s j).val,by rw [len]; exact (s j).isLt⟩
        refine ⟨g.trans (Equiv.swap (g ⟨live (j.val+1),hj⟩) v),?_⟩
        intro i hi
        have ei : own (live (i.val+1)) = x := (mem_filter.mp hi).2
        have same : i = j := Fin.ext (by rw [← level i, ← level j, ei, ex])
        subst i
        rw [Equiv.trans_apply,Equiv.swap_apply_left]
      · exact ⟨g,fun j hj => False.elim (h ⟨j,hj⟩)⟩
    choose f hits using label
    let ok : ∀ e, e ∈ menu (own e) := fun e => mem_filter.mpr ⟨mem_univ _,rfl⟩
    let num := fun e => (f (own e) ⟨e,ok e⟩).val
    have atMenu (x) (e) (h : e ∈ menu x) : num e = (f x ⟨e,h⟩).val := by
      have eq : own e = x := (mem_filter.mp h).2
      subst x
      rfl
    refine ⟨num,?_,fun j => hits _ j (ok _)⟩
    intro x
    refine ⟨?_,?_,?_⟩
    · intro e he
      rw [atMenu x e he]
      exact (f x ⟨e,he⟩).isLt
    · intro e he d hd eq
      rw [atMenu x e he,atMenu x d hd] at eq
      exact congrArg Subtype.val ((f x).injective (Fin.ext eq))
    · intro n hn
      obtain ⟨⟨e,he⟩,eq⟩ := (f x).surjective ⟨n,hn⟩
      exact ⟨e,he,(atMenu x e he).trans (congrArg Fin.val eq)⟩
  intro Record B P cut record PathData k s
  let count := fun t : ℕ => ∑ j : Fin H, if j.val < t then k j else 0
  have cz : count 0 = 0 := by simp [count]
  have mono {u v} (h : u ≤ v) : count u ≤ count v := by
    apply sum_le_sum
    intro i _
    split <;> split <;> omega
  have step (j : Fin H) : count (j.val+1) = count j.val + k j := by
    have eq (i : Fin H) : (if i.val < j.val+1 then k i else 0) =
        (if i.val < j.val then k i else 0) + (if i = j then k i else 0) := by
      by_cases e : i = j
      · subst i
        simp
      · have d : i.val ≠ j.val := fun h => e (Fin.ext h)
        simp only [e,ite_false,add_zero,show i.val < j.val+1 ↔ i.val < j.val by omega]
    unfold count
    simp_rw [eq]
    rw [sum_add_distrib]
    simp
  let O := {z : ℕ × ℕ // z.1 < H ∧ z.2 ≤ count z.1}
  let E := {z : ℕ × ℕ // z.1 < H ∧ z.2 ≤ count (z.1+1)}
  let enc := fun e : E => ((⟨e.val.1,e.property.1⟩ : Fin H),
    (⟨e.val.2,Nat.lt_succ_iff.mpr (e.property.2.trans (mono e.property.1))⟩ : Fin (count H+1)))
  have inj : Function.Injective enc := by
    intro a b eq
    exact Subtype.ext (Prod.ext (congrArg (fun w => w.1.val) eq) (congrArg (fun w => w.2.val) eq))
  let ft : Fintype E := Fintype.ofInjective enc inj
  let own := fun e : E => (⟨(e.val.1,if e.val.2 ≤ count e.val.1 then e.val.2 else 0),
    e.property.1,by dsimp; split <;> omega⟩ : O)
  let dep := fun x : O => x.val.1
  let first : E := ⟨(0,0),hH,Nat.zero_le _⟩
  let live := fun t : ℕ => if h : t-1 < H then (⟨(t-1,0),h,Nat.zero_le _⟩ : E) else first
  let level := fun t : ℕ => if t=0 then {live 0} else univ.filter (fun e : E => e.val.1+1=t)
  let prior := fun x : O => if h : x.val.1 = 0 then live 0 else
    (⟨(x.val.1-1,x.val.2),lt_of_le_of_lt (Nat.sub_le _ _) x.property.1,
      by dsimp; rw [Nat.sub_add_cancel (by omega : 1 ≤ x.val.1)]; exact x.property.2⟩ : E)
  let par := fun x : O => if x.val.1 = 0 then none else some (prior x)
  let prev := fun e : E => prior (own e)
  let next := fun t (e : E) =>
    if h : t < H ∧ e.val.2 ≤ count t then (⟨(t,e.val.2),h⟩ : O) else (⟨(0,0),hH,Nat.zero_le _⟩ : O)
  let code := fun x : O =>
    let j : Fin H := ⟨x.val.1,x.property.1⟩
    if x.val.2 = 0 then record k j (cut k j.val s) else (x.val.2, fun _ => (0,0))
  let mkMenu := fun {X D : Type} [Fintype D] (owner : D → X) x => univ.filter (fun e => owner e = x)
  let menu := mkMenu own
  have lval (t) (ht : t ≤ H) : (live t).val = (t-1,0) := by
    unfold live
    rw [dif_pos (by omega : t-1 < H)]
  have lown (j : Fin H) : (own (live (j.val+1))).val = (j.val,0) := by
    change ((live _).val.1, if (live _).val.2 ≤ count (live _).val.1 then (live _).val.2 else 0) = _
    simp only [lval _ j.isLt,Nat.succ_sub_one,ite_self]
  have ldep (j : Fin H) : dep (own (live (j.val+1))) = j.val :=
    congrArg Prod.fst (lown j)
  have lv (t : ℕ) (e : E) : e ∈ level (t+1) ↔ e.val.1=t := by
    simp [level]
  have nextPrior (x : O) : next x.val.1 (prior x) = x := by
    have h : (prior x).val.2 = x.val.2 := by
      unfold prior
      split
      · next hz =>
          have le := x.property.2
          rw [hz,cz] at le
          rw [lval 0 (Nat.zero_le _)]
          exact (Nat.eq_zero_of_le_zero le).symm
      · rfl
    unfold next
    rw [dif_pos (show x.val.1 < H ∧ (prior x).val.2 ≤ count x.val.1 from
      ⟨x.property.1,h.symm ▸ x.property.2⟩)]
    exact Subtype.ext (Prod.ext rfl h)
  have priorMem (x : O) : prior x ∈ level x.val.1 := by
    by_cases hz : x.val.1 = 0
    · simp [prior,hz,level]
    · unfold level
      rw [if_neg hz,mem_filter]
      refine ⟨mem_univ _,?_⟩
      unfold prior
      rw [dif_neg hz]
      exact Nat.sub_add_cancel (by omega)
  have follows (t : ℕ) (ht : t < H) (e : E) (he : e ∈ level t) :
      (next t e).val.1 = t ∧ prior (next t e) = e := by
    by_cases hz : t = 0
    · subst t
      have eq : e = live 0 := by simpa [level] using he
      subst e
      have good : 0 < H ∧ (live 0).val.2 ≤ count 0 := by simpa [lval 0 (Nat.zero_le _)] using hH
      simp [next,good,prior]
    · have h : e.val.1+1=t := by simpa [level,hz] using he
      have good : t < H ∧ e.val.2 ≤ count t := ⟨ht,h ▸ e.property.2⟩
      unfold next
      rw [dif_pos good]
      refine ⟨rfl,?_⟩
      unfold prior
      rw [dif_neg hz]
      exact Subtype.ext (Prod.ext (by dsimp; omega) rfl)
  have sizes (j : Fin H) : (menu (own (live (j.val+1)))).card = k j + 1 := by
    have mem (e : E) : e ∈ menu (own (live (j.val+1))) ↔
        e.val.1 = j.val ∧ (e.val.2 = 0 ∨ count j.val < e.val.2) := by
      simp only [menu,mkMenu,mem_filter,mem_univ,true_and,← Subtype.val_inj,lown]
      change (e.val.1, if e.val.2 ≤ count e.val.1 then e.val.2 else 0) = _ ↔ _
      rw [Prod.mk.injEq]
      by_cases eq : e.val.1=j.val
      · rw [eq]
        split <;> omega
      · simp only [eq,false_and]
    rw [← card_range (k j + 1)]
    apply card_bij (fun e _ => e.val.2 - count j.val)
    · intro e he
      have hz := (mem e).mp he
      have le := e.property.2
      rw [hz.1,step] at le
      rw [mem_range]
      omega
    · intro e he f hf eq
      have h := (mem e).mp he
      have g := (mem f).mp hf
      exact Subtype.ext (Prod.ext (h.1.trans g.1.symm) (by omega))
    · intro b hb
      rw [mem_range] at hb
      let i := if b=0 then 0 else count j.val+b
      have ok : i ≤ count (j.val+1) := by
        rw [step]
        unfold i
        split <;> omega
      let e : E := ⟨(j.val,i),j.isLt,ok⟩
      refine ⟨e,(mem e).mpr ⟨rfl,?_⟩,?_⟩
      · change i=0 ∨ count j.val < i
        unfold i
        split <;> omega
      · change i-count j.val=b
        unfold i
        split <;> omega
  have width (j : Fin H) : (level (j.val+1)).card = 1 + count (j.val+1) := by
    rw [← card_range (1 + count (j.val+1))]
    apply card_bij (fun e _ => e.val.2)
    · intro e he
      have h := (lv j.val e).mp he
      have le := e.property.2
      rw [h] at le
      rw [mem_range]
      omega
    · intro e he f hf eq
      exact Subtype.ext (Prod.ext (((lv j.val e).mp he).trans ((lv j.val f).mp hf).symm) eq)
    · intro b hb
      rw [mem_range] at hb
      exact ⟨⟨(j.val,b),j.isLt,by dsimp; omega⟩,(lv _ _).mpr rfl,rfl⟩
  have total : (∑ j : Fin H, (level (j.val+1)).card) = H + B k := by
    simp_rw [width]
    unfold count
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_comm]
    unfold B
    congr 1
    apply sum_congr rfl
    intro j _
    rw [← sum_filter]
    have eq : univ.filter (fun h : Fin H => j.val < h.val+1) = Ici j := by
      ext h
      simp
    rw [eq,sum_const,Fin.card_Ici,smul_eq_mul]
  obtain ⟨num,bij,nlive⟩ := numbering H k s O E own live dep ldep sizes
  refine ⟨O,E,ft,own,par,dep,level,prev,next,live,code,num,
    ?_,fun x => x.property.1,?_,by simp [level],?_,?_,?_,?_,?_,total.le,bij,?_⟩
  · intro x
    let e : E := ⟨x.val,x.property.1,x.property.2.trans (mono (Nat.le_succ _))⟩
    refine ⟨e,Subtype.ext ?_⟩
    change (x.val.1,if x.val.2 ≤ count x.val.1 then x.val.2 else 0) = x.val
    rw [if_pos x.property.2]
  · intro x e he
    unfold par at he
    split at he
    · contradiction
    · next hz =>
        have eq := Option.some.inj he
        subst e
        change (prior x).val.1 < x.val.1
        unfold prior
        rw [dif_neg hz]
        exact Nat.sub_lt (by omega) (by omega)
  · intro t ht
    cases t with
    | zero => simp [level]
    | succ t => exact (lv _ _).mpr (congrArg Prod.fst (lval _ ht))
  · intro t ht
    let j : Fin H := ⟨t,ht⟩
    change prior (own (live (j.val+1))) = live j.val
    unfold prior
    by_cases hz : j.val = 0
    · rw [dif_pos ((ldep j).trans hz),hz]
    · rw [dif_neg (show (own (live (j.val+1))).val.1 ≠ 0 from fun e => hz ((ldep j).symm.trans e))]
      apply Subtype.ext
      simp only [lown,lval j.val j.isLt.le]
  · intro t ht e he
    have h : (own e).val.1=t := (lv t e).mp he
    rw [← h]
    exact ⟨priorMem _,(nextPrior _).symm⟩
  · intro t ht e he
    obtain ⟨eq,h⟩ := follows t ht e he
    unfold par
    rw [eq,h]
  · intro t ht e he a eq
    obtain ⟨d,h⟩ := follows t ht e he
    exact ⟨(lv t a).mpr ((congrArg (fun x : O => x.val.1) eq).trans d),
      (congrArg prior eq).trans h⟩
  · intro j
    refine ⟨sizes j,?_,nlive j⟩
    have first' : (own (live (j.val+1))).val.2 = 0 := congrArg Prod.snd (lown j)
    have depth : (own (live (j.val+1))).val.1 = j.val := ldep j
    simp only [code,first',ite_true,depth]

end AdaptiveFTRL.Foundations.RadiusPath
