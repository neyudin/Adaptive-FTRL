import Mathlib

namespace AdaptiveFTRL.Foundations.LastAction
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4600
open Finset
open scoped Classical

/- Proposition 5 and the raw-coordinate case of the regret bound. The data are the
private menus and predecessor links of the game. A at h is the set of
action coordinates in histories through stage h+1. The chance kernel
gives a child in the next stage for every nonterminal action. The
depth of an action is recovered from the parent and continuation laws.

L is constructed from the most recent strategic action. The bottom
label none stands for no strategic predecessor. The proof establishes the
recursion, its value on every feasible plan, and monotonicity of the
numbers of reachable labels. An independent switch selects pooled or
ordinary updates. A label width of one forces all earlier menus
on the realized history to be singleton menus. The common finite type of labels has one option per
player. An injected label stores none for the other player. The final
four clauses are the projection conditions of TreeToGap.lean, with
arbitrary active stages containing the terminal stage, or a wholly forced
player. A stage can be omitted if its cost is constant or all the earlier
menus including the current one are forced. For ordinary all-stage play
the two conditions on omitted stages and the terminal stage are automatic. -/
theorem result {N : Type} (H : ℕ) (hH : 0 < H)
    (nodes : ℕ → Finset N) (up : N → N)
    (X D : Bool → Type) [∀ i, Fintype (D i)]
    (own : ∀ i, D i → X i) (obs : ∀ i, N → X i) (act : ∀ i, N → D i)
    (par : ∀ i, X i → Option (D i)) (dep : ∀ i, X i → ℕ)
    (hmenu : ∀ i x, ∃ e, own i e = x)
    (hdep : ∀ i x, dep i x < H)
    (hpar : ∀ i x e, par i x = some e → dep i (own i e) < dep i x)
    (hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
    (hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z))
    (hrec : ∀ t < H, ∀ z ∈ nodes t, ∀ i,
        par i (obs i z) = if t=0 then none else some (act i z))
    (c : N → ℝ)
    (kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1) :
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
    let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
    let A := fun i h => (nodes (h+1)).image (act i)
    let E := ∀ i, Option (D i)
    let tag := fun i (e : Option (D i)) => Function.update (fun j => (none : Option (D j))) i e
    ∃ L : ∀ i, D i → Option (D i),
      (∀ i e, L i e = if 2 ≤ (menu i (own i e)).card then some e
                       else (par i (own i e)).bind (L i)) ∧
      (∀ i u, u ∈ U i → ∀ e, (L i e).elim (1:ℝ) u = u e) ∧
      (∀ i h, h < H → ∀ e ∈ A i h, dep i (own i e) = h) ∧
      ∀ pool : Bool,
      let key := fun i e => if pool then L i e else some e
      let code := fun i e => tag i (key i e)
      let width := fun i h => ((A i h).image (code i)).card
      let skip := fun i h => width i h ≤ 1 ∨
        (∀ e, dep i (own i e) ≤ h → (menu i (own i e)).card = 1)
      (∀ i h, h+1 < H → width i h ≤ width i (h+1)) ∧
      (∀ i (T : ℕ) (a : ℕ → D i),
        ((range T).image (fun t => code i (a t))).card ≤ ((range T).image a).card) ∧
      (∀ i h, width i h ≤ (A i h).card) ∧
      (pool = false → ∀ i (R : Finset (D i)), (R.image (code i)).card = R.card) ∧
      (∀ i h, h < H → skip i h → ∀ e ∈ A i h, L i e = none) ∧
      ∀ (K : Fin 2 → ℕ) (active : (i : Fin 2) → Fin (K i) → Fin H) (cost : Bool → N → ℝ),
      (∀ i, (∃ h, (active i h).val+1 = H) ∨
        skip (i==1) (H-1)) →
      (∀ i (j : Fin H), (∀ h, active i h ≠ j) →
        (∃ cst, ∀ x ∈ nodes (j.val+1), cost (i==1) x = cst) ∨
        skip (i==1) j.val) →
      ∃ (project : (i : Fin 2) → (D (i == 1) → ℝ) → Fin (K i) × E → ℝ)
        (ix : (i : Fin 2) → ↥(nodes H) → Option (Fin (K i) × E)),
      let label := fun (i : Fin 2) (_ : Fin (K i)) x => code (i==1) (act (i==1) x)
      (∀ i e, (∃ d, ∀ u ∈ U (i==1), project i u e = u d) ∨
        ∃ k ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ U (i==1), project i u e = k) ∧
      (∀ i u, u ∈ U (i == 1) → ∀ h, ∀ x ∈ nodes ((active i h).val+1),
         project i u (h,label i h x) = u (act (i == 1) x)) ∧
      (∀ i u, u ∈ U (i == 1) → ∀ y : ↥(nodes H),
         (ix i y).elim (1:ℝ) (project i u) = u (act (i == 1) y.val)) ∧
      (∀ i (j : Fin H), (∀ h, active i h ≠ j) →
         (∃ cst, ∀ x ∈ nodes (j.val+1), cost (i==1) x = cst) ∨
         (∀ u ∈ U (i==1), ∀ b ∈ U (i==1), ∀ x ∈ nodes (j.val+1),
           u (act (i==1) x) = b (act (i==1) x))) := by
  intro menu base U A E tag
  have enabled (t) (ht : t < H) (y) (hy : y ∈ nodes t) (a b)
      (ha : own false a = obs false y) (hb : own true b = obs true y) :
      ∃ z ∈ nodes (t+1), up z = y ∧ act false z = a ∧ act true z = b := by
    by_contra no
    have empty : (nodes (t+1)).filter (fun z => up z = y ∧ act false z = a ∧ act true z = b) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun z hz => no ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    have eq := kernel t ht y hy a b ha hb
    rw [empty, sum_empty] at eq
    exact zero_ne_one eq
  have moves (t) (ht : t < H) (y) (hy : y ∈ nodes t) (i) (e)
      (he : own i e = obs i y) : ∃ z ∈ nodes (t+1), up z = y ∧ act i z = e := by
    cases i
    · obtain ⟨b,hb⟩ := hmenu true (obs true y)
      obtain ⟨z,hz,eq,ha,_⟩ := enabled t ht y hy e b he hb
      exact ⟨z,hz,eq,ha⟩
    · obtain ⟨a,ha⟩ := hmenu false (obs false y)
      obtain ⟨z,hz,eq,_,hb⟩ := enabled t ht y hy a e ha he
      exact ⟨z,hz,eq,hb⟩
  have child (i h) (hh : h+1 < H) (e) (he : e ∈ A i h) :
      ∃ f ∈ A i (h+1), par i (own i f) = some e := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨f,hf⟩ := hmenu i (obs i y)
    obtain ⟨x,hx,_,eq⟩ := moves _ hh y hy i f hf
    refine ⟨f,mem_image.mpr ⟨x,hx,eq⟩,?_⟩
    rw [hf,hrec _ hh _ hy,if_neg (by omega)]
  let d := fun i e => dep i (own i e)
  let parent := fun i e => par i (own i e)
  let strategic := fun i e => 2 ≤ (menu i (own i e)).card
  have lab (i : Bool) (k : ℕ) : ∃ f : D i → Option (D i),
      ∀ e, d i e < k → f e = if strategic i e then some e else (parent i e).bind f := by
    induction k with
    | zero => exact ⟨fun _ => none,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨f,hf⟩ := ih
      let g := fun e => if strategic i e then some e else (parent i e).bind f
      have agree (e) (he : d i e < k) : f e = g e := hf e he
      refine ⟨g, ?_⟩
      intro e he
      change (if strategic i e then some e else (parent i e).bind f) = _
      by_cases h : strategic i e
      · simp [h]
      rw [if_neg h,if_neg h]
      cases eq : parent i e with
      | none => rfl
      | some a =>
        have lt : d i a < d i e := hpar i _ _ eq
        exact agree a (by omega)
  choose L rel using fun i => lab i H
  have rule (i e) : L i e = if strategic i e then some e else (parent i e).bind (L i) :=
    rel i e (hdep i _)
  have ancestor (i e a) (eq : L i e = some a) : d i a ≤ d i e := by
    induction e using WellFounded.induction (measure (d i)).wf with
    | h e ih =>
      rw [rule i e] at eq
      split at eq
      · exact le_of_eq (congrArg (d i) (Option.some.inj eq).symm)
      · cases hp : parent i e with
        | none => simp [hp] at eq
        | some b =>
          have lt : d i b < d i e := hpar i _ _ hp
          rw [hp] at eq
          exact (ih b lt eq).trans lt.le
  have forced (i e) (h : ¬strategic i e) : menu i (own i e) = {e} := by
    have mem : e ∈ menu i (own i e) := by simp [menu]
    have one : (menu i (own i e)).card = 1 := by
      have pos := card_pos.mpr ⟨e,mem⟩
      unfold strategic at h
      omega
    obtain ⟨a,ha⟩ := card_eq_one.mp one
    rw [ha,mem_singleton] at mem
    rw [ha,mem]
  have mass (i u) (hu : u ∈ U i) (e) : (L i e).elim (1:ℝ) u = u e := by
    induction e using WellFounded.induction (measure (d i)).wf with
    | h e ih =>
      rw [rule i e]
      by_cases h : strategic i e
      · rw [if_pos h]; rfl
      rw [if_neg h]
      have eq := hu.2 (own i e)
      rw [forced i e h,sum_singleton] at eq
      rw [eq]
      change _ = (parent i e).elim (1:ℝ) u
      cases hp : parent i e with
      | none => rfl
      | some a => exact ih a (hpar i _ _ hp)
  have unit (i) (k : ℕ) (h : ∀ e, d i e ≤ k → (menu i (own i e)).card = 1)
      (e) (he : d i e ≤ k) : L i e = none := by
    induction e using WellFounded.induction (measure (d i)).wf with
    | h e ih =>
      have non : ¬strategic i e := by unfold strategic; rw [h e he]; decide
      rw [rule i e,if_neg non]
      cases hp : parent i e with
      | none => rfl
      | some a =>
        have lt : d i a < d i e := hpar i _ _ hp
        exact ih a lt (lt.le.trans he)
  have lower (i) (h : ℕ) (hh : h < H) (e) (he : e ∈ A i h) : h ≤ d i e := by
    induction h generalizing e with
    | zero => exact Nat.zero_le _
    | succ h ih =>
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      have prev := hprev _ hh x hx
      have eq : parent i (act i x) = some (act i (up x)) := by
        unfold parent
        rw [hlegal _ hh x hx i,hrec _ hh _ prev i,if_neg (by omega)]
      have lt : d i (act i (up x)) < d i (act i x) := hpar i _ _ eq
      exact lt_of_le_of_lt (ih (by omega) _ (mem_image_of_mem _ prev)) lt
  have upper (i) (r : ℕ) : ∀ h, h+1+r = H → ∀ e ∈ A i h, d i e ≤ h := by
    induction r with
    | zero =>
      intro h eq e _
      have : d i e < H := hdep i _
      omega
    | succ r ih =>
      intro h eq e he
      obtain ⟨f,hf,hp⟩ := child i h (by omega) e he
      have lt : d i e < d i f := hpar i _ _ hp
      have := ih (h+1) (by omega) f hf
      omega
  have depth (i h) (hh : h < H) (e) (he : e ∈ A i h) : d i e = h :=
    le_antisymm (upper i (H-(h+1)) h (by omega) e he) (lower i h hh e he)
  refine ⟨L,rule,mass,depth,?_⟩
  intro pool key code width skip
  have kMass (i u) (hu : u ∈ U i) (e) : (key i e).elim (1:ℝ) u = u e := by
    cases pool
    · rfl
    · exact mass i u hu e
  have decode (i e) : code i e i = key i e := by simp [code,tag]
  have grow (i h) (hh : h+1 < H) : width i h ≤ width i (h+1) := by
    let back := fun a : E => (a i).bind (fun f =>
      if d i f = h+1 then (parent i f).bind (key i) else some f)
    have prev (e f) (he : e ∈ A i h) (hf : f ∈ A i (h+1)) (hp : parent i f = some e) :
        back (code i f) = key i e := by
      have df := depth i _ hh f hf
      have de := depth i h (by omega) e he
      have byChild : (some f).bind (fun x =>
          if d i x = h+1 then (parent i x).bind (key i) else some x) = key i e := by
        simp [df,hp]
      unfold back
      rw [decode]
      by_cases hp' : pool = true
      · have kept : key i f = L i f := by simp only [key,hp',if_true]
        rw [kept, rule i f]
        split
        · exact byChild
        · rw [hp]
          change (L i e).bind _ = _
          have keye : key i e = L i e := by simp only [key,hp',if_true]
          rw [keye]
          cases eq : L i e with
          | none => rfl
          | some a =>
            have ne : d i a ≠ h+1 := by have := ancestor i e a eq; omega
            simp [ne]
      · have kept : key i f = some f := by simp only [key,if_neg hp']
        rw [kept]
        exact byChild
    have sub : (A i h).image (code i) ⊆ ((A i (h+1)).image (code i)).image
        (fun a => tag i (back a)) := by
      intro a ha
      obtain ⟨e,he,rfl⟩ := mem_image.mp ha
      obtain ⟨f,hf,hp⟩ := child i h hh e he
      refine mem_image.mpr ⟨code i f,mem_image_of_mem _ hf,?_⟩
      simp only [prev e f he hf hp]
      rfl
    exact (card_le_card sub).trans card_image_le
  have single (i h) (hh : h < H) (hw : width i h ≤ 1)
      (e) (he : e ∈ A i h) : ¬strategic i e := by
    intro hs
    have sub : menu i (own i e) ⊆ A i h := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      intro f hf
      have legal := (mem_filter.mp hf).2.trans (hlegal h hh x hx i)
      obtain ⟨z,hz,_,eq⟩ := moves _ hh _ (hprev h hh _ hx) i f legal
      exact mem_image.mpr ⟨z,hz,eq⟩
    have same (a) (ha : a ∈ menu i (own i e)) : key i a = some a := by
      have sa : strategic i a := by
        unfold strategic
        rw [(mem_filter.mp ha).2]
        exact hs
      simp only [key,rule i a, if_pos sa, ite_self]
    have inj : Set.InjOn (code i) ↑(menu i (own i e)) := by
      intro a ha b hb eq
      have pair : key i a = key i b := (decode i a).symm.trans
        ((congrFun eq i).trans (decode i b))
      rw [same a ha,same b hb] at pair
      exact Option.some.inj pair
    have le := card_le_card (image_mono (code i) sub)
    rw [card_image_iff.mpr inj] at le
    exact (by decide : ¬(2:ℕ) ≤ 1) (le_trans hs (le.trans hw))
  have noAction (i h) (hh : h < H) (hw : skip i h) (e) (he : e ∈ A i h) : L i e = none := by
    rcases hw with small|all
    · induction h generalizing e with
      | zero =>
        rw [rule i e, if_neg (single i 0 hh small e he)]
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        unfold parent
        rw [hlegal _ hh _ hx, hrec 0 hh _ (hprev 0 hh _ hx)]
        rfl
      | succ h ih =>
        rw [rule i e, if_neg (single i (h+1) hh small e he)]
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        have prev := hprev _ hh _ hx
        unfold parent
        rw [hlegal _ hh _ hx,hrec _ hh _ prev,if_neg (by omega)]
        exact ih (by omega) _ (mem_image_of_mem _ prev) ((grow i h hh).trans small)
    · exact unit _ _ all e (depth i h hh e he).le
  refine ⟨grow,?_,fun _ _ => card_image_le,?_,noAction,?_⟩
  · intro i T a
    have eq : (range T).image (fun t => code i (a t)) = ((range T).image a).image (code i) := by
      rw [image_image]
      rfl
    rw [eq]
    exact card_image_le
  · intro off i R
    apply card_image_iff.mpr
    intro a _ b _ eq
    have pair : key i a = key i b := (decode i a).symm.trans
      ((congrFun eq i).trans (decode i b))
    simpa [key,off] using pair
  intro K active cost final omitted
  let project := fun (i : Fin 2) (u : D (i==1) → ℝ) (e : Fin (K i) × E) =>
    (e.2 (i==1)).elim (1:ℝ) u
  let ix := fun (i : Fin 2) (y : ↥(nodes H)) =>
    if h : ∃ a, (active i a).val + 1 = H then
      some (h.choose,code (i==1) (act (i==1) y.val)) else none
  refine ⟨project,ix,?_⟩
  intro label
  have exactMass (i : Fin 2) u (hu : u ∈ U (i==1)) (a : Fin (K i)) (e) :
      project i u (a, code (i==1) e) = u e := by
    simp only [project,decode]
    exact kMass _ _ hu _
  refine ⟨?_,fun i u hu h x _ => exactMass i u hu h _,?_,?_⟩
  · intro i e
    unfold project
    cases e.2 (i==1) with
    | none => exact Or.inr ⟨1,⟨zero_le_one,le_rfl⟩,fun _ _ => rfl⟩
    | some a => exact Or.inl ⟨a,fun _ _ => rfl⟩
  · intro i u hu y
    unfold ix
    split
    · exact exactMass i u hu _ _
    · rename_i h
      have all := (final i).resolve_left h
      have eq := mass _ _ hu (act (i==1) y.val)
      have hy : y.val ∈ nodes (H-1+1) := by
        rw [show H-1+1=H by omega]
        exact y.property
      rw [noAction _ _ (by omega : H-1 < H) all _ (mem_image_of_mem _ hy)] at eq
      exact eq
  · intro i j outside
    rcases omitted i j outside with fixed|forcedAll
    · exact Or.inl fixed
    right
    intro u hu v hv x hx
    have no := noAction (i==1) j.val j.isLt forcedAll (act (i==1) x) (mem_image_of_mem _ hx)
    have a := mass _ _ hu (act (i==1) x)
    have b := mass _ _ hv (act (i==1) x)
    rw [no] at a b
    exact a.symm.trans b

end AdaptiveFTRL.Foundations.LastAction
