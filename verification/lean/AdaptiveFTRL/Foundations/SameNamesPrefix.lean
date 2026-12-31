import Mathlib

namespace AdaptiveFTRL.Foundations.SameNamesPrefix
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 9000
open Finset Real
open scoped Classical

/- T is the training budget used in the shift and learning rates. R is
   the number of completed episodes in the common observation history.
   At time R the player in both runs has seen exactly the labels
   and losses indexed by s < R. No observation beyond that prefix enters
   the assumptions. The two runs may have different private trees.
   Each tree supplies its own maps from its labels to action names. A
   retained label consists of one optional action, stored using tag.
   For pooled observations this is the last action at a genuine choice.
   The empty label has mass one. No identification of unobserved parts of
   the two trees is required. The recorded menus are closed under parents.
   Matching named records imply identical sparse objectives on the common
   name space and identical probabilities at all revealed actions. For any
   pair of matching continuations (same names, menu sizes and parent
   links), this remains true for behavioral probabilities obtained from
   each round or by averaging the first R plans. At R = 0 the
   recommendation is the initial plan. If a parent has zero mass the
   rule assigns equal probability to every action on its menu. -/
theorem result {Names : Type} (D X E : Bool → Type)
    [∀ r, Fintype (D r)] [∀ r, Fintype (E r)] [∀ r, DecidableEq (E r)]
    (T R K : ℕ) (_hR : R ≤ T) (I m κ : ℝ)
    (own : ∀ r, D r → X r) (par : ∀ r, X r → Option (D r)) (dep : ∀ r, X r → ℕ)
    (hpar : ∀ r x e, par r x = some e → dep r (own r e) < dep r x)
    (name : ∀ r, D r → Names) (inj : ∀ r, Function.Injective (name r))
    (tag : ∀ r, Option (D r) → E r) (key : ∀ r, E r → Option (D r))
    (left : ∀ r e, key r (tag r e) = e)
    (select : Set (Option Names × Finset Names) → ((Names → ℝ) → ℝ) → (Names → ℝ))
    (recSet : ∀ r, ℕ → Set (X r))
    (closed : ∀ r t, t ≤ R → ∀ x ∈ recSet r t, ∀ e, par r x = some e → own r e ∈ recSet r t)
    (label : ∀ r, ℕ → Fin K → Option (D r)) (z : Bool → ℕ → Fin K → ℝ)
    (seen : ∀ r t, t ≤ R → ∀ s < t, ∀ h e, label r s h = some e → own r e ∈ recSet r t)
    (plans : ∀ r, ℕ → D r → ℝ) (n : ∀ r, ℕ → Fin K × E r → ℝ) :
    let menu := fun r x => univ.filter (fun e => own r e = x)
    let base := fun r (p : D r → ℝ) x => (par r x).elim (1:ℝ) p
    let form := fun r x => ((par r x).map (name r),(menu r x).image (name r))
    let info := fun r t => form r '' (recSet r t)
    let a := fun r t h => tag r (label r t h)
    let q := fun r t (e : Fin K × E r) => (key r e.2).elim (1:ℝ) (plans r t)
    let shift : ℝ := m / (3*m+2*T)
    let k := fun r h t => ((range t).image fun s => a r s h).card
    let scale := fun r h t => √((1+(k r h t:ℝ))/T)
    let b := fun r h t => 4*I + κ / scale r h t
    let g := fun r t (e : Fin K × E r) => b r e.1 t / (m + n r t e)
    let inc := fun r t (e : Fin K × E r) =>
      if a r t e.1 = e.2 then 1/(q r t e + g r t e) else 0
    let est := fun r t (e : Fin K × E r) =>
      if e.2 = a r t e.1 then z r t e.1/(q r t e + g r t e) else 0
    let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
    let weight := fun r t (e : Fin K × E r) =>
      scale r e.1 t * ((if 0 < n r t e then m else 0) + n r t e)
    let sparse := fun r t (x : Names → ℝ) => ∑ s ∈ range t, ∑ e : Fin K × E r
        with ∃ j < s+1, a r j e.1 = e.2,
      let y := (key r e.2).elim (1:ℝ) (fun d => x (name r d))
      y * est r s e + (weight r (s+1) e-weight r s e)*B y (q r s e)
    (∀ r e, n r 0 e = 0) →
    (∀ r t, t < R → ∀ e, n r (t+1) e = n r t e + inc r t e) →
    (∀ r t, t ≤ R →
      let v := select (info r t) (sparse r t)
      (∀ e, own r e ∈ recSet r t → plans r t e = v (name r e)) ∧
      (∀ e, own r e ∉ recSet r t →
        plans r t e = base r (plans r t) (own r e) / (menu r (own r e)).card)) →
    (∀ t ≤ R, info false t = info true t) →
    (∀ s < R, ∀ h, (label false s h).map (name false) =
                        (label true s h).map (name true)) →
    (∀ s < R, ∀ h, z false s h = z true s h) →
    let avg := fun r => if R = 0 then plans r 0 else ∑ j : Fin R, (R:ℝ)⁻¹ • plans r j.val
    let play := fun r (v : D r → ℝ) e =>
      if base r v (own r e) = 0 then 1 / ((menu r (own r e)).card:ℝ) else v e / base r v (own r e)
    let matchPath := fun pairs : D false → D true → Prop =>
      ∀ e f, pairs e f → name false e = name true f ∧
        (menu false (own false e)).card = (menu true (own true f)).card ∧
        ((par false (own false e) = none ∧ par true (own true f) = none) ∨
          ∃ l r, par false (own false e) = some l ∧ par true (own true f) = some r ∧ pairs l r)
    (∀ t ≤ R,
      sparse false t = sparse true t ∧
      (∀ e f, name false e = name true f → own false e ∈ recSet false (min (t+1) R) →
        plans false t e = plans true t f) ∧
      ∀ s < R, ∀ h, n false t (h,a false s h) = n true t (h,a true s h)) ∧
    ∀ pairs, matchPath pairs → ∀ e f, pairs e f →
      (∀ t ≤ R, plans false t e = plans true t f ∧
        play false (plans false t) e = play true (plans true t) f) ∧
      avg false e = avg true f ∧ play false (avg false) e = play true (avg true) f := by
  intro menu base form info a q shift k scale b g inc est B weight sparse
    start step update records labels losses avg play matchPath
  have locate (r e) (x : X r) : name r e ∈ (form r x).2 ↔ own r e = x := by
    change name r e ∈ (menu r x).image (name r) ↔ _
    constructor
    · intro he
      obtain ⟨d,hd,hd'⟩ := mem_image.mp he
      rw [← inj r hd']
      exact (mem_filter.mp hd).2
    · intro eq
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,eq⟩)
  have identify (r u : Bool) (t : ℕ) (rt : info r t = info u t)
      (e : D r) (f : D u) (nm : name r e = name u f) (seen' : own r e ∈ recSet r t) :
      own u f ∈ recSet u t ∧ form r (own r e) = form u (own u f) := by
    have mem : form r (own r e) ∈ info u t := rt ▸ Set.mem_image_of_mem _ seen'
    obtain ⟨x,hx,eq⟩ := mem
    have ef : name u f ∈ (form u x).2 := by
      rw [eq,← nm]
      exact (locate r e _).mpr rfl
    rw [(locate u f x).mp ef]
    exact ⟨hx,eq.symm⟩
  have planEq (t : ℕ) (ht : t ≤ R) (obj : sparse false t = sparse true t) :
      ∀ e f, name false e = name true f → own false e ∈ recSet false (min (t+1) R) →
        plans false t e = plans true t f := by
    let j := min (t+1) R
    have hj : j ≤ R := min_le_right _ _
    have ind (d : ℕ) : ∀ e, dep false (own false e) < d →
        ∀ f, name false e = name true f → own false e ∈ recSet false j →
        plans false t e = plans true t f := by
      induction d with
      | zero => intro e he; exact False.elim (Nat.not_lt_zero _ he)
      | succ d ih =>
        intro e depth f nm hx
        have both := identify false true j (records j hj) e f nm hx
        by_cases recorded : own false e ∈ recSet false t
        · have right := (identify false true t (records t ht) e f nm recorded).1
          rw [(update false t ht).1 e recorded,(update true t ht).1 f right,records t ht,obj,nm]
        · have right : own true f ∉ recSet true t := fun h =>
            recorded (identify true false t (records t ht).symm f e nm.symm h).1
          rw [(update false t ht).2 e recorded,(update true t ht).2 f right]
          have card : (menu false (own false e)).card = (menu true (own true f)).card := by
            have eq : (menu false (own false e)).image (name false) =
                (menu true (own true f)).image (name true) := congrArg Prod.snd both.2
            rw [← card_image_of_injective _ (inj false),eq,card_image_of_injective _ (inj true)]
          rw [card]
          congr 1
          have rel : (par false (own false e)).map (name false) =
              (par true (own true f)).map (name true) := congrArg Prod.fst both.2
          unfold base
          cases l : par false (own false e) with
          | none =>
            cases r : par true (own true f) with
            | none => rfl
            | some p => simp [l,r] at rel
          | some p =>
            cases r : par true (own true f) with
            | none => simp [l,r] at rel
            | some v =>
              simp only [l,r,Option.map_some,Option.some.injEq] at rel
              exact ih p ((hpar false _ _ l).trans_le (Nat.le_of_lt_succ depth)) v rel
                (closed false j hj _ hx p l)
    exact fun e => ind _ e (Nat.lt_succ_self _)
  let code := fun r (e : E r) => (key r e).map (name r)
  have read (r s h) : code r (a r s h) = (label r s h).map (name r) := by
    unfold code a
    rw [left]
  have agree (s) (hs : s < R) (h) : code false (a false s h) = code true (a true s h) := by
    rw [read,read,labels s hs]
  have recover (r s u h) (eq : code r (a r s h) = code r (a r u h)) :
      a r s h = a r u h := by
    rw [read,read] at eq
    unfold a
    apply congrArg (tag r)
    cases x : label r s h <;> cases y : label r u h <;> simp [x,y,(inj r).eq_iff] at eq ⊢
    exact eq
  have sameEvent (s u) (hs : s < R) (hu : u < R) h :
      a false s h = a false u h ↔ a true s h = a true u h := by
    constructor
    · intro he
      apply recover
      rw [← agree s hs,← agree u hu,he]
    · intro he
      apply recover
      rw [agree s hs,agree u hu,he]
  have distinct (r t h) : k r h t =
      ((range t).image fun s => code r (a r s h)).card := by
    have unique : Set.InjOn (code r) ((range t).image (fun s => a r s h) : Finset (E r)) := by
      intro x hx y hy he
      obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hy
      exact recover _ _ _ _ he
    unfold k
    rw [← card_image_iff.mpr unique,image_image]
    rfl
  have scales (t) (ht : t ≤ R) (h) : scale false h t = scale true h t := by
    have eq : ((range t).image fun s => code false (a false s h)) =
        ((range t).image fun s => code true (a true s h)) :=
      image_congr (fun s hs => agree s ((mem_range.mp hs).trans_le ht) h)
    unfold scale
    rw [distinct false,distinct true,eq]
  let atLabel := fun r s h => (h,a r s h)
  have proj (t : ℕ) (ht : t < R) (s) (hs : s ≤ t) (h)
      (rule : ∀ e f, name false e = name true f → own false e ∈ recSet false (min (t+1) R) →
        plans false t e = plans true t f) :
      q false t (atLabel false s h) = q true t (atLabel true s h) := by
    have he := labels s (hs.trans_lt ht) h
    change (key false (a false s h)).elim _ _ = (key true (a true s h)).elim _ _
    unfold a
    rw [left,left]
    cases l : label false s h with
    | none =>
      cases r : label true s h with
      | none => rfl
      | some p => simp [l,r] at he
    | some p =>
      cases r : label true s h with
      | none => simp [l,r] at he
      | some v =>
        simp only [l,r,Option.map_some,Option.some.injEq] at he
        exact rule p v he (seen false _ (min_le_right _ _) s (lt_min (by omega) (hs.trans_lt ht)) h p l)
  let hit := fun r s => univ.filter (fun e : Fin K × E r => ∃ j < s+1, a r j e.1 = e.2)
  have pairSum (s : ℕ) (hs : s < R) (f : Fin K × E false → ℝ) (u : Fin K × E true → ℝ)
      (equal : ∀ l ≤ s, ∀ h, f (atLabel false l h) = u (atLabel true l h)) :
      ∑ e ∈ hit false s, f e = ∑ e ∈ hit true s, u e := by
    have occ (r) : ∀ e ∈ hit r s, ∃ l ≤ s, atLabel r l e.1 = e := by
      rintro ⟨h,x⟩ hx
      obtain ⟨l,hl,e⟩ := (mem_filter.mp hx).2
      exact ⟨l,Nat.le_of_lt_succ hl,Prod.ext rfl e⟩
    have yes (r l h) (le : l ≤ s) : atLabel r l h ∈ hit r s :=
      mem_filter.mpr ⟨mem_univ _,l,Nat.lt_succ_of_le le,rfl⟩
    have correspond (l j) (hl : l ≤ s) (hj : j ≤ s) (h g) :
        atLabel false l h = atLabel false j g ↔ atLabel true l h = atLabel true j g := by
      by_cases h' : h = g
      · subst g
        simp only [atLabel,Prod.mk.injEq,true_and]
        exact sameEvent l j (hl.trans_lt hs) (hj.trans_lt hs) h
      · simp [atLabel,h']
    choose row le back using occ false
    apply sum_bij (fun e he => atLabel true (row e he) e.1)
    · exact fun e he => yes _ _ _ (le e he)
    · intro e he d hd eq
      exact (back e he).symm.trans
        (((correspond _ _ (le e he) (le d hd) _ _).mpr eq).trans (back d hd))
    · intro d hd
      obtain ⟨l,hl,ld⟩ := occ true d hd
      let e := atLabel false l d.1
      have he := yes false l d.1 hl
      refine ⟨e,he,?_⟩
      exact ((correspond _ _ (le e he) hl e.1 d.1).mp (back e he)).trans ld
    · intro e he
      exact (congrArg f (back e he).symm).trans (equal _ (le e he) e.1)
  have main : ∀ t ≤ R,
      sparse false t = sparse true t ∧
      (∀ e f, name false e = name true f → own false e ∈ recSet false (min (t+1) R) →
        plans false t e = plans true t f) ∧
      ∀ s < R, ∀ h, n false t (h,a false s h) = n true t (h,a true s h) := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have prev (l) (hl : l < t) := ih l hl (hl.le.trans ht)
      have qc (l j) (hl : l < t) (hj : j ≤ l) (h) :
          q false l (atLabel false j h) = q true l (atLabel true j h) :=
        proj _ (hl.trans_le ht) j hj h (prev l hl).2.1
      have gc (l j) (hl : l < t) (hj : j < R) (h) :
          g false l (atLabel false j h) = g true l (atLabel true j h) := by
        unfold g b
        rw [(prev l hl).2.2 j hj h]
        exact congrArg (fun y : ℝ => (4*I + κ/y)/(m+n true l (atLabel true j h)))
          (scales l (hl.le.trans ht) h)
      have counts (l) (hl : l ≤ t) (j) (hj : j < R) (h) :
          n false l (atLabel false j h) = n true l (atLabel true j h) := by
        cases l with
        | zero => rw [start,start]
        | succ l =>
          have lt : l < t := hl
          have le := lt.trans_le ht
          rw [step false l le,step true l le,(prev l lt).2.2 j hj h]
          apply congrArg (fun y : ℝ => n true l (atLabel true j h) + y)
          by_cases event : a false l h = a false j h
          · have match' := (sameEvent l j le hj h).mp event
            have e₀ : atLabel false j h = atLabel false l h := Prod.ext rfl event.symm
            have e₁ : atLabel true j h = atLabel true l h := Prod.ext rfl match'.symm
            have updateEq (r : Bool) : inc r l (atLabel r l h) =
                1/(q r l (atLabel r l h) + g r l (atLabel r l h)) := if_pos rfl
            rw [e₀,e₁,updateEq,updateEq,qc l l lt le_rfl,gc l l lt le]
          · have miss := mt (sameEvent l j le hj h).mpr event
            have il : inc false l (atLabel false j h) = 0 := if_neg event
            have ir : inc true l (atLabel true j h) = 0 := if_neg miss
            rw [il,ir]
      have weights (l j) (hl : l ≤ t) (hj : j < R) (h) :
          weight false l (atLabel false j h) = weight true l (atLabel true j h) := by
        unfold weight
        rw [counts l hl j hj h]
        exact congrArg (fun y : ℝ => y * ((if 0 < n true l (atLabel true j h) then m else 0)
            + n true l (atLabel true j h))) (scales l (hl.trans ht) h)
      have obj : sparse false t = sparse true t := by
        funext x
        unfold sparse
        apply sum_congr rfl
        intro l hl
        have lt := mem_range.mp hl
        have le := lt.trans_le ht
        apply pairSum l le
        intro j hj h
        have jt := hj.trans_lt le
        have eq : est false l (atLabel false j h) = est true l (atLabel true j h) := by
          change (if a false j h = a false l h then z false l h /
            (q false l (atLabel false j h) + g false l (atLabel false j h)) else 0) =
            (if a true j h = a true l h then z true l h /
            (q true l (atLabel true j h) + g true l (atLabel true j h)) else 0)
          by_cases e : a false j h = a false l h
          · rw [if_pos e,if_pos ((sameEvent j l jt le h).mp e),losses l le,qc l j lt hj,gc l j lt jt]
          · rw [if_neg e,if_neg (mt (sameEvent j l jt le h).mpr e)]
        have evalEq :
            (key false (atLabel false j h).2).elim (1:ℝ) (fun d => x (name false d)) =
            (key true (atLabel true j h).2).elim (1:ℝ) (fun d => x (name true d)) := by
          have namedValue (r) : (key r (atLabel r j h).2).elim (1:ℝ) (fun d => x (name r d)) =
              (code r (a r j h)).elim (1:ℝ) x := by
            unfold code
            change (key r (a r j h)).elim _ _ = _
            cases key r (a r j h) <;> rfl
          rw [namedValue,namedValue,agree j jt]
        rw [evalEq,eq,weights (l+1) j lt jt,weights l j lt.le jt,qc l j lt hj]
      exact ⟨obj,planEq t ht obj,counts t le_rfl⟩
  refine ⟨main,?_⟩
  intro pairs matched
  have ancestor (v : D false → ℝ) (w : D true → ℝ) (e f) (pair : pairs e f)
      (earlier : ∀ l r, dep false (own false l) < dep false (own false e) →
        pairs l r → v l = w r) :
      base false v (own false e) = base true w (own true f) := by
    unfold base
    rcases (matched e f pair).2.2 with ⟨fl,fr⟩|⟨l,r,fl,fr,rel⟩
    · rw [fl,fr]
      rfl
    · rw [fl,fr]
      exact earlier l r (hpar false _ _ fl) rel
  have same (t) (ht : t ≤ R) (e f) (pair : pairs e f) :
      plans false t e = plans true t f := by
    have ind (d : ℕ) : ∀ l r, dep false (own false l) < d → pairs l r →
        plans false t l = plans true t r := by
      induction d with
      | zero => intro l r hl; exact False.elim (Nat.not_lt_zero _ hl)
      | succ d ih =>
        intro l r hl rel
        obtain ⟨nm,size,_⟩ := matched l r rel
        by_cases recorded : own false l ∈ recSet false t
        · have right := (identify false true t (records t ht) l r nm recorded).1
          rw [(update false t ht).1 l recorded,(update true t ht).1 r right,records t ht,
            (main t ht).1,nm]
        · have right : own true r ∉ recSet true t := fun h =>
            recorded (identify true false t (records t ht).symm r l nm.symm h).1
          have mass := ancestor (plans false t) (plans true t) l r rel
            (fun v w early hw => ih v w (early.trans_le (Nat.le_of_lt_succ hl)) hw)
          rw [(update false t ht).2 l recorded,(update true t ht).2 r right,mass,size]
    exact ind _ _ _ (Nat.lt_succ_self _) pair
  have value (e f) (pair : pairs e f) : avg false e = avg true f := by
    by_cases h : R = 0
    · simp only [avg,if_pos h]
      exact same 0 (Nat.zero_le _) e f pair
    simp only [avg,if_neg h,Finset.sum_apply,Pi.smul_apply]
    apply sum_congr rfl
    intro j _
    rw [same _ j.isLt.le e f pair]
  have equal (v : D false → ℝ) (w : D true → ℝ) (e f) (pair : pairs e f)
      (agree' : ∀ l r, pairs l r → v l = w r) : play false v e = play true w f := by
    have mass := ancestor v w e f pair (fun l r _ => agree' l r)
    unfold play
    rw [mass,agree' e f pair,(matched e f pair).2.1]
  intro e f pair
  exact ⟨fun t ht => ⟨same t ht e f pair,equal _ _ _ _ pair (same t ht)⟩,
    value e f pair,equal _ _ _ _ pair value⟩

end AdaptiveFTRL.Foundations.SameNamesPrefix
