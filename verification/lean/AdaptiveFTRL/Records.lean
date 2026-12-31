import AdaptiveFTRL.Ties

/-!
# The recorded-tree learner

The selector takes menus and an objective in the name space only. A run extends by uniform
play at unrecorded menus. For two identical observation prefixes the plans and cumulative
estimates coincide. The information supplied at a stage can be a single action, a pooled
action, or the constant label.
-/

namespace AdaptiveFTRL.Named

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000

lemma equal_siblings {A D X : Type} [Fintype D] (name : D → A) (hn : Function.Injective name)
    (own : D → X) (par : X → Option D) (R : Set X) (f : (A → ℝ) → ℝ) (x : A → ℝ) :
    let menu := fun z ↦ univ.filter (fun d ↦ own d = z)
    let form := fun z ↦ ((par z).map name, (menu z).image name)
    Best (form '' R) f x →
    ∀ a b, own a = own b → own a ∈ R →
      (∀ z ∈ R, par z ≠ some a ∧ par z ≠ some b) →
      (∀ y, (∀ d, d ≠ a → d ≠ b → y (name d) = x (name d)) → f y = f x) →
      x (name a) = x (name b) := by
  intro menu form best a b same recorded leaf ind
  have finite : (names (form '' R)).Finite := by
    apply (Set.finite_range name).subset
    rintro i ⟨_, ⟨z, _hz, rfl⟩, hi⟩
    obtain ⟨d, _, hd⟩ := mem_image.mp hi
    exact ⟨d, hd⟩
  have mem (e : D) (z : X) : name e ∈ (form z).2 ↔ own e = z := by
    change name e ∈ (menu z).image name ↔ _
    simp [menu, mem_image, hn.eq_iff]
  refine best.equal finite ⟨_, ⟨_, recorded, rfl⟩, (mem _ _).mpr rfl⟩
    ⟨_, ⟨_, recorded, rfl⟩, (mem _ _).mpr same.symm⟩ ?_ ?_ ?_
  · rintro _ ⟨z, _, rfl⟩
    rw [mem, mem, same]
  · rintro _ ⟨z, hz, rfl⟩
    have hp := leaf z hz
    change (par z).map name ≠ some (name a) ∧ (par z).map name ≠ some (name b)
    cases h : par z <;> simp [hn.eq_iff, h] at hp ⊢
    exact hp
  · exact fun y he ↦ ind y fun d ha hb ↦ he _ (fun h ↦ ha (hn h)) (fun h ↦ hb (hn h))

set_option maxHeartbeats 8000000 in
theorem learner {A : Type} :
    let P := A → ℝ
    ∃ pick : View A → (P → ℝ) → P,
    ∀ {D X : Type} [Fintype D] (name : D → A) (_hn : Function.Injective name)
      (H : ℕ) (own : D → X) (par : X → Option D) (dep : X → ℕ)
      (_hmenu : ∀ x, ∃ e, own e = x) (_hdep : ∀ x, dep x < H)
      (_hpar : ∀ x e, par x = some e → dep (own e) < dep x)
      {E Ω : Type} [Fintype E] (K T : ℕ) (I κ : ℝ)
      (_hT : 0 < T) (_hi : 0 < I)
      (M : Ω → ℕ → Set X) (_cl : ∀ ω s x, x ∈ M ω s → ∀ e, par x = some e → own e ∈ M ω s)
      (a : Ω → ℕ → Fin K → E) (z : Ω → ℕ → Fin K → ℝ)
      (readKey : E → Option D)
      (_seen : ∀ ω s h e, readKey (a ω s h) = some e → own e ∈ M ω s),
    let menu := fun x => univ.filter (fun e => own e = x)
    let base := fun (q : D → ℝ) x => (par x).elim (1:ℝ) q
    let U : Set (D → ℝ) := {q | (∀ e, 0 ≤ q e) ∧ ∀ x, ∑ e ∈ menu x, q e = base q x}
    let R := fun ω t => {x | ∃ s < t, x ∈ M ω s}
    let form := fun x => ((par x).map name,(menu x).image name)
    let info := fun ω t => form '' R ω t
    let project := fun (u : D → ℝ) (e : Fin K × E) => (readKey e.2).elim (1:ℝ) u
    let Q := project '' U
    let W := Fin K × E → ℝ
    let k := fun ω h t => ((range t).image fun s => a ω s h).card
    let scale := fun ω t h => √((1+(k ω h t:ℝ))/T)
    let shift : ℝ := 4 * I / (9 * T)
    let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
    ∃ (plans : Ω → ℕ → D → ℝ) (n : Ω → ℕ → W),
      let q := fun ω t => project (plans ω t)
      let g := fun ω t (e : Fin K × E) =>
        offset I κ (scale ω t e.1) (n ω t e)
      let inc := fun ω t (e : Fin K × E) =>
        if a ω t e.1 = e.2 then 1/(q ω t e + g ω t e) else 0
      let est := fun ω t (e : Fin K × E) =>
        z ω t e.1 * inc ω t e
      let weight := fun ω t (e : Fin K × E) =>
        AdaptiveFTRL.weight (scale ω t e.1) (n ω t e)
      let F := fun ω t (x : W) => ∑ s ∈ range t, ∑ e,
        (x e * est ω s e + (weight ω (s+1) e-weight ω s e)*B (x e) (q ω s e))
      let sparse := fun ω t (x : P) => ∑ s ∈ range t, ∑ e : Fin K × E
          with ∃ j < s+1, a ω j e.1 = e.2,
        let r := (readKey e.2).elim (1:ℝ) (fun d => x (name d))
        r * est ω s e + (weight ω (s+1) e-weight ω s e)*B r (q ω s e)
      (∀ ω e, n ω 0 e = 0) ∧
      (∀ ω t e, n ω (t+1) e = n ω t e + inc ω t e) ∧
      (∀ ω t, t ≤ T → plans ω t ∈ U ∧ (∀ x ∈ Q, F ω t (q ω t) ≤ F ω t x) ∧
        (∀ e, own e ∈ R ω t → plans ω t e = pick (info ω t) (sparse ω t) (name e)) ∧
        (∀ e, own e ∉ R ω t → plans ω t e = base (plans ω t) (own e) / (menu (own e)).card) ∧
        (∀ x : P, sparse ω t x = F ω t (project (fun d => x (name d)))) ∧
        Best (info ω t) (sparse ω t) (pick (info ω t) (sparse ω t)) ∧
        (∀ d l, own d = own l → own d ∈ R ω t →
          (∀ x ∈ R ω t, par x ≠ some d ∧ par x ≠ some l) →
          (∀ j < t, ∀ h, readKey (a ω j h) ≠ some d ∧ readKey (a ω j h) ≠ some l) →
          plans ω t d = plans ω t l)) ∧
      ∀ ω τ t, (∀ s < t, M ω s = M τ s ∧ a ω s = a τ s ∧ z ω s = z τ s) →
        plans ω t = plans τ t ∧ n ω t = n τ t := by
  have support {E Ω : Type} [Fintype E] (K T : ℕ) (I κ : ℝ)
      (Q : Set (Fin K × E → ℝ)) (a : Ω → ℕ → Fin K → E) (z : Ω → ℕ → Fin K → ℝ)
      (q n : Ω → ℕ → Fin K × E → ℝ) (init : ∀ ω e, n ω 0 e = 0) :
      let P := Fin K × E → ℝ
      let k := fun ω h t => ((range t).image fun s => a ω s h).card
      let scale := fun ω t h => √((1+(k ω h t:ℝ))/T)
      let shift : ℝ := 4 * I / (9 * T)
      let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
      let g := fun ω t (e : Fin K × E) =>
        offset I κ (scale ω t e.1) (n ω t e)
      let inc := fun ω t (e : Fin K × E) =>
        if a ω t e.1 = e.2 then 1/(q ω t e + g ω t e) else 0
      let est := fun ω t (e : Fin K × E) =>
        z ω t e.1 * inc ω t e
      let weight := fun ω t (e : Fin K × E) =>
        AdaptiveFTRL.weight (scale ω t e.1) (n ω t e)
      let term := fun ω s (x : P) e =>
        x e * est ω s e + (weight ω (s+1) e-weight ω s e)*B (x e) (q ω s e)
      let F := fun ω t (x : P) => ∑ s ∈ range t, ∑ e, term ω s x e
      let seen := fun ω t (e : Fin K × E) => ∃ j < t, a ω j e.1 = e.2
      let project := fun ω t (x : P) (e : Fin K × E) => if seen ω t e then x e else 0
      let visible := fun ω t (x : P) =>
        ∑ s ∈ range t, ∑ e with seen ω t e, term ω s x e
      (∀ ω t, t < T → ∀ e, n ω (t+1) e = n ω t e + inc ω t e) →
      ∀ t ≤ T,
        (∀ ω e, ¬ seen ω t e → n ω t e = 0 ∧ weight ω t e = 0 ∧
          ∀ s < t, ∀ x, term ω s x e = 0) ∧
        (∀ ω x, F ω t x = visible ω t (project ω t x)) ∧
        (∀ ω x y, (∀ e, seen ω t e → x e = y e) → F ω t x = F ω t y) ∧
        (∀ ω x, x ∈ Q → (IsMinOn (F ω t) Q x ↔
          IsMinOn (visible ω t) (project ω t '' Q) (project ω t x))) ∧
        (∀ ω τ, (∀ s < t, a ω s = a τ s) →
          (∀ s < t, ∀ h, q ω s (h,a ω s h) = q τ s (h,a ω s h)) →
          ∀ j ≤ t, n ω j = n τ j) ∧
        (∀ ω τ, (∀ s < t, a ω s = a τ s ∧ z ω s = z τ s) →
          (∀ s < t, ∀ e, seen ω (s+1) e → q ω s e = q τ s e) →
          ∀ j ≤ t, n ω j = n τ j ∧ F ω j = F τ j) := by
    intro P k scale shift B g inc est weight term F seen project visible update t ht
    have zero (ω : Ω) (j : ℕ) (hj : j ≤ T) (e) (off : ¬seen ω j e) :
        n ω j e = 0 := by
      induction j with
      | zero => exact init ω e
      | succ j ih =>
        have miss : a ω j e.1 ≠ e.2 := fun h => off ⟨j,lt_add_one j,h⟩
        have prior : ¬ seen ω j e := by
          rintro ⟨s,hs,eq⟩
          exact off ⟨s,Nat.lt_succ_of_lt hs,eq⟩
        rw [update ω j hj e,ih (Nat.le_of_succ_le hj) prior]
        simp [inc,miss]
    have noWeight (ω : Ω) (j : ℕ) (hj : j ≤ T) (e) (off : ¬seen ω j e) :
        weight ω j e = 0 := by simp [weight, AdaptiveFTRL.weight,zero ω j hj e off]
    have noTerm (ω : Ω) (s : ℕ) (hs : s < T) (e) (off : ¬seen ω (s+1) e) (x : P) :
        term ω s x e = 0 := by
      have miss : e.2 ≠ a ω s e.1 := fun h => off ⟨s,lt_add_one s,h.symm⟩
      have prior : ¬ seen ω s e := by
        rintro ⟨j,hj,eq⟩
        exact off ⟨j,Nat.lt_succ_of_lt hj,eq⟩
      simp [term,est,inc,Ne.symm miss,noWeight ω (s+1) hs e off,noWeight ω s hs.le e prior]
    have support (ω : Ω) (e) (off : ¬seen ω t e) (s : ℕ) (hs : s < t) (x : P) :
        term ω s x e = 0 := by
      apply noTerm ω s (hs.trans_le ht) e _ x
      rintro ⟨j,hj,eq⟩
      exact off ⟨j,hj.trans_le hs,eq⟩
    have restrictF (ω : Ω) (x : P) : F ω t x = visible ω t (project ω t x) := by
      apply sum_congr rfl
      intro s hs
      rw [← sum_subset (filter_subset (seen ω t) univ)
        (fun e _ h => support ω e (fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)) s
          (mem_range.mp hs) x)]
      apply sum_congr rfl
      intro e he
      simp only [term,project,if_pos (mem_filter.mp he).2]
    have scales (ω τ : Ω) (ha : ∀ s < t, a ω s = a τ s) (j) (hj : j ≤ t) (h) :
        scale ω j h = scale τ j h := by
      have eq : k ω h j = k τ h j := by
        apply congrArg Finset.card
        apply image_congr
        intro s hs
        simp only [ha s ((mem_range.mp hs).trans_le hj)]
      unfold scale
      rw [eq]
    have counts (ω τ : Ω) (ha : ∀ s < t, a ω s = a τ s)
        (hq : ∀ s < t, ∀ h, q ω s (h,a ω s h) = q τ s (h,a ω s h))
        (j) (hj : j ≤ t) : n ω j = n τ j := by
      induction j with
      | zero => funext e; rw [init,init]
      | succ j ih =>
        have lt : j < t := hj
        funext e
        rw [update ω j (lt.trans_le ht),update τ j (lt.trans_le ht)]
        unfold inc g
        rw [← ha j lt,ih lt.le,scales ω τ ha j lt.le]
        by_cases hit : a ω j e.1 = e.2
        · have he := hq j lt e.1
          rw [hit,Prod.mk.eta] at he
          rw [he]
        · simp [hit]
    refine ⟨fun ω e h => ⟨zero ω t ht e h,noWeight ω t ht e h,support ω e h⟩,
      restrictF,?_,?_,counts,?_⟩
    · intro ω x y agree
      have eq : project ω t x = project ω t y := by
        funext e
        by_cases h : seen ω t e
        · simp [project,h,agree e h]
        · simp [project,h]
      rw [restrictF,restrictF,eq]
    · intro ω x _
      constructor
      · intro opt y hy
        obtain ⟨u,hu,rfl⟩ := hy
        change visible ω t (project ω t x) ≤ visible ω t (project ω t u)
        rw [← restrictF,← restrictF]
        exact opt hu
      · intro opt y hy
        change F ω t x ≤ F ω t y
        rw [restrictF,restrictF]
        exact opt (Set.mem_image_of_mem _ hy)
    · intro ω τ obs agree j hj
      have ha : ∀ s < t, a ω s = a τ s := fun s hs => (obs s hs).1
      have cn := counts ω τ ha (fun s hs h =>
        agree s hs (h,a ω s h) ⟨s,lt_add_one s,rfl⟩)
      refine ⟨cn j hj,?_⟩
      funext x
      apply sum_congr rfl
      intro s hs
      have st := (mem_range.mp hs).trans_le hj
      apply sum_congr rfl
      intro e _
      by_cases h : seen ω (s+1) e
      · unfold term est inc weight g
        rw [ha s st,(obs s st).2,agree s st e h,cn s st.le,cn (s+1) st,
          scales ω τ ha s st.le,scales ω τ ha (s+1) st]
      · have off : ¬seen τ (s+1) e := by
          rintro ⟨l,hl,eql⟩
          exact h ⟨l,hl,by rw [ha l (hl.trans_le st)]; exact eql⟩
        rw [noTerm ω s (st.trans_le ht) e h,noTerm τ s (st.trans_le ht) e off]

  intro P
  obtain ⟨pick,valid⟩ := chooser (A := A)
  refine ⟨pick,?_⟩
  intro D X _ name hn H own par dep hmenu hdep hpar E Ω _ K T I κ hT hi M cl a z
    readKey seen menu base U R form info project Q W k scale shift B
  have realize (S : Set X) (f : W → ℝ) :
      ∃ u : D → ℝ, (∀ x ∈ S, ∀ e, par x = some e → own e ∈ S) →
        ContinuousOn (fun u => f (project u)) U →
        (∀ u v : D → ℝ, (∀ e, own e ∈ S → u e = v e) → f (project u) = f (project v)) →
        let ob := fun x : P => f (project (fun d => x (name d)))
        let b := form '' S
        let v := pick b ob
        u ∈ U ∧ IsMinOn (fun u => f (project u)) U u ∧
        (∀ e, own e ∈ S → u e = v (name e)) ∧
        (∀ e, own e ∉ S → u e = base u (own e) / (menu (own e)).card) ∧
        Best b ob v := by
    by_cases ok : (∀ x ∈ S, ∀ e, par x = some e → own e ∈ S) ∧
        ContinuousOn (fun u => f (project u)) U ∧
        (∀ u v : D → ℝ, (∀ e, own e ∈ S → u e = v e) → f (project u) = f (project v))
    · obtain ⟨best,u,hu,opt,hv,rest⟩ := valid name hn H own par dep hmenu hdep hpar
        S ok.1 (fun u => f (project u)) ok.2.1 ok.2.2
      exact ⟨u,fun _ _ _ => ⟨hu,opt,hv,rest,best⟩⟩
    · exact ⟨0,fun h1 h2 h3 => (ok ⟨h1,h2,h3⟩).elim⟩
  choose select works using realize
  have shiftpos : 0 < shift := by unfold shift; positivity
  let G := fun (d : Fin K → ℝ) (v : W) (e : Fin K × E) =>
    offset I κ (d e.1) (v e)
  let wt := fun (d : Fin K → ℝ) (v : W) (e : Fin K × E) =>
    AdaptiveFTRL.weight (d e.1) (v e)
  let State := W × (W → ℝ)
  let step := fun (ω : Ω) (t : ℕ) (d d' : Fin K → ℝ) (s : State) =>
    let u := project (select (R ω t) s.2)
    let v : W := fun e => s.1 e +
      if a ω t e.1 = e.2 then 1/(u e + G d s.1 e) else 0
    let r : W := fun e =>
      z ω t e.1 * (if a ω t e.1 = e.2 then 1 / (u e + G d s.1 e) else 0)
    (v, fun x : W => s.2 x + ∑ e, (x e * r e + (wt d' v e - wt d s.1 e)*B (x e) (u e)))
  let run := fun (ω : Ω) => Nat.rec (motive := fun _ => State)
    (0,0) (fun t => step ω t (scale ω t) (scale ω (t+1)))
  let plans := fun ω t => select (R ω t) (run ω t).2
  let n := fun ω t => (run ω t).1
  refine ⟨plans,n,?_⟩
  intro q g inc est weight F sparse
  have next (ω : Ω) (t : ℕ) :
      run ω (t+1) = step ω t (scale ω t) (scale ω (t+1)) (run ω t) := rfl
  have update (ω : Ω) (t : ℕ) (e) : n ω (t+1) e = n ω t e + inc ω t e := rfl
  have obj (ω : Ω) (t : ℕ) (x : W) : (run ω t).2 x = F ω t x := by
    induction t with
    | zero => simp [F,run]
    | succ t ih =>
      unfold F at ih ⊢
      rw [sum_range_succ,← ih]
  have cont (ω : Ω) (t : ℕ) : ContinuousOn (fun u => F ω t (project u)) U := by
    unfold F
    apply continuousOn_finsetSum
    intro s _
    apply continuousOn_finsetSum
    intro e _
    have c : ContinuousOn (fun u => project u e) U := by
      unfold project
      cases readKey e.2 with
      | none => exact continuousOn_const
      | some a => exact (continuous_apply a).continuousOn
    have pos (u) (hu : u ∈ U) : 0 ≤ project u e := by
      unfold project
      cases readKey e.2 with
      | none => exact zero_le_one
      | some a => exact hu.1 a
    have l := (c.add (continuousOn_const (c := shift))).log
      (fun x hx => (add_pos_of_nonneg_of_pos (pos x hx) shiftpos).ne')
    unfold B
    exact (c.mul continuousOn_const).add
      (continuousOn_const.mul ((((c.add continuousOn_const).mul
        (l.sub continuousOn_const)).sub c).add continuousOn_const))
  have init : ∀ ω e, n ω 0 e = 0 := fun _ _ => rfl
  have aux (t : ℕ) (ht : t ≤ T) :=
    support K T I κ Set.univ a z q n init (fun ω s _ => update ω s) t ht
  refine ⟨init,update,?_,?_⟩
  · intro ω t ht
    have clR (x) (hx : x ∈ R ω t) (e) (he : par x = some e) : own e ∈ R ω t := by
      obtain ⟨s,hs,h⟩ := hx
      exact ⟨s,hs,cl ω s x h e he⟩
    have same (u v) (eq : ∀ e, own e ∈ R ω t → u e = v e) :
        F ω t (project u) = F ω t (project v) := by
      apply (aux t ht).2.2.1
      intro e he
      obtain ⟨s,hs,hit⟩ := he
      unfold project
      cases h : readKey e.2 with
      | none => rfl
      | some d => exact eq d ⟨s,hs,seen ω s e.1 d (by rw [hit]; exact h)⟩
    have sp : sparse ω t = fun x : P => F ω t (project (fun d => x (name d))) := by
      funext x
      apply sum_congr rfl
      intro s hs
      apply sum_subset (filter_subset _ _)
      intro e _ off
      have miss : ¬∃ j < s+1, a ω j e.1 = e.2 := fun hit => off (mem_filter.mpr ⟨mem_univ _,hit⟩)
      exact ((aux (s+1) ((mem_range.mp hs).trans_le ht)).1 ω e miss).2.2 s
        (lt_add_one _) (project (fun d => x (name d)))
    have eq : plans ω t = select (R ω t) (F ω t) := by
      unfold plans
      rw [show (run ω t).2 = F ω t from funext (obj ω t)]
    obtain ⟨hu,ho,known,other,best⟩ := works (R ω t) (F ω t) clR (cont ω t) same
    rw [← eq] at hu ho known other
    rw [sp]
    refine ⟨hu, ?_, known, other, fun _ ↦ rfl, best, ?_⟩
    · rintro _ ⟨u,h,rfl⟩
      exact ho h
    · intro d l shared hd leaf off
      have hl : own l ∈ R ω t := shared ▸ hd
      rw [known d hd, known l hl]
      refine equal_siblings name hn own par (R ω t) _ _ best d l shared hd leaf ?_
      intro y he
      apply (aux t ht).2.2.1
      intro e he'
      obtain ⟨j, hj, hit⟩ := he'
      have hh := off j hj e.1
      rw [hit] at hh
      unfold project
      cases hk : readKey e.2 with
      | none => rfl
      | some g =>
        rw [hk] at hh
        exact he g (fun heq ↦ hh.1 (congrArg some heq)) (fun heq ↦ hh.2 (congrArg some heq))
  · intro ω τ t hist
    have sameR (j) (hj : j ≤ t) : R ω j = R τ j := by
      ext x
      simp only [R,Set.mem_ofPred_eq]
      exact exists_congr fun s => and_congr_right fun h => by rw [(hist s (h.trans_le hj)).1]
    have sameScale (j) (hj : j ≤ t) : scale ω j = scale τ j := by
      funext h
      have eq : k ω h j = k τ h j := by
        apply congrArg Finset.card
        apply image_congr
        intro s hs
        exact congrFun (hist s ((mem_range.mp hs).trans_le hj)).2.1 h
      unfold scale
      rw [eq]
    have sameRun (j) (hj : j ≤ t) : run ω j = run τ j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [next,next,ih (Nat.le_of_succ_le hj),sameScale j (Nat.le_of_succ_le hj),sameScale _ hj]
        unfold step
        rw [sameR j (Nat.le_of_succ_le hj),(hist j hj).2.1,(hist j hj).2.2]
    unfold plans n
    rw [sameRun t le_rfl,sameR t le_rfl]
    exact ⟨rfl,rfl⟩

end
end AdaptiveFTRL.Named
