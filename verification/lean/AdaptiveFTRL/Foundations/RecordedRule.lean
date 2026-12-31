import Mathlib

namespace AdaptiveFTRL.Foundations.RecordedRule
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
open Finset Real
open scoped Classical

/- One rule for a family of unknown feasible sets on a common alphabet.
   A scenario can index both the game and a private observation history.
   R records the visible coordinates before the decision. V is the set
   of feasible recorded masses, padded by zeros. Only the recorded
   polytope and objective enter the selector. The extension to the other
   coordinates is arbitrary. It can in particular use uniform play at
   previously unrecorded menus.

   For identical histories of recorded polytopes, sampled labels, losses
   and own masses on the sampled labels, the selected visible plans agree
   at every time. The premise involves no masses on unsampled actions.
   This also holds if the two games have different full feasible sets.
   Time zero corresponds to the first decision. -/
theorem result {E : Type} [Fintype E] [DecidableEq E] (K T : ℕ) (I m κ : ℝ)
    (hT : 0 < T) (_hI : 0 < I) (hm : 0 < m) (_hκ : 0 ≤ κ) :
    let P := Fin K × E → ℝ
    ∃ pick : Set P → (P → ℝ) → P, ∀ {Ω : Type}
      (Q : Ω → Set P) (_compact : ∀ ω, IsCompact (Q ω))
      (_nonempty : ∀ ω, (Q ω).Nonempty)
      (_box : ∀ ω u, u ∈ Q ω → ∀ e, u e ∈ Set.Icc (0:ℝ) 1)
      (a : Ω → ℕ → Fin K → E) (z : Ω → ℕ → Fin K → ℝ)
      (R : Ω → ℕ → Set (Fin K × E))
      (_record : ∀ ω t, t ≤ T → ∀ s < t, ∀ h, (h,a ω s h) ∈ R ω t),
    let mask := fun ω t (x : P) e => if e ∈ R ω t then x e else 0
    let V := fun ω t => mask ω t '' Q ω
    ∀ ext : Ω → ℕ → P → P,
    (∀ ω t v, v ∈ V ω t → ext ω t v ∈ Q ω ∧ mask ω t (ext ω t v) = v) →
    let k := fun ω h t => ((range t).image fun s => a ω s h).card
    let scale := fun ω t h => √((1+(k ω h t:ℝ))/T)
    let shift : ℝ := m / (3*m+2*T)
    let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
    ∃ q n : Ω → ℕ → P,
      let g := fun ω t (e : Fin K × E) =>
        (4*I + κ / scale ω t e.1) / (m + n ω t e)
      let inc := fun ω t (e : Fin K × E) =>
        if a ω t e.1 = e.2 then 1/(q ω t e + g ω t e) else 0
      let est := fun ω t (e : Fin K × E) =>
        if e.2 = a ω t e.1 then z ω t e.1/(q ω t e + g ω t e) else 0
      let weight := fun ω t (e : Fin K × E) =>
        scale ω t e.1 * ((if 0 < n ω t e then m else 0) + n ω t e)
      let F := fun ω t (x : P) => ∑ s ∈ range t, ∑ e,
        (x e * est ω s e + (weight ω (s+1) e-weight ω s e)*B (x e) (q ω s e))
      (∀ ω e, n ω 0 e = 0) ∧
      (∀ ω t e, n ω (t+1) e = n ω t e + inc ω t e) ∧
      (∀ ω t, t ≤ T →
        q ω t ∈ Q ω ∧ IsMinOn (F ω t) (Q ω) (q ω t) ∧
        mask ω t (q ω t) = pick (V ω t) (F ω t) ∧
        q ω t = ext ω t (pick (V ω t) (F ω t))) ∧
      ∀ ω τ t, t ≤ T →
        (∀ s ≤ t, V ω s = V τ s) →
        (∀ s < t, a ω s = a τ s ∧ z ω s = z τ s ∧
           ∀ h, q ω s (h,a ω s h) = q τ s (h,a ω s h)) →
        ∀ j ≤ t, n ω j = n τ j ∧ F ω j = F τ j ∧
          mask ω j (q ω j) = mask τ j (q τ j) := by
  have support {E Ω : Type} [Fintype E] [DecidableEq E] (K T : ℕ) (I m κ : ℝ)
      (Q : Set (Fin K × E → ℝ)) (a : Ω → ℕ → Fin K → E) (z : Ω → ℕ → Fin K → ℝ)
      (q n : Ω → ℕ → Fin K × E → ℝ) (init : ∀ ω e, n ω 0 e = 0) :
      let P := Fin K × E → ℝ
      let k := fun ω h t => ((range t).image fun s => a ω s h).card
      let scale := fun ω t h => √((1+(k ω h t:ℝ))/T)
      let shift : ℝ := m / (3*m+2*T)
      let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
      let g := fun ω t (e : Fin K × E) =>
        (4*I + κ / scale ω t e.1) / (m + n ω t e)
      let inc := fun ω t (e : Fin K × E) =>
        if a ω t e.1 = e.2 then 1/(q ω t e + g ω t e) else 0
      let est := fun ω t (e : Fin K × E) =>
        if e.2 = a ω t e.1 then z ω t e.1/(q ω t e + g ω t e) else 0
      let weight := fun ω t (e : Fin K × E) =>
        scale ω t e.1 * ((if 0 < n ω t e then m else 0) + n ω t e)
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
        weight ω j e = 0 := by simp [weight,zero ω j hj e off]
    have noTerm (ω : Ω) (s : ℕ) (hs : s < T) (e) (off : ¬seen ω (s+1) e) (x : P) :
        term ω s x e = 0 := by
      have miss : e.2 ≠ a ω s e.1 := fun h => off ⟨s,lt_add_one s,h.symm⟩
      have prior : ¬ seen ω s e := by
        rintro ⟨j,hj,eq⟩
        exact off ⟨j,Nat.lt_succ_of_lt hj,eq⟩
      simp [term,est,miss,noWeight ω (s+1) hs e off,noWeight ω s hs.le e prior]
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
      · unfold term est weight g
        rw [ha s st,(obs s st).2,agree s st e h,cn s st.le,cn (s+1) st,
          scales ω τ ha s st.le,scales ω τ ha (s+1) st]
      · have off : ¬seen τ (s+1) e := by
          rintro ⟨l,hl,eql⟩
          exact h ⟨l,hl,by rw [ha l (hl.trans_le st)]; exact eql⟩
        rw [noTerm ω s (st.trans_le ht) e h,noTerm τ s (st.trans_le ht) e off]

  intro P
  have choice (S : Set P) (f : P → ℝ) :
      ∃ x : P, (∃ u ∈ S, IsMinOn f S u) → x ∈ S ∧ IsMinOn f S x := by
    by_cases h : ∃ u ∈ S, IsMinOn f S u
    · obtain ⟨u,hu,ho⟩ := h
      exact ⟨u,fun _ => ⟨hu,ho⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose pick works using choice
  refine ⟨pick,?_⟩
  intro Ω Q compact nonempty box a z R record mask V ext lift k scale shift B
  have shiftpos : 0 < shift := by unfold shift; positivity
  let select := fun ω t f => ext ω t (pick (V ω t) f)
  let G := fun (d : Fin K → ℝ) (v : P) (e : Fin K × E) =>
    (4*I + κ / d e.1) / (m + v e)
  let W := fun (d : Fin K → ℝ) (v : P) (e : Fin K × E) =>
    d e.1 * ((if 0 < v e then m else 0) + v e)
  let State := P × (P → ℝ)
  let step := fun (ω : Ω) (t : ℕ) (d d' : Fin K → ℝ) (s : State) =>
    let u := select ω t s.2
    let v : P := fun e => s.1 e +
      if a ω t e.1 = e.2 then 1/(u e + G d s.1 e) else 0
    let r : P := fun e =>
      if e.2 = a ω t e.1 then z ω t e.1/(u e + G d s.1 e) else 0
    (v, fun x : P => s.2 x + ∑ e, (x e * r e + (W d' v e - W d s.1 e)*B (x e) (u e)))
  let run := fun (ω : Ω) => Nat.rec (motive := fun _ => State)
    (0,0) (fun t => step ω t (scale ω t) (scale ω (t+1)))
  let q := fun ω t => select ω t (run ω t).2
  let n := fun ω t => (run ω t).1
  refine ⟨q,n,?_⟩
  intro g inc est weight F
  have next (ω : Ω) (t : ℕ) :
      run ω (t+1) = step ω t (scale ω t) (scale ω (t+1)) (run ω t) := rfl
  have update (ω : Ω) (t : ℕ) (e) : n ω (t+1) e = n ω t e + inc ω t e := rfl
  have obj (ω : Ω) (t : ℕ) (x : P) : (run ω t).2 x = F ω t x := by
    induction t with
    | zero => simp [F,run]
    | succ t ih =>
      unfold F at ih ⊢
      rw [sum_range_succ,← ih]
  have continuousF (ω : Ω) (t : ℕ) : ContinuousOn (F ω t) (Q ω) := by
    unfold F
    apply continuousOn_finsetSum
    intro s _
    apply continuousOn_finsetSum
    intro e _
    have c : ContinuousOn (fun x : P => x e) (Q ω) := (continuous_apply e).continuousOn
    have l := (c.add (continuousOn_const (c := shift))).log
      (fun x hx => (add_pos_of_nonneg_of_pos (box ω x hx e).1 shiftpos).ne')
    unfold B
    exact (c.mul continuousOn_const).add
      (continuousOn_const.mul ((((c.add continuousOn_const).mul
        (l.sub continuousOn_const)).sub c).add continuousOn_const))
  have init : ∀ ω e, n ω 0 e = 0 := fun _ _ => rfl
  have aux (t : ℕ) (ht : t ≤ T) :=
    support K T I m κ Set.univ a z q n init (fun ω s _ => update ω s) t ht
  have invisible (ω t) (ht : t ≤ T) (x : P) : F ω t (mask ω t x) = F ω t x := by
    apply (aux t ht).2.2.1
    intro e he
    obtain ⟨s,hs,eq⟩ := he
    have r := record ω t ht s hs e.1
    rw [eq,Prod.mk.eta] at r
    exact if_pos r
  have result (ω t) (ht : t ≤ T) :
      q ω t ∈ Q ω ∧ IsMinOn (F ω t) (Q ω) (q ω t) ∧
      mask ω t (q ω t) = pick (V ω t) (F ω t) ∧ q ω t = ext ω t (pick (V ω t) (F ω t)) := by
    have eq : q ω t = ext ω t (pick (V ω t) (F ω t)) := by
      unfold q select
      rw [show (run ω t).2 = F ω t from funext (obj ω t)]
    obtain ⟨u,hu,ho⟩ := (compact ω).exists_isMinOn (nonempty ω) (continuousF ω t)
    have opt : IsMinOn (F ω t) (V ω t) (mask ω t u) := by
      rintro _ ⟨v,hv,rfl⟩
      change F ω t (mask ω t u) ≤ F ω t (mask ω t v)
      rw [invisible ω t ht,invisible ω t ht]
      exact ho hv
    obtain ⟨hv,hmn⟩ := works (V ω t) (F ω t) ⟨_,Set.mem_image_of_mem _ hu,opt⟩
    obtain ⟨hq,hmask⟩ := lift ω t _ hv
    rw [← eq] at hq hmask
    refine ⟨hq,?_,hmask,eq⟩
    intro x hx
    change F ω t (q ω t) ≤ F ω t x
    rw [← invisible ω t ht (q ω t),← invisible ω t ht x,hmask]
    exact hmn (Set.mem_image_of_mem _ hx)
  refine ⟨init,update,result,?_⟩
  intro ω τ t ht same obs j hj
  have agree (s) (hs : s ≤ t) :
      n ω s = n τ s ∧ F ω s = F τ s ∧ mask ω s (q ω s) = mask τ s (q τ s) := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      have le := hs.trans ht
      have prev : ∀ l < s, ∀ e, (∃ r < l+1, a ω r e.1 = e.2) → q ω l e = q τ l e := by
        intro l hl e he
        obtain ⟨r,hr,hit⟩ := he
        rcases (Nat.le_of_lt_succ hr).eq_or_lt with rfl | lt
        · have now := (obs r (hl.trans_le hs)).2.2 e.1
          rw [hit,Prod.mk.eta] at now
          exact now
        · have aeq := (obs r (lt.trans (hl.trans_le hs))).1
          have r1 := record ω l (hl.le.trans le) r lt e.1
          have r2 := record τ l (hl.le.trans le) r lt e.1
          rw [hit,Prod.mk.eta] at r1
          rw [← aeq,hit,Prod.mk.eta] at r2
          have h := congrFun (ih l hl (hl.le.trans hs)).2.2 e
          simpa only [mask,if_pos r1,if_pos r2] using h
      obtain ⟨nEq,fEq⟩ := (aux s le).2.2.2.2.2 ω τ
        (fun l hl => ⟨(obs l (hl.trans_le hs)).1,(obs l (hl.trans_le hs)).2.1⟩) prev s le_rfl
      change F ω s = F τ s at fEq
      refine ⟨nEq,fEq,?_⟩
      rw [(result ω s le).2.2.1,(result τ s le).2.2.1,same s hs,fEq]
  exact agree j hj

end AdaptiveFTRL.Foundations.RecordedRule
