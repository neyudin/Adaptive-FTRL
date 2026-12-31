import Mathlib

namespace AdaptiveFTRL.Foundations.BridgePlans
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
open Finset MeasureTheory
open Real (log sqrt)
open scoped Classical

/- A kernel-independent training policy obtained from the observed
   updates. For each chance kernel the sparse objective is used on its
   own supported histories. Agreement on shared prefixes is derived for
   each player. Both the plans and the recommendation are then fixed
   before choosing the chance kernel. -/
theorem result {C Z Names : Type} [Nonempty C] [Fintype Z] (leaf₀ : Z)
    (T : ℕ) (D X : Bool → Type) [∀ i, Fintype (D i)]
    (own : ∀ i, D i → X i) (par : ∀ i, X i → Option (D i)) (dep : ∀ i, X i → ℕ)
    (hpar : ∀ i x e, par i x = some e → dep i (own i e) < dep i x)
    (name : ∀ i, D i → Names)
    (select : Set (Option Names × Finset Names) → ((Names → ℝ) → ℝ) → (Names → ℝ))
    (K : Fin 2 → ℕ) (I m κ : ℝ)
    (menus : ∀ i, Z → Set (X i))
    (pick : ∀ i, Fin (K i) → Z → (∀ j, Option (D j)))
    (loss : ∀ i, Fin (K i) → Z → ℝ)
    (U : ∀ i, Set (D i → ℝ))
    (prob : C → (D false → ℝ) → (D true → ℝ) → Z → ℝ)
    (gap : C → (D false → ℝ) → (D true → ℝ) → ℝ)
    (ε δ : ℝ)
    (nn : ∀ c, ∀ x ∈ U false, ∀ y ∈ U true, ∀ z, 0 ≤ prob c x y z)
    (norm : ∀ c, ∀ x ∈ U false, ∀ y ∈ U true, ∑ z, prob c x y z = 1) :
    let Tape := Fin T → Z
    let Past := Fin T → Option Z
    let past := fun (t : ℕ) (x : Tape) (j : Fin T) => if j.val < t then some (x j) else none
    let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else leaf₀
    let E := ∀ j, Option (D j)
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let base := fun i (p : D i → ℝ) x => (par i x).elim (1:ℝ) p
    let form := fun i x => ((par i x).map (name i),(menu i x).image (name i))
    let wt := fun c (p : ∀ i, ℕ → Past → D i → ℝ) (x : Tape) => ∏ t : Fin T,
      prob c (p false t.val (past t.val x)) (p true t.val (past t.val x)) (x t)
    let avg := fun (p : ∀ i, ℕ → Past → D i → ℝ) i (x : Tape) =>
      ∑ t : Fin T, (T:ℝ)⁻¹ • p i t.val (past t.val x)
    let follows := fun (p : ∀ i, ℕ → Past → D i → ℝ) (x : Tape) (i : Fin 2) =>
      let side := i == (1:Fin 2)
      let plan := fun t => p side t (past t x)
      let a := fun t h => pick i h (draw t x)
      let z := fun t h => loss i h (draw t x)
      let recSet := fun t => {u | ∃ s < t, u ∈ menus side (draw s x)}
      let info := fun t => form side '' recSet t
      let q := fun t (e : Fin (K i) × E) => (e.2 side).elim (1:ℝ) (plan t)
      ∃ n : ℕ → Fin (K i) × E → ℝ,
      (∀ e, n 0 e = 0) ∧
      let shift : ℝ := m / (3*m+2*T)
      let k := fun h t => ((range t).image fun s => a s h).card
      let scale := fun h t => √((1+(k h t:ℝ))/T)
      let b := fun h t => 4*I + κ / scale h t
      let g := fun t (e : Fin (K i) × E) => b e.1 t / (m + n t e)
      let inc := fun t (e : Fin (K i) × E) =>
        if a t e.1 = e.2 then 1/(q t e + g t e) else 0
      let est := fun t (e : Fin (K i) × E) =>
        if e.2 = a t e.1 then z t e.1/(q t e + g t e) else 0
      let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
      let weight := fun t (e : Fin (K i) × E) =>
        scale e.1 t * ((if 0 < n t e then m else 0) + n t e)
      let sparse := fun t (v : Names → ℝ) => ∑ s ∈ range t, ∑ e : Fin (K i) × E
          with ∃ j < s+1, a j e.1 = e.2,
        let y := (e.2 side).elim (1:ℝ) (fun d => v (name side d))
        y * est s e + (weight (s+1) e-weight s e)*B y (q s e)
      (∀ t, t < T → ∀ e, n (t+1) e = n t e + inc t e) ∧
      (∀ t, t ≤ T →
        let v := select (info t) (sparse t)
        (∀ e, own side e ∈ recSet t → plan t e = v (name side e)) ∧
        (∀ e, own side e ∉ recSet t →
          plan t e = base side (plan t) (own side e) / (menu side (own side e)).card))
    (∀ c, ∃ p : ∀ i, ℕ → Past → D i → ℝ,
      (∀ i t, t < T → ∀ σ, p i t σ ∈ U i) ∧
      (∀ x, 0 < wt c p x → ∀ i, follows p x i) ∧
      (∀ i x, 0 < wt c p x → avg p i x ∈ U i) ∧
      (∑ ω : {x : Tape // 0 < wt c p x},
        if ε < gap c (avg p false ω.val) (avg p true ω.val) then wt c p ω.val else 0) ≤ δ) →
    ∃ (q₀ : ∀ i, ℕ → Past → D i → ℝ) (out : ∀ i, Tape → D i → ℝ),
      (∀ i t, t < T → ∀ σ, q₀ i t σ ∈ U i) ∧
      (∀ i x, out i x ∈ U i) ∧
      ∀ c, let wt₀ := fun x : Tape => ∏ t : Fin T,
        prob c (q₀ false t.val (past t.val x)) (q₀ true t.val (past t.val x)) (x t)
      (∑ x : Tape, if ε < gap c (out false x) (out true x) then wt₀ x else 0) ≤ δ := by
  have same {D X E Names : Type} [Fintype D] [Fintype E] [DecidableEq E]
      (T K : ℕ) (I m κ : ℝ)
      (own : D → X) (par : X → Option D) (dep : X → ℕ)
      (hpar : ∀ x e, par x = some e → dep (own e) < dep x)
      (name : D → Names) (key : E → Option D)
      (select : Set (Option Names × Finset Names) → ((Names → ℝ) → ℝ) → (Names → ℝ))
      (recSet : Bool → ℕ → Set X)
      (a : Bool → ℕ → Fin K → E) (z : Bool → ℕ → Fin K → ℝ)
      (plans : Bool → ℕ → D → ℝ) (n : Bool → ℕ → Fin K × E → ℝ) :
      let menu := fun x => univ.filter (fun e => own e = x)
      let base := fun (p : D → ℝ) x => (par x).elim (1:ℝ) p
      let form := fun x => ((par x).map name,(menu x).image name)
      let info := fun r t => form '' (recSet r t)
      let q := fun r t (e : Fin K × E) => (key e.2).elim (1:ℝ) (plans r t)
      let shift : ℝ := m / (3*m+2*T)
      let k := fun r h t => ((range t).image fun s => a r s h).card
      let scale := fun r h t => √((1+(k r h t:ℝ))/T)
      let b := fun r h t => 4*I + κ / scale r h t
      let g := fun r t (e : Fin K × E) => b r e.1 t / (m + n r t e)
      let inc := fun r t (e : Fin K × E) =>
        if a r t e.1 = e.2 then 1/(q r t e + g r t e) else 0
      let est := fun r t (e : Fin K × E) =>
        if e.2 = a r t e.1 then z r t e.1/(q r t e + g r t e) else 0
      let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
      let weight := fun r t (e : Fin K × E) =>
        scale r e.1 t * ((if 0 < n r t e then m else 0) + n r t e)
      let sparse := fun r t (x : Names → ℝ) => ∑ s ∈ range t, ∑ e : Fin K × E
          with ∃ j < s+1, a r j e.1 = e.2,
        let y := (key e.2).elim (1:ℝ) (fun d => x (name d))
        y * est r s e + (weight r (s+1) e-weight r s e)*B y (q r s e)
      (∀ r e, n r 0 e = 0) →
      (∀ r t, t < T → ∀ e, n r (t+1) e = n r t e + inc r t e) →
      (∀ r t, t ≤ T →
        let v := select (info r t) (sparse r t)
        (∀ e, own e ∈ recSet r t → plans r t e = v (name e)) ∧
        (∀ e, own e ∉ recSet r t →
          plans r t e = base (plans r t) (own e) / (menu (own e)).card)) →
      ∀ t ≤ T, (∀ s ≤ t, recSet false s = recSet true s) →
        (∀ s < t, ∀ h, a false s h = a true s h) →
        (∀ s < t, ∀ h, z false s h = z true s h) →
        (∀ s ≤ t, plans false s = plans true s ∧ n false s = n true s ∧ q false s = q true s) ∧
        (∑ j : Fin t, (t:ℝ)⁻¹ • plans false j.val) =
          ∑ j : Fin t, (t:ℝ)⁻¹ • plans true j.val := by
    intro menu base form info q shift k scale b g inc est B weight sparse
      start step update t ht sets actions losses
    have sk (s : ℕ) (hs : s ≤ t) (h) : scale false h s = scale true h s := by
      have e : (range s).image (fun j => a false j h) =
          (range s).image (fun j => a true j h) :=
        image_congr (fun j hj => actions j ((mem_range.mp hj).trans_le hs) h)
      unfold scale k
      rw [e]
    have unseen (j : ℕ) (hj : j ≤ t) (obj : sparse false j = sparse true j) :
        plans false j = plans true j := by
      have infoEq : info false j = info true j := by
        unfold info
        rw [sets j hj]
      obtain ⟨observed₀,other₀⟩ := update false j (hj.trans ht)
      obtain ⟨observed₁,other₁⟩ := update true j (hj.trans ht)
      have byDepth (d : ℕ) : ∀ e, dep (own e) < d → plans false j e = plans true j e := by
        induction d with
        | zero => intro e he; exact False.elim (Nat.not_lt_zero _ he)
        | succ d ih =>
          intro e he
          by_cases f : own e ∈ recSet false j
          · have g' : own e ∈ recSet true j := (sets j hj) ▸ f
            rw [observed₀ e f,observed₁ e g',infoEq,obj]
          · have g' : own e ∉ recSet true j := (sets j hj) ▸ f
            rw [other₀ e f,other₁ e g']
            unfold base
            cases h : par (own e) with
            | none => rfl
            | some p =>
              have prev := ih p ((hpar (own e) p h).trans_le (Nat.le_of_lt_succ he))
              simp only [Option.elim_some,prev]
      funext e
      exact byDepth _ e (Nat.lt_succ_self _)
    have both (s : ℕ) (hs : s ≤ t) :
        plans false s = plans true s ∧ n false s = n true s ∧ q false s = q true s := by
      induction s using Nat.strong_induction_on with
      | h s ih =>
        have prior (j : ℕ) (hj : j < s) := ih j hj (hj.le.trans hs)
        have geq (j : ℕ) (hj : j < s) (e) : g false j e = g true j e := by
          unfold g b
          rw [sk j (hj.le.trans hs), (prior j hj).2.1]
        have ne (j : ℕ) (hj : j ≤ s) : n false j = n true j := by
          cases j with
          | zero =>
            funext e
            rw [start,start]
          | succ j =>
            have jl : j < t := Nat.lt_of_succ_le (hj.trans hs)
            have je : j < T := jl.trans_le ht
            have js : j < s := hj
            funext e
            rw [step false j je,step true j je,(prior j js).2.1]
            unfold inc
            rw [actions j jl,geq j js,(prior j js).2.2]
        have weq (j : ℕ) (hj : j ≤ s) (e) : weight false j e = weight true j e := by
          unfold weight
          rw [sk j (hj.trans hs),ne j hj]
        have obj : sparse false s = sparse true s := by
          funext x
          unfold sparse
          apply sum_congr rfl
          intro j hj
          have jl := mem_range.mp hj
          have jt := jl.trans_le hs
          have setEq : (univ.filter fun e : Fin K × E => ∃ u < j+1, a false u e.1 = e.2) =
              (univ.filter fun e : Fin K × E => ∃ u < j+1, a true u e.1 = e.2) := by
            ext e
            simp only [mem_filter,mem_univ,true_and]
            constructor
            · rintro ⟨u,hu,eq⟩
              exact ⟨u,hu,(actions u ((Nat.le_of_lt_succ hu).trans_lt jt) e.1).symm.trans eq⟩
            · rintro ⟨u,hu,eq⟩
              exact ⟨u,hu,(actions u ((Nat.le_of_lt_succ hu).trans_lt jt) e.1).trans eq⟩
          apply sum_congr setEq
          intro e _
          have ee : est false j e = est true j e := by
            unfold est
            rw [actions j jt,losses j jt,geq j jl,(prior j jl).2.2]
          rw [ee,weq (j+1) jl,weq j jl.le,(prior j jl).2.2]
        have pv := unseen s hs obj
        refine ⟨pv,ne s le_rfl,?_⟩
        funext e
        unfold q
        rw [pv]
    refine ⟨both,?_⟩
    apply sum_congr rfl
    intro j _
    rw [(both j.val j.isLt.le).1]
  have stitch {C Z : Type} [Nonempty C] [Fintype Z] [Nonempty Z]
      (T : ℕ) (D : Bool → Type) (U : ∀ i, Set (D i → ℝ))
      (prob : C → (D false → ℝ) → (D true → ℝ) → Z → ℝ)
      (gap : C → (D false → ℝ) → (D true → ℝ) → ℝ)
      (ε δ : ℝ)
      (nn : ∀ c, ∀ x ∈ U false, ∀ y ∈ U true, ∀ z, 0 ≤ prob c x y z)
      (norm : ∀ c, ∀ x ∈ U false, ∀ y ∈ U true, ∑ z, prob c x y z = 1) :
      let Tape := Fin T → Z
      let Past := Fin T → Option Z
      let past := fun (t : ℕ) (x : Tape) (j : Fin T) => if j.val < t then some (x j) else none
      ∀ q : C → ∀ i, ℕ → Past → D i → ℝ,
      (∀ c i t, t < T → ∀ σ, q c i t σ ∈ U i) →
      let wt := fun c (x : Tape) => ∏ t : Fin T,
        prob c (q c false t.val (past t.val x)) (q c true t.val (past t.val x)) (x t)
      let avg := fun c i (x : Tape) => ∑ t : Fin T, (T:ℝ)⁻¹ • q c i t.val (past t.val x)
      (∀ c c' x x', 0 < wt c x → 0 < wt c' x' → ∀ t < T, past t x = past t x' →
        ∀ i, q c i t (past t x) = q c' i t (past t x')) →
      (∀ c i x, 0 < wt c x → avg c i x ∈ U i) →
      (∀ c, (∑ ω : {x : Tape // 0 < wt c x},
        if ε < gap c (avg c false ω.val) (avg c true ω.val) then wt c ω.val else 0) ≤ δ) →
      ∃ (q₀ : ∀ i, ℕ → Past → D i → ℝ) (out : ∀ i, Tape → D i → ℝ),
        (∀ i t, t < T → ∀ σ, q₀ i t σ ∈ U i) ∧
        (∀ i x, out i x ∈ U i) ∧
        ∀ c, let wt₀ := fun x : Tape => ∏ t : Fin T,
          prob c (q₀ false t.val (past t.val x)) (q₀ true t.val (past t.val x)) (x t)
        (∀ x, wt₀ x = wt c x) ∧
        (∀ x, 0 < wt c x → ∀ i, out i x = avg c i x) ∧
        (∑ x : Tape, if ε < gap c (out false x) (out true x) then wt₀ x else 0) ≤ δ := by
    intro Tape Past past q valid wt avg agree avgValid accurate
    have productMass (n : ℕ) (f : Fin n → (Fin n → Z) → Z → ℝ)
        (mass : ∀ j x, ∑ z, f j x z = 1)
        (causal : ∀ j x y, (∀ k < j, x k = y k) → f j x = f j y) :
        ∑ x : Fin n → Z, ∏ j, f j x (x j) = 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        let v : Z := Classical.choice inferInstance
        let x₀ : Fin (n+1) → Z := fun _ => v
        let add : Z → (Fin n → Z) → Fin (n+1) → Z := fun a x =>
          Fin.cons (α := fun _ => Z) a x
        have tail (a : Z) :
            (∑ x : Fin n → Z, ∏ j : Fin n, f j.succ (add a x) (x j)) = 1 := by
          apply ih (fun j x => f j.succ (add a x)) (fun j x => mass _ _)
          intro j x y h
          apply causal
          intro k
          cases k using Fin.cases with
          | zero => intro _; rfl
          | succ k =>
            intro hk
            simpa only [add,Fin.cons_succ] using h k (Fin.succ_lt_succ_iff.mp hk)
        let e : (Z × (Fin n → Z)) ≃ (Fin (n+1) → Z) :=
          Fin.consEquiv (fun _ => Z)
        rw [← e.sum_comp, Fintype.sum_prod_type, ← mass 0 x₀]
        apply sum_congr rfl
        intro a _
        calc
          _ = ∑ x : Fin n → Z, f 0 x₀ a *
              ∏ j : Fin n, f j.succ (add a x) (x j) := by
            apply sum_congr rfl
            intro x _
            change (∏ j, f j (add a x) (add a x j)) = _
            rw [Fin.prod_univ_succ,causal 0 (add a x) x₀
              (fun k hk => False.elim (not_lt_of_ge (Fin.zero_le k) hk))]
            simp only [add,Fin.cons_zero,Fin.cons_succ]
          _ = _ := by rw [← mul_sum,tail,mul_one]
    let run := fun (c : C) (p : ∀ i, ℕ → Past → D i → ℝ) (x : Tape) =>
      ∏ t : Fin T, prob c (p false t.val (past t.val x)) (p true t.val (past t.val x)) (x t)
    have law (c : C) (p : ∀ i, ℕ → Past → D i → ℝ)
        (good : ∀ i t, t < T → ∀ σ, p i t σ ∈ U i) :
        (∀ x, 0 ≤ run c p x) ∧ ∑ x, run c p x = 1 := by
      constructor
      · intro x
        exact prod_nonneg (fun t _ => nn c _ (good false _ t.isLt _) _ (good true _ t.isLt _) _)
      · refine productMass T (fun t x =>
          prob c (p false t.val (past t.val x)) (p true t.val (past t.val x))) ?_ ?_
        · intro t x
          exact norm c _ (good false _ t.isLt _) _ (good true _ t.isLt _)
        · intro t x y h
          have eq : past t.val x = past t.val y := by
            funext j
            by_cases hj : j.val < t.val
            · simp only [past,hj,if_true,h j hj]
            · simp [past,hj]
          rw [eq]
    have baseLaw (c) : (∀ x, 0 ≤ wt c x) ∧ ∑ x, wt c x = 1 := law c (q c) (valid c)
    let c₀ : C := Classical.choice inferInstance
    have pos : ∃ x, 0 < wt c₀ x := by
      by_contra! h
      have le : ∑ x, wt c₀ x ≤ 0 := sum_nonpos (fun x _ => h x)
      exact not_le.mpr zero_lt_one ((baseLaw c₀).2 ▸ le)
    obtain ⟨x₀,h₀⟩ := pos
    let fallback := fun i => avg c₀ i x₀
    have choices (t : ℕ) (σ : Past) : ∃ p : ∀ i, D i → ℝ,
        (∀ i, p i ∈ U i) ∧
        ∀ c x, 0 < wt c x → t < T → past t x = σ → ∀ i, p i = q c i t σ := by
      by_cases h : ∃ c x, 0 < wt c x ∧ t < T ∧ past t x = σ
      · obtain ⟨c,x,hx,ht,rfl⟩ := h
        refine ⟨fun i => q c i t (past t x), fun i => valid c i t ht _,?_⟩
        intro d y hy _ hist i
        exact (agree c d x y hx hy t ht hist.symm i).trans (congrArg (q d i t) hist)
      · refine ⟨fallback, fun i => avgValid c₀ i x₀ h₀,?_⟩
        intro d y hy ht hist
        exact False.elim (h ⟨d,y,hy,ht,hist⟩)
    choose p hp matchp using choices
    let q₀ := fun i t σ => p t σ i
    have feasible : ∀ i t, t < T → ∀ σ, q₀ i t σ ∈ U i := fun i t _ σ => hp t σ i
    let out := fun i (x : Tape) => if ∃ c, 0 < wt c x
      then ∑ t : Fin T, (T:ℝ)⁻¹ • q₀ i t.val (past t.val x) else fallback i
    have avgEq (c x) (hx : 0 < wt c x) (i) : out i x = avg c i x := by
      unfold out avg
      rw [if_pos (show ∃ d, 0 < wt d x from ⟨c,hx⟩)]
      apply sum_congr rfl
      intro t _
      exact congrArg ((T:ℝ)⁻¹ • ·) (matchp _ _ c x hx t.isLt rfl i)
    refine ⟨q₀,out,feasible,?_,?_⟩
    · intro i x
      by_cases h : ∃ c, 0 < wt c x
      · obtain ⟨c,hx⟩ := h
        rw [avgEq c x hx]
        exact avgValid c i x hx
      · unfold out
        rw [if_neg h]
        exact avgValid c₀ i x₀ h₀
    · intro c wt₀
      have wtLaw : (∀ x, 0 ≤ wt₀ x) ∧ ∑ x, wt₀ x = 1 := law c q₀ feasible
      have dominates (x : Tape) (_ : x ∈ univ) : wt c x ≤ wt₀ x := by
        by_cases hx : 0 < wt c x
        · apply le_of_eq
          apply prod_congr rfl
          intro t _
          unfold q₀
          rw [matchp _ _ c x hx t.isLt rfl false, matchp _ _ c x hx t.isLt rfl true]
        · exact le_trans (le_of_not_gt hx) (wtLaw.1 x)
      have weights (x : Tape) : wt₀ x = wt c x :=
        ((sum_eq_sum_iff_of_le dominates).mp ((baseLaw c).2.trans wtLaw.2.symm) x (mem_univ _)).symm
      refine ⟨weights,avgEq c,?_⟩
      rw [← Fintype.sum_subtype_add_sum_subtype (fun x => 0 < wt c x)]
      have zero : (∑ x : {x : Tape // ¬0 < wt c x},
          if ε < gap c (out false x.val) (out true x.val) then wt₀ x.val else 0) = 0 := by
        apply sum_eq_zero
        intro x _
        rw [weights, le_antisymm (le_of_not_gt x.property) ((baseLaw c).1 x.val)]
        simp
      rw [zero,add_zero]
      apply le_trans (le_of_eq ?_) (accurate c)
      apply sum_congr rfl
      intro x _
      rw [weights,avgEq c _ x.property,avgEq c _ x.property]
  intro Tape Past past draw E menu base form wt avg follows models
  choose p feas rules avgValid accurate using models
  have pair (c c' : C) (x y : Tape) (hx : 0 < wt c (p c) x) (hy : 0 < wt c' (p c') y)
      (t : ℕ) (ht : t < T) (hist : past t x = past t y) (i : Fin 2) :
      p c (i==1) t (past t x) = p c' (i==1) t (past t y) := by
    let j := i == (1:Fin 2)
    let game := fun r : Bool => if r then c' else c
    let path := fun r : Bool => if r then y else x
    let plans := fun r s => p (game r) j s (past s (path r))
    let obs := fun r s => {u | ∃ l < s, u ∈ menus j (draw l (path r))}
    let a := fun r s h => pick i h (draw s (path r))
    let z := fun r s h => loss i h (draw s (path r))
    have valid (r) : follows (p (game r)) (path r) i := by
      cases r
      · exact rules c x hx i
      · exact rules c' y hy i
    unfold follows at valid
    choose counts start step update using valid
    have readEq (l) (hl : l < t) : draw l (path false) = draw l (path true) := by
      have u := hl.trans ht
      have eq := congrFun hist (⟨l,u⟩ : Fin T)
      simpa only [draw,path,if_true,if_false,Bool.false_eq_true,dif_pos u,past,hl,
        Option.some.injEq] using eq
    have recEq (s) (hs : s ≤ t) : obs false s = obs true s := by
      ext u
      constructor
      · rintro ⟨l,hl,e⟩
        exact ⟨l,hl,(readEq l (hl.trans_le hs)) ▸ e⟩
      · rintro ⟨l,hl,e⟩
        exact ⟨l,hl,(readEq l (hl.trans_le hs)).symm ▸ e⟩
    have actions (s) (hs : s < t) (h) : a false s h = a true s h :=
      congrArg (pick i h) (readEq s hs)
    have losses (s) (hs : s < t) (h) : z false s h = z true s h :=
      congrArg (loss i h) (readEq s hs)
    have go := same (E:=E) T (K i) I m κ (own j) (par j) (dep j) (hpar j)
      (name j) (fun e => e j) select obs a z plans counts start
    dsimp only [plans,obs,j,a,z] at go
    dsimp only at step update
    have result := go step update t ht.le recEq actions losses
    exact (result.1 t le_rfl).1
  have cross (c c' : C) (x y : Tape) (hx : 0 < wt c (p c) x) (hy : 0 < wt c' (p c') y)
      (t : ℕ) (ht : t < T) (hist : past t x = past t y) (i : Bool) :
      p c i t (past t x) = p c' i t (past t y) := by
    cases i
    · exact pair c c' x y hx hy t ht hist 0
    · exact pair c c' x y hx hy t ht hist 1
  let _ : Nonempty Z := ⟨leaf₀⟩
  obtain ⟨q₀,out,ok,fits,result⟩ := stitch T D U prob gap ε δ nn norm p feas cross avgValid accurate
  exact ⟨q₀,out,ok,fits,fun c => (result c).2.2⟩

end AdaptiveFTRL.Foundations.BridgePlans
