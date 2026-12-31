import Mathlib

namespace AdaptiveFTRL.Foundations.TerminalCandidate
set_option autoImplicit false
set_option maxHeartbeats 56000000
set_option maxRecDepth 34000
open Finset MeasureTheory
open Real (log sqrt)
open scoped Classical

/- Terminal rewards. The depth schedule, exploration constants and choice
   of minimizer are fixed before the tree is specified. The terminal
   projection preserves the best-response gap of the full averaged plans.
   For every supported history we retain the actual count updates and
   the plan selected at each recorded or previously unseen menu. -/
theorem result (terminalRun : ∀ {Names : Type}, let Xplan := Names → ℝ
    let visible := fun (B : Set (Option Names × Finset Names)) =>
      {x : Xplan | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2,x e) = b.1.elim (1:ℝ) x}
    ∃ select : Set (Option Names × Finset Names) → (Xplan → ℝ) → Xplan,
    ∀ {N : Type} (T H : ℕ) (hH : 0 < H) (hT : 0 < T) (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (nodes : ℕ → Finset N) (up : N → N)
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
    (c : N → ℝ) (hc : ∀ z, 0 ≤ c z) (init : ∑ z ∈ nodes 0, c z = 1)
    (kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
    (cost : Bool → N → ℝ) (hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
    (complement : ∀ x, cost false x = 1 - cost true x)
    (fixed : ∀ i (j : Fin H), j.val + 1 < H →
      ∃ cst, ∀ x ∈ nodes (j.val+1), cost i x = cst)
    (cap : Bool → ℕ) (hcap : ∀ i, ((nodes H).image (act i)).card ≤ cap i)
    (name : ∀ i, D i → Names) (hn : ∀ i, Function.Injective (name i))
    (leaf₀ : ↥(nodes H)),
    let m : ℝ := 1
    let κ : ℝ := 1
    let K := fun _ : Fin 2 => (1:ℕ)
    let active : (i : Fin 2) → Fin (K i) → Fin H :=
      fun _ _ => ⟨H-1,Nat.sub_lt hH Nat.one_pos⟩
    let Kterm := max (cap false - 1) (cap true - 1)
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
    let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
    let A := fun i h => (nodes (h+1)).image (act i)
    let E := ∀ i, Option (D i)
    let tag := fun i (e : Option (D i)) => Function.update (fun j => (none : Option (D j))) i e
    let key := fun i (e : D i) => some e
    let code := fun i e => tag i (key i e)
      let project := fun (i : Fin 2) (u : D (i==1) → ℝ) (e : Fin (K i) × E) =>
        (e.2 (i==1)).elim (1:ℝ) u
      ∃ (ix : (i : Fin 2) → ↥(nodes H) → Option (Fin (K i) × E)),
      (∀ i u, u ∈ U (i == 1) → ∀ y : ↥(nodes H),
         (ix i y).elim (1:ℝ) (project i u) = u (act (i == 1) y.val)) ∧
      let label := fun (i : Fin 2) (_ : Fin (K i)) x => code (i==1) (act (i==1) x)
    let χ : ℕ → N → ℝ := Nat.rec (motive := fun _ => N → ℝ) c
      (fun _ prev z => prev (up z) * c z)
    let Z := ↥(nodes H)
    let S := Fin T → Option Z
    let Q := fun i => project i '' U (i == 1)
    let chance := fun y : Z => χ H y.val
    let d := fun i h => (active i h).val + 1
    let path := fun i h (y : Z) => (up^[H-d i h]) y.val
    let pick := fun i h y => label i h (path i h y)
    let loss := fun i h y => cost (i == 1) (path i h y)
    let menus := fun i (y : Z) => {x | ∃ j : Fin H,
      x = own i (act i ((up^[H-(j.val+1)]) y.val))}
    let readLeaf := fun (σ : S) (s : ℕ) => if h : s < T then (σ ⟨s,h⟩).getD leaf₀ else leaf₀
    let M := fun i σ s => menus i (readLeaf σ s)
    let form := fun i x => ((par i x).map (name i),(menu i x).image (name i))
    let I := log (16 * ((1:ℕ):ℝ) * ((T:ℝ)+1)^4 / δ)
    let L := log (4+2*(T:ℝ)/m)
    I = log (16 * ((T:ℝ)+1)^4 / δ) ∧
    ∃ plans : (i : Bool) → ℕ → S → D i → ℝ,
      (∀ i t, t ≤ T → ∀ σ, plans i t σ ∈ U i) ∧
      (∀ (i : Fin 2) t (σ τ : S), t ≤ T →
        (∀ s < t, M (i==1) σ s = M (i==1) τ s ∧
         (∀ h, pick i h (readLeaf σ s) = pick i h (readLeaf τ s)) ∧
         (∀ h, loss i h (readLeaf σ s) = loss i h (readLeaf τ s))) →
        plans (i==1) t σ = plans (i==1) t τ) ∧
    let q₀ := fun i t σ => project i (plans (i == 1) t σ)
    let r := fun i h t σ x => χ (d i h) x *
      plans (!(i == 1)) t σ (act (!(i == 1)) x)
    let v₀ := fun (k : Bool) (i : Fin 2) t σ (e : Fin (K i) × E) =>
      ∑ x ∈ nodes (d i e.1) with label i e.1 x = e.2,
        r i e.1 t σ x * (if k then (1:ℝ) else cost (i == 1) x)
    let P := fun t (σ : S) y =>
      chance y * (ix 0 y).elim (1:ℝ) (q₀ 0 t σ) * (ix 1 y).elim (1:ℝ) (q₀ 1 t σ)
    let Tape := Fin T → Z
    let past := fun t (x : Tape) j => if j.val < t then some (x j) else none
    let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else leaf₀
    let wt := fun n (x : Tape) => ∏ t ∈ range n, P t (past t x) (draw t x)
    let Ω := {x : Tape // 0 < wt T x}
    let w := fun ω : Ω => wt T ω.val
    let hist := fun t (ω : Ω) => past t ω.val
    let a := fun i (ω : Ω) t h => pick i h (draw t ω.val)
    let z := fun i (ω : Ω) t h => loss i h (draw t ω.val)
    let q := fun i (ω : Ω) t => q₀ i t (hist t ω)
    let v := fun k i (ω : Ω) t => v₀ k i t (hist t ω)
    let reward := fun y : Z => ∑ j : Fin H, cost true ((up^[H-(j.val+1)]) y.val)
    let J := fun (u : Fin (K 0) × E → ℝ) (b : Fin (K 1) × E → ℝ) =>
      ∑ y, chance y * (ix 0 y).elim (1:ℝ) u * (ix 1 y).elim (1:ℝ) b * reward y
    let _lossTot := fun i ω t (u : Fin (K i) × E → ℝ) => ∑ h, ∑ e, u (h,e) * v false i ω t (h,e)
    ∃ n : (i : Fin 2) → Ω → ℕ → Fin (K i) × E → ℝ,
    (∀ i ω e, n i ω 0 e = 0) ∧
    let shift : ℝ := m / (3*m+2*T)
    let k := fun i ω h t => ((range t).image fun s => a i ω s h).card
    let V := fun i ω h => k i ω h T
    let scale := fun i ω h t => √((1+(k i ω h t:ℝ))/T)
    let b := fun i ω h t => 4*I + κ / scale i ω h t
    let g := fun i ω t (e : Fin (K i) × E) => b i ω e.1 t / (m + n i ω t e)
    let inc := fun i ω t (e : Fin (K i) × E) =>
      if a i ω t e.1 = e.2 then 1/(q i ω t e + g i ω t e) else 0
    let est := fun i ω t (e : Fin (K i) × E) =>
      if e.2 = a i ω t e.1 then z i ω t e.1/(q i ω t e + g i ω t e) else 0
    let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
    let weight := fun i ω t (e : Fin (K i) × E) =>
      scale i ω e.1 t * ((if 0 < n i ω t e then m else 0) + n i ω t e)
    let F := fun i ω t (x : Fin (K i) × E → ℝ) =>
      ∑ s ∈ range t, ∑ e, (x e * est i ω s e + (weight i ω (s+1) e-weight i ω s e)*B (x e) (q i ω s e))
    let recSet := fun i (ω : Ω) t => {x | ∃ s < t, x ∈ menus i (draw s ω.val)}
    let info := fun i ω t => form i '' (recSet i ω t)
    let sparse := fun i ω t (x : Xplan) => ∑ s ∈ range t, ∑ e : Fin (K i) × E
        with ∃ j < s+1, a i ω j e.1 = e.2,
      let r := (e.2 (i==1)).elim (1:ℝ) (fun d => x (name (i==1) d))
      r * est i ω s e + (weight i ω (s+1) e-weight i ω s e)*B r (q i ω s e)
    (∀ i ω t, t ≤ T →
      let b := i == (1 : Fin 2)
      let v := select (info b ω t) (sparse i ω t)
      (∀ e, own b e ∈ recSet b ω t → plans b t (hist t ω) e = v (name b e)) ∧
      (∀ e, own b e ∉ recSet b ω t →
        plans b t (hist t ω) e = base b (plans b t (hist t ω)) (own b e) / (menu b (own b e)).card) ∧
      (∀ x : Xplan, sparse i ω t x = F i ω t (project i (fun d => x (name b d)))) ∧
      IsMinOn (sparse i ω t) (visible (info b ω t)) v) ∧
    let avg := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • q i ω t.val
    let gap := fun ω => sSup ((fun u => J u (avg 1 ω)) '' Q 0) - sInf (J (avg 0 ω) '' Q 1)
    let R := fun i ω (u : Fin (K i) × E → ℝ) =>
      ∑ t ∈ range T, ∑ h, ∑ e, (q i ω t (h,e) - u (h,e))*v false i ω t (h,e)
    let Reg := fun i ω => sSup ((R i ω) '' Q i)
    ((∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + inc i ω t e) ∧
    (∀ i ω t, t ≤ T → ∀ x ∈ Q i, F i ω t (q i ω t) ≤ F i ω t x)) ∧
    (∀ i ω, V i ω (0 : Fin 1) ≤ Kterm + 1) ∧
    (∑ ω, w ω = 1) ∧
    (∀ i ω, avg i ω ∈ Q i) ∧
    (∀ ω, (T:ℝ) * gap ω = ∑ i, Reg i ω) ∧
    (Kterm = 0 → ∀ u ∈ Q 0, ∀ v ∈ Q 1,
      sSup ((fun x => J x v) '' Q 0) - sInf (J u '' Q 1) = 0) ∧
    ∃ bad : Fin 2 → Ω → Bool,
      (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ ∧
      (∀ i ω, bad i ω = false →
        Reg i ω ≤ 48 * I * √((T:ℝ)*V i ω (0 : Fin 1))) ∧
      ∀ ε : ℝ, 0 < ε → 0 < Kterm → 8 * (48*I)^2 * Kterm / ε^2 ≤ T →
        (∑ ω, if ε < gap ω then w ω else 0) ≤ δ)
    (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ < 1) (hH : 0 < H) :
    let candidate := fun T : ℕ =>
      0 < T ∧
      ∃ (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H) (I m κ : ℝ)
        (select : Set (Option (ℕ × ℕ) × Finset (ℕ × ℕ)) → (((ℕ × ℕ) → ℝ) → ℝ) → ((ℕ × ℕ) → ℝ)),
      ∀ {N : Type} (nodes : ℕ → Finset N) (up : N → N)
      (X D : Bool → Type) [∀ i, Fintype (D i)]
      (own : ∀ i, D i → X i) (obs : ∀ i, N → X i) (act : ∀ i, N → D i)
      (par : ∀ i, X i → Option (D i)) (dep : ∀ i, X i → ℕ)
      (_hmenu : ∀ i x, ∃ e, own i e = x)
      (_hdep : ∀ i x, dep i x < H)
      (_hpar : ∀ i x e, par i x = some e → dep i (own i e) < dep i x)
      (_hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
      (_hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z))
      (_hrec : ∀ t < H, ∀ z ∈ nodes t, ∀ i,
          par i (obs i z) = if t=0 then none else some (act i z))
      (cost : Bool → N → ℝ) (_hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
      (_complement : ∀ x, cost false x = 1 - cost true x)
      (name : ∀ i, D i → ℕ × ℕ) (_hinj : ∀ i, Function.Injective (name i))
      (leaf₀ : ↥(nodes H)),
      (terminal = true → ∀ t < H, t+1 < H → ∀ x ∈ nodes (t+1), ∀ y ∈ nodes (t+1),
        cost true x = cost true y) →
      let menu := fun i x => univ.filter (fun e => own i e = x)
      let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
      let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
      let A := fun i t => (nodes (t+1)).image (act i)
      let mark := fun i (e : Option (D i)) =>
        Function.update (fun j => (none : Option (D j))) i e
      (∀ L : ∀ i, D i → Option (D i),
        (∀ i e, L i e = if 2 ≤ (menu i (own i e)).card then some e
                       else (par i (own i e)).bind (L i)) →
        (∀ i u, u ∈ U i → ∀ e, (L i e).elim (1:ℝ) u = u e) →
        allowed (fun i (t : Fin H) =>
          ((A i t.val).image (fun e => mark i (if pool then L i e else some e))).card)) →
      let valid := fun c : N → ℝ =>
        (∀ z, 0 ≤ c z) ∧ (∑ z ∈ nodes 0, c z = 1) ∧
        ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
          own false a = obs false y → own true b = obs true y →
          (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1
      (∃ c, valid c) →
      let Z := ↥(nodes H)
      let Tape := Fin T → Z
      let Past := Fin T → Option Z
      let past := fun (t : ℕ) (x : Tape) (j : Fin T) => if j.val < t then some (x j) else none
      let χ := fun c : N → ℝ => Nat.rec (motive := fun _ => N → ℝ) c
        (fun _ prev z => prev (up z) * c z)
      let prob := fun c (x : D false → ℝ) (y : D true → ℝ) (z : Z) =>
        χ c H z.val * x (act false z.val) * y (act true z.val)
      let reward := fun y : Z => ∑ j : Fin H, cost true ((up^[H-(j.val+1)]) y.val)
      let pay := fun c x y => ∑ z : Z, prob c x y z * reward z
      let gap := fun c x y =>
        sSup ((fun v => pay c v y) '' U false) - sInf (pay c x '' U true)
      ∃ L : ∀ i, D i → Option (D i),
      (∀ i e, L i e = if 2 ≤ (menu i (own i e)).card then some e
                       else (par i (own i e)).bind (L i)) ∧
      let code := fun i e => mark i (if pool then L i e else some e)
      let path := fun i h (y : Z) => (up^[H-((active i h).val+1)]) y.val
      let pick := fun i h y => code (i==1) (act (i==1) (path i h y))
      let loss := fun i h y => cost (i==1) (path i h y)
      let menus := fun i (y : Z) => {x | ∃ j : Fin H,
        x = own i (act i ((up^[H-(j.val+1)]) y.val))}
      let C := {c : N → ℝ // valid c}
      let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else leaf₀
      let E := ∀ j, Option (D j)
      let form := fun i x => ((par i x).map (name i),(menu i x).image (name i))
      let wt := fun (c : C) (p : ∀ i, ℕ → Past → D i → ℝ) (x : Tape) => ∏ t : Fin T,
        prob c.val (p false t.val (past t.val x)) (p true t.val (past t.val x)) (x t)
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
        let sparse := fun t (v : (ℕ × ℕ) → ℝ) => ∑ s ∈ range t, ∑ e : Fin (K i) × E
            with ∃ j < s+1, a j e.1 = e.2,
          let y := (e.2 side).elim (1:ℝ) (fun d => v (name side d))
          y * est s e + (weight (s+1) e-weight s e)*B y (q s e)
        (∀ t, t < T → ∀ e, n (t+1) e = n t e + inc t e) ∧
        (∀ t, t ≤ T →
          let v := select (info t) (sparse t)
          (∀ e, own side e ∈ recSet t → plan t e = v (name side e)) ∧
          (∀ e, own side e ∉ recSet t →
            plan t e = base side (plan t) (own side e) / (menu side (own side e)).card))
      ∀ c : C, ∃ p : ∀ i, ℕ → Past → D i → ℝ,
        (∀ i t, t < T → ∀ σ, p i t σ ∈ U i) ∧
        (∀ x, 0 < wt c p x → ∀ i, follows p x i) ∧
        (∀ i x, 0 < wt c p x → avg p i x ∈ U i) ∧
        (∑ ω : {x : Tape // 0 < wt c p x},
          if ε < gap c.val (avg p false ω.val) (avg p true ω.val) then wt c p ω.val else 0) ≤ δ
    terminal = true → pool = false → ∀ (T Kterm : ℕ), 0 < T → 0 < Kterm →
    (∀ w, allowed w → ∀ i, w i ⟨H-1,by omega⟩ ≤ Kterm+1) →
    8*(48*log (16 * ((T:ℝ)+1)^4 / δ))^2 * Kterm / ε^2 ≤ T → candidate T := by
  have strengthened {Names : Type} (terminalRun : let Xplan := Names → ℝ
      let visible := fun (B : Set (Option Names × Finset Names)) =>
        {x : Xplan | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2,x e) = b.1.elim (1:ℝ) x}
      ∃ select : Set (Option Names × Finset Names) → (Xplan → ℝ) → Xplan,
      ∀ {N : Type} (T H : ℕ) (hH : 0 < H) (hT : 0 < T) (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (nodes : ℕ → Finset N) (up : N → N)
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
      (c : N → ℝ) (hc : ∀ z, 0 ≤ c z) (init : ∑ z ∈ nodes 0, c z = 1)
      (kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
          own false a = obs false y → own true b = obs true y →
          (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
      (cost : Bool → N → ℝ) (hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
      (complement : ∀ x, cost false x = 1 - cost true x)
      (fixed : ∀ i (j : Fin H), j.val + 1 < H →
        ∃ cst, ∀ x ∈ nodes (j.val+1), cost i x = cst)
      (cap : Bool → ℕ) (hcap : ∀ i, ((nodes H).image (act i)).card ≤ cap i)
      (name : ∀ i, D i → Names) (hn : ∀ i, Function.Injective (name i))
      (leaf₀ : ↥(nodes H)),
      let m : ℝ := 1
      let κ : ℝ := 1
      let K := fun _ : Fin 2 => (1:ℕ)
      let active : (i : Fin 2) → Fin (K i) → Fin H :=
        fun _ _ => ⟨H-1,Nat.sub_lt hH Nat.one_pos⟩
      let Kterm := max (cap false - 1) (cap true - 1)
      let menu := fun i x => univ.filter (fun e => own i e = x)
      let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
      let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                             ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
      let A := fun i h => (nodes (h+1)).image (act i)
      let E := ∀ i, Option (D i)
      let tag := fun i (e : Option (D i)) => Function.update (fun j => (none : Option (D j))) i e
      let key := fun i (e : D i) => some e
      let code := fun i e => tag i (key i e)
        let project := fun (i : Fin 2) (u : D (i==1) → ℝ) (e : Fin (K i) × E) =>
          (e.2 (i==1)).elim (1:ℝ) u
        ∃ (ix : (i : Fin 2) → ↥(nodes H) → Option (Fin (K i) × E)),
        (∀ i u, u ∈ U (i == 1) → ∀ y : ↥(nodes H),
           (ix i y).elim (1:ℝ) (project i u) = u (act (i == 1) y.val)) ∧
        let label := fun (i : Fin 2) (_ : Fin (K i)) x => code (i==1) (act (i==1) x)
      let χ : ℕ → N → ℝ := Nat.rec (motive := fun _ => N → ℝ) c
        (fun _ prev z => prev (up z) * c z)
      let Z := ↥(nodes H)
      let S := Fin T → Option Z
      let Q := fun i => project i '' U (i == 1)
      let chance := fun y : Z => χ H y.val
      let d := fun i h => (active i h).val + 1
      let path := fun i h (y : Z) => (up^[H-d i h]) y.val
      let pick := fun i h y => label i h (path i h y)
      let loss := fun i h y => cost (i == 1) (path i h y)
      let menus := fun i (y : Z) => {x | ∃ j : Fin H,
        x = own i (act i ((up^[H-(j.val+1)]) y.val))}
      let readLeaf := fun (σ : S) (s : ℕ) => if h : s < T then (σ ⟨s,h⟩).getD leaf₀ else leaf₀
      let M := fun i σ s => menus i (readLeaf σ s)
      let form := fun i x => ((par i x).map (name i),(menu i x).image (name i))
      let I := log (16 * ((1:ℕ):ℝ) * ((T:ℝ)+1)^4 / δ)
      let L := log (4+2*(T:ℝ)/m)
      I = log (16 * ((T:ℝ)+1)^4 / δ) ∧
      ∃ plans : (i : Bool) → ℕ → S → D i → ℝ,
        (∀ i t, t ≤ T → ∀ σ, plans i t σ ∈ U i) ∧
        (∀ (i : Fin 2) t (σ τ : S), t ≤ T →
          (∀ s < t, M (i==1) σ s = M (i==1) τ s ∧
           (∀ h, pick i h (readLeaf σ s) = pick i h (readLeaf τ s)) ∧
           (∀ h, loss i h (readLeaf σ s) = loss i h (readLeaf τ s))) →
          plans (i==1) t σ = plans (i==1) t τ) ∧
      let q₀ := fun i t σ => project i (plans (i == 1) t σ)
      let r := fun i h t σ x => χ (d i h) x *
        plans (!(i == 1)) t σ (act (!(i == 1)) x)
      let v₀ := fun (k : Bool) (i : Fin 2) t σ (e : Fin (K i) × E) =>
        ∑ x ∈ nodes (d i e.1) with label i e.1 x = e.2,
          r i e.1 t σ x * (if k then (1:ℝ) else cost (i == 1) x)
      let P := fun t (σ : S) y =>
        chance y * (ix 0 y).elim (1:ℝ) (q₀ 0 t σ) * (ix 1 y).elim (1:ℝ) (q₀ 1 t σ)
      let Tape := Fin T → Z
      let past := fun t (x : Tape) j => if j.val < t then some (x j) else none
      let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else leaf₀
      let wt := fun n (x : Tape) => ∏ t ∈ range n, P t (past t x) (draw t x)
      let Ω := {x : Tape // 0 < wt T x}
      let w := fun ω : Ω => wt T ω.val
      let hist := fun t (ω : Ω) => past t ω.val
      let a := fun i (ω : Ω) t h => pick i h (draw t ω.val)
      let z := fun i (ω : Ω) t h => loss i h (draw t ω.val)
      let q := fun i (ω : Ω) t => q₀ i t (hist t ω)
      let v := fun k i (ω : Ω) t => v₀ k i t (hist t ω)
      let reward := fun y : Z => ∑ j : Fin H, cost true ((up^[H-(j.val+1)]) y.val)
      let J := fun (u : Fin (K 0) × E → ℝ) (b : Fin (K 1) × E → ℝ) =>
        ∑ y, chance y * (ix 0 y).elim (1:ℝ) u * (ix 1 y).elim (1:ℝ) b * reward y
      let lossTot := fun i ω t (u : Fin (K i) × E → ℝ) => ∑ h, ∑ e, u (h,e) * v false i ω t (h,e)
      ∃ n : (i : Fin 2) → Ω → ℕ → Fin (K i) × E → ℝ,
      (∀ i ω e, n i ω 0 e = 0) ∧
      let shift : ℝ := m / (3*m+2*T)
      let k := fun i ω h t => ((range t).image fun s => a i ω s h).card
      let V := fun i ω h => k i ω h T
      let scale := fun i ω h t => √((1+(k i ω h t:ℝ))/T)
      let b := fun i ω h t => 4*I + κ / scale i ω h t
      let g := fun i ω t (e : Fin (K i) × E) => b i ω e.1 t / (m + n i ω t e)
      let inc := fun i ω t (e : Fin (K i) × E) =>
        if a i ω t e.1 = e.2 then 1/(q i ω t e + g i ω t e) else 0
      let est := fun i ω t (e : Fin (K i) × E) =>
        if e.2 = a i ω t e.1 then z i ω t e.1/(q i ω t e + g i ω t e) else 0
      let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
      let weight := fun i ω t (e : Fin (K i) × E) =>
        scale i ω e.1 t * ((if 0 < n i ω t e then m else 0) + n i ω t e)
      let F := fun i ω t (x : Fin (K i) × E → ℝ) =>
        ∑ s ∈ range t, ∑ e, (x e * est i ω s e + (weight i ω (s+1) e-weight i ω s e)*B (x e) (q i ω s e))
      let recSet := fun i (ω : Ω) t => {x | ∃ s < t, x ∈ menus i (draw s ω.val)}
      let info := fun i ω t => form i '' (recSet i ω t)
      let sparse := fun i ω t (x : Xplan) => ∑ s ∈ range t, ∑ e : Fin (K i) × E
          with ∃ j < s+1, a i ω j e.1 = e.2,
        let r := (e.2 (i==1)).elim (1:ℝ) (fun d => x (name (i==1) d))
        r * est i ω s e + (weight i ω (s+1) e-weight i ω s e)*B r (q i ω s e)
      (∀ i ω t, t ≤ T →
        let b := i == (1 : Fin 2)
        let v := select (info b ω t) (sparse i ω t)
        (∀ e, own b e ∈ recSet b ω t → plans b t (hist t ω) e = v (name b e)) ∧
        (∀ e, own b e ∉ recSet b ω t →
          plans b t (hist t ω) e = base b (plans b t (hist t ω)) (own b e) / (menu b (own b e)).card) ∧
        (∀ x : Xplan, sparse i ω t x = F i ω t (project i (fun d => x (name b d)))) ∧
        IsMinOn (sparse i ω t) (visible (info b ω t)) v) ∧
      let avg := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • q i ω t.val
      let gap := fun ω => sSup ((fun u => J u (avg 1 ω)) '' Q 0) - sInf (J (avg 0 ω) '' Q 1)
      let R := fun i ω (u : Fin (K i) × E → ℝ) =>
        ∑ t ∈ range T, ∑ h, ∑ e, (q i ω t (h,e) - u (h,e))*v false i ω t (h,e)
      let Reg := fun i ω => sSup ((R i ω) '' Q i)
      ((∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + inc i ω t e) ∧
      (∀ i ω t, t ≤ T → ∀ x ∈ Q i, F i ω t (q i ω t) ≤ F i ω t x)) ∧
      (∀ i ω, V i ω (0 : Fin 1) ≤ Kterm + 1) ∧
      (∑ ω, w ω = 1) ∧
      (∀ i ω, avg i ω ∈ Q i) ∧
      (∀ ω, (T:ℝ) * gap ω = ∑ i, Reg i ω) ∧
      (Kterm = 0 → ∀ u ∈ Q 0, ∀ v ∈ Q 1,
        sSup ((fun x => J x v) '' Q 0) - sInf (J u '' Q 1) = 0) ∧
      ∃ bad : Fin 2 → Ω → Bool,
        (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ ∧
        (∀ i ω, bad i ω = false →
          Reg i ω ≤ 48 * I * √((T:ℝ)*V i ω (0 : Fin 1))) ∧
        ∀ ε : ℝ, 0 < ε → 0 < Kterm → 8 * (48*I)^2 * Kterm / ε^2 ≤ T →
          (∑ ω, if ε < gap ω then w ω else 0) ≤ δ) : let Xplan := Names → ℝ
      let visible := fun (B : Set (Option Names × Finset Names)) =>
        {x : Xplan | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2,x e) = b.1.elim (1:ℝ) x}
      ∃ select : Set (Option Names × Finset Names) → (Xplan → ℝ) → Xplan,
      ∀ {N : Type} (T H : ℕ) (hH : 0 < H) (hT : 0 < T) (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (nodes : ℕ → Finset N) (up : N → N)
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
      (c : N → ℝ) (hc : ∀ z, 0 ≤ c z) (init : ∑ z ∈ nodes 0, c z = 1)
      (kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
          own false a = obs false y → own true b = obs true y →
          (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
      (cost : Bool → N → ℝ) (hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
      (complement : ∀ x, cost false x = 1 - cost true x)
      (fixed : ∀ i (j : Fin H), j.val + 1 < H →
        ∃ cst, ∀ x ∈ nodes (j.val+1), cost i x = cst)
      (cap : Bool → ℕ) (hcap : ∀ i, ((nodes H).image (act i)).card ≤ cap i)
      (name : ∀ i, D i → Names) (hn : ∀ i, Function.Injective (name i))
      (leaf₀ : ↥(nodes H)),
      let m : ℝ := 1
      let κ : ℝ := 1
      let K := fun _ : Fin 2 => (1:ℕ)
      let active : (i : Fin 2) → Fin (K i) → Fin H :=
        fun _ _ => ⟨H-1,Nat.sub_lt hH Nat.one_pos⟩
      let Kterm := max (cap false - 1) (cap true - 1)
      let menu := fun i x => univ.filter (fun e => own i e = x)
      let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
      let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                             ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
      let A := fun i h => (nodes (h+1)).image (act i)
      let E := ∀ i, Option (D i)
      let tag := fun i (e : Option (D i)) => Function.update (fun j => (none : Option (D j))) i e
      let key := fun i (e : D i) => some e
      let code := fun i e => tag i (key i e)
        let project := fun (i : Fin 2) (u : D (i==1) → ℝ) (e : Fin (K i) × E) =>
          (e.2 (i==1)).elim (1:ℝ) u
        ∃ (ix : (i : Fin 2) → ↥(nodes H) → Option (Fin (K i) × E)),
        (∀ i u, u ∈ U (i == 1) → ∀ y : ↥(nodes H),
           (ix i y).elim (1:ℝ) (project i u) = u (act (i == 1) y.val)) ∧
        let label := fun (i : Fin 2) (_ : Fin (K i)) x => code (i==1) (act (i==1) x)
      let χ : ℕ → N → ℝ := Nat.rec (motive := fun _ => N → ℝ) c
        (fun _ prev z => prev (up z) * c z)
      let Z := ↥(nodes H)
      let S := Fin T → Option Z
      let Q := fun i => project i '' U (i == 1)
      let chance := fun y : Z => χ H y.val
      let d := fun i h => (active i h).val + 1
      let path := fun i h (y : Z) => (up^[H-d i h]) y.val
      let pick := fun i h y => label i h (path i h y)
      let loss := fun i h y => cost (i == 1) (path i h y)
      let menus := fun i (y : Z) => {x | ∃ j : Fin H,
        x = own i (act i ((up^[H-(j.val+1)]) y.val))}
      let readLeaf := fun (σ : S) (s : ℕ) => if h : s < T then (σ ⟨s,h⟩).getD leaf₀ else leaf₀
      let M := fun i σ s => menus i (readLeaf σ s)
      let form := fun i x => ((par i x).map (name i),(menu i x).image (name i))
      let I := log (16 * ((1:ℕ):ℝ) * ((T:ℝ)+1)^4 / δ)
      let L := log (4+2*(T:ℝ)/m)
      I = log (16 * ((T:ℝ)+1)^4 / δ) ∧
      ∃ plans : (i : Bool) → ℕ → S → D i → ℝ,
        (∀ i t, t ≤ T → ∀ σ, plans i t σ ∈ U i) ∧
        (∀ (i : Fin 2) t (σ τ : S), t ≤ T →
          (∀ s < t, M (i==1) σ s = M (i==1) τ s ∧
           (∀ h, pick i h (readLeaf σ s) = pick i h (readLeaf τ s)) ∧
           (∀ h, loss i h (readLeaf σ s) = loss i h (readLeaf τ s))) →
          plans (i==1) t σ = plans (i==1) t τ) ∧
      let q₀ := fun i t σ => project i (plans (i == 1) t σ)
      let r := fun i h t σ x => χ (d i h) x *
        plans (!(i == 1)) t σ (act (!(i == 1)) x)
      let v₀ := fun (k : Bool) (i : Fin 2) t σ (e : Fin (K i) × E) =>
        ∑ x ∈ nodes (d i e.1) with label i e.1 x = e.2,
          r i e.1 t σ x * (if k then (1:ℝ) else cost (i == 1) x)
      let P := fun t (σ : S) y =>
        chance y * (ix 0 y).elim (1:ℝ) (q₀ 0 t σ) * (ix 1 y).elim (1:ℝ) (q₀ 1 t σ)
      let Tape := Fin T → Z
      let past := fun t (x : Tape) j => if j.val < t then some (x j) else none
      let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else leaf₀
      let wt := fun n (x : Tape) => ∏ t ∈ range n, P t (past t x) (draw t x)
      let Ω := {x : Tape // 0 < wt T x}
      let w := fun ω : Ω => wt T ω.val
      let hist := fun t (ω : Ω) => past t ω.val
      let a := fun i (ω : Ω) t h => pick i h (draw t ω.val)
      let z := fun i (ω : Ω) t h => loss i h (draw t ω.val)
      let q := fun i (ω : Ω) t => q₀ i t (hist t ω)
      let v := fun k i (ω : Ω) t => v₀ k i t (hist t ω)
      let reward := fun y : Z => ∑ j : Fin H, cost true ((up^[H-(j.val+1)]) y.val)
      let J := fun (u : Fin (K 0) × E → ℝ) (b : Fin (K 1) × E → ℝ) =>
        ∑ y, chance y * (ix 0 y).elim (1:ℝ) u * (ix 1 y).elim (1:ℝ) b * reward y
      let lossTot := fun i ω t (u : Fin (K i) × E → ℝ) => ∑ h, ∑ e, u (h,e) * v false i ω t (h,e)
      ∃ n : (i : Fin 2) → Ω → ℕ → Fin (K i) × E → ℝ,
      (∀ i ω e, n i ω 0 e = 0) ∧
      let shift : ℝ := m / (3*m+2*T)
      let k := fun i ω h t => ((range t).image fun s => a i ω s h).card
      let V := fun i ω h => k i ω h T
      let scale := fun i ω h t => √((1+(k i ω h t:ℝ))/T)
      let b := fun i ω h t => 4*I + κ / scale i ω h t
      let g := fun i ω t (e : Fin (K i) × E) => b i ω e.1 t / (m + n i ω t e)
      let inc := fun i ω t (e : Fin (K i) × E) =>
        if a i ω t e.1 = e.2 then 1/(q i ω t e + g i ω t e) else 0
      let est := fun i ω t (e : Fin (K i) × E) =>
        if e.2 = a i ω t e.1 then z i ω t e.1/(q i ω t e + g i ω t e) else 0
      let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
      let weight := fun i ω t (e : Fin (K i) × E) =>
        scale i ω e.1 t * ((if 0 < n i ω t e then m else 0) + n i ω t e)
      let F := fun i ω t (x : Fin (K i) × E → ℝ) =>
        ∑ s ∈ range t, ∑ e, (x e * est i ω s e + (weight i ω (s+1) e-weight i ω s e)*B (x e) (q i ω s e))
      let recSet := fun i (ω : Ω) t => {x | ∃ s < t, x ∈ menus i (draw s ω.val)}
      let info := fun i ω t => form i '' (recSet i ω t)
      let sparse := fun i ω t (x : Xplan) => ∑ s ∈ range t, ∑ e : Fin (K i) × E
          with ∃ j < s+1, a i ω j e.1 = e.2,
        let r := (e.2 (i==1)).elim (1:ℝ) (fun d => x (name (i==1) d))
        r * est i ω s e + (weight i ω (s+1) e-weight i ω s e)*B r (q i ω s e)
      (∀ i ω t, t ≤ T →
        let b := i == (1 : Fin 2)
        let v := select (info b ω t) (sparse i ω t)
        (∀ e, own b e ∈ recSet b ω t → plans b t (hist t ω) e = v (name b e)) ∧
        (∀ e, own b e ∉ recSet b ω t →
          plans b t (hist t ω) e = base b (plans b t (hist t ω)) (own b e) / (menu b (own b e)).card) ∧
        (∀ x : Xplan, sparse i ω t x = F i ω t (project i (fun d => x (name b d)))) ∧
        IsMinOn (sparse i ω t) (visible (info b ω t)) v) ∧
      let avg := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • q i ω t.val
      let gap := fun ω => sSup ((fun u => J u (avg 1 ω)) '' Q 0) - sInf (J (avg 0 ω) '' Q 1)
      let R := fun i ω (u : Fin (K i) × E → ℝ) =>
        ∑ t ∈ range T, ∑ h, ∑ e, (q i ω t (h,e) - u (h,e))*v false i ω t (h,e)
      let Reg := fun i ω => sSup ((R i ω) '' Q i)
      let full := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • plans i t.val (hist t.val ω)
      let pay := fun (x : D false → ℝ) (y : D true → ℝ) =>
        ∑ z : Z, chance z * x (act false z.val) * y (act true z.val) * reward z
      let riskGap := fun ω => sSup ((fun x => pay x (full true ω)) '' U false) -
        sInf (pay (full false ω) '' U true)
      ((∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + inc i ω t e) ∧
      (∀ i ω t, t ≤ T → ∀ x ∈ Q i, F i ω t (q i ω t) ≤ F i ω t x)) ∧
      (∀ i ω, V i ω (0 : Fin 1) ≤ Kterm + 1) ∧
      (∑ ω, w ω = 1) ∧
      (∀ i ω, avg i ω ∈ Q i) ∧
      (∀ ω, (T:ℝ) * gap ω = ∑ i, Reg i ω) ∧
      (Kterm = 0 → ∀ u ∈ Q 0, ∀ v ∈ Q 1,
        sSup ((fun x => J x v) '' Q 0) - sInf (J u '' Q 1) = 0) ∧
      (∃ bad : Fin 2 → Ω → Bool,
        (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ ∧
        (∀ i ω, bad i ω = false →
          Reg i ω ≤ 48 * I * √((T:ℝ)*V i ω (0 : Fin 1))) ∧
        ∀ ε : ℝ, 0 < ε → 0 < Kterm → 8 * (48*I)^2 * Kterm / ε^2 ≤ T →
          (∑ ω, if ε < gap ω then w ω else 0) ≤ δ) ∧
      (∀ i ω, full i ω ∈ U i) ∧
      (∀ ε : ℝ, 0 < ε → 0 < Kterm → 8 * (48*I)^2 * Kterm / ε^2 ≤ T →
        (∑ ω, if ε < riskGap ω then w ω else 0) ≤ δ) ∧
      (Kterm = 0 → ∀ u ∈ U false, ∀ v ∈ U true,
        sSup ((fun x => pay x v) '' U false) - sInf (pay u '' U true) = 0) := by
    have transfer {E Z : Type} [Fintype Z] (T : ℕ) (ht : 0 < T)
        (K : Fin 2 → ℕ) (D : Bool → Type)
        (U : (i : Bool) → Set (D i → ℝ))
        (project : (i : Fin 2) → (D (i == 1) → ℝ) → Fin (K i) × E → ℝ)
        (ix : (i : Fin 2) → Z → Option (Fin (K i) × E))
        (act : ∀ i, Z → D i)
        (terminal : ∀ i u, u ∈ U (i == 1) → ∀ y, (ix i y).elim (1:ℝ) (project i u) = u (act (i == 1) y))
        (chance reward : Z → ℝ)
        (p : (i : Bool) → Fin T → D i → ℝ)
        (feas : ∀ i t, p i t ∈ U i) :
        let Q := fun i => project i '' U (i==1)
        let avg := fun i => ∑ t : Fin T, (T:ℝ)⁻¹ • project i (p (i==1) t)
        let full := fun i => ∑ t : Fin T, (T:ℝ)⁻¹ • p i t
        let J := fun (u : Fin (K 0) × E → ℝ) (b : Fin (K 1) × E → ℝ) =>
          ∑ y, chance y * (ix 0 y).elim (1:ℝ) u * (ix 1 y).elim (1:ℝ) b * reward y
        let J₀ := fun (u : D false → ℝ) (b : D true → ℝ) =>
          ∑ y, chance y * u (act false y) * b (act true y) * reward y
        (sSup ((fun u => J u (avg 1)) '' Q 0) - sInf (J (avg 0) '' Q 1)) =
          (sSup ((fun u => J₀ u (full true)) '' U false) - sInf (J₀ (full false) '' U true)) := by
      intro Q avg full J J₀
      have pos : 0 < (T : ℝ) := by exact_mod_cast ht
      have readout (i y) :
          (ix i y).elim (1:ℝ) (avg i) = full (i==1) (act (i==1) y) := by
        have eq (t) := terminal i _ (feas (i==1) t) y
        cases h : ix i y with
        | none =>
          change 1 = full (i==1) (act (i==1) y)
          have e (t) : 1 = p (i==1) t (act (i==1) y) := by
            simpa only [h, Option.elim_none] using eq t
          simp only [full,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← e,mul_one]
          simp [pos.ne']
        | some a =>
          change avg i a = full (i==1) (act (i==1) y)
          simp only [avg,full,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
          refine sum_congr rfl fun t _ => congrArg ((T:ℝ)⁻¹ * ·) ?_
          simpa only [h, Option.elim_some] using eq t
      have row : (fun u => J u (avg 1)) '' Q 0 = (fun u => J₀ u (full true)) '' U false := by
        unfold Q
        rw [Set.image_image]
        apply Set.EqOn.image_eq
        intro u hu
        change J (project 0 u) (avg 1) = J₀ u (full true)
        unfold J J₀
        apply sum_congr rfl
        intro y _
        rw [terminal 0 u hu y, readout 1 y]
        rfl
      have col : J (avg 0) '' Q 1 = J₀ (full false) '' U true := by
        unfold Q
        rw [Set.image_image]
        apply Set.EqOn.image_eq
        intro b hb
        change J (avg 0) (project 1 b) = J₀ (full false) b
        unfold J J₀
        apply sum_congr rfl
        intro y _
        rw [readout 0 y, terminal 1 b hb y]
        rfl
      rw [row,col]

    intro Xplan visible
    obtain ⟨select,run⟩ := terminalRun
    refine ⟨select,?_⟩
    intro N T H hH hT δ hd hd1 nodes up X D inst own obs act par dep hmenu hdep hpar
      hprev hlegal hrec c hc init kernel cost hloss complement fixed cap hcap name hn leaf₀
      m κ K active Kterm menu base U A E tag key code project
    have tpos : 0 < (T : ℝ) := by exact_mod_cast hT
    obtain ⟨ix,terminal,play⟩ := run T H hH hT δ hd hd1 nodes up X D own obs act par dep
      hmenu hdep hpar hprev hlegal hrec c hc init kernel cost hloss complement fixed cap hcap name hn leaf₀
    refine ⟨ix,terminal,?_⟩
    intro label χ Z S Q chance d path pick loss menus readLeaf M form I L
    obtain ⟨ilog,plans,feasible,privateResponses,data⟩ := play
    refine ⟨ilog,plans,feasible,privateResponses,?_⟩
    intro q₀ r v₀ P Tape past draw wt Ω w hist a z q v reward J lossTot
    obtain ⟨n,initN,record,details⟩ := data
    refine ⟨n,initN,?_⟩
    intro shift k V scale b g inc est B lam F recSet info sparse
    refine ⟨record,?_⟩
    intro avg gap R Reg full pay riskGap
    obtain ⟨upd,vis,norm,feas,ident,zero,bad,joint,raw,fail⟩ := details
    refine ⟨upd,vis,norm,feas,ident,zero,⟨bad,joint,raw,fail⟩,?_,?_,?_⟩
    · intro i ω
      have ok (t : Fin T) := feasible i t.val t.isLt.le (hist t.val ω)
      have value (e) : full i ω e = ∑ t : Fin T, (T:ℝ)⁻¹ * plans i t.val (hist t.val ω) e := by
        simp only [full,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      constructor
      · intro e
        rw [value]
        exact sum_nonneg fun t _ => mul_nonneg (by positivity) ((ok t).1 e)
      · intro x
        have weighted : (∑ e ∈ menu i x, full i ω e) =
            ∑ t : Fin T, (T:ℝ)⁻¹ * base i (plans i t.val (hist t.val ω)) x := by
          simp only [value]
          rw [Finset.sum_comm]
          apply sum_congr rfl
          intro t _
          rw [← Finset.mul_sum]
          exact congrArg ((T:ℝ)⁻¹ * ·) ((ok t).2 x)
        rw [weighted]
        unfold base
        cases par i x with
        | some e => exact (value e).symm
        | none =>
          simp only [Option.elim_none,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          exact mul_inv_cancel₀ tpos.ne'

    · have eq : gap = riskGap := by
        funext ω
        exact transfer T hT K D U project ix (fun i (z : Z) => act i z.val) terminal chance reward
          (fun i (t : Fin T) => plans i t.val (hist t.val ω))
          (fun i t => feasible i t.val t.isLt.le (hist t.val ω))
      intro ε he hp ht
      rw [← eq]
      exact fail ε he hp ht
    · intro empty u hu v hv
      have row : (fun x => J x (project 1 v)) '' Q 0 = (fun x => pay x v) '' U false := by
        unfold Q
        rw [Set.image_image]
        apply Set.EqOn.image_eq
        intro x hx
        change J (project 0 x) (project 1 v) = pay x v
        unfold J pay
        apply sum_congr rfl
        intro y _
        rw [terminal 0 x hx y,terminal 1 v hv y]
        rfl
      have col : J (project 0 u) '' Q 1 = pay u '' U true := by
        unfold Q
        rw [Set.image_image]
        apply Set.EqOn.image_eq
        intro y hy
        change J (project 0 u) (project 1 y) = pay u y
        unfold J pay
        apply sum_congr rfl
        intro x _
        rw [terminal 0 u hu x,terminal 1 y hy x]
        rfl
      rw [← row,← col]
      exact zero empty _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  have terminalFull : ∀ {Names : Type}, let Xplan := Names → ℝ
    let visible := fun (B : Set (Option Names × Finset Names)) =>
      {x : Xplan | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2,x e) = b.1.elim (1:ℝ) x}
    ∃ select : Set (Option Names × Finset Names) → (Xplan → ℝ) → Xplan,
    ∀ {N : Type} (T H : ℕ) (hH : 0 < H) (hT : 0 < T) (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (nodes : ℕ → Finset N) (up : N → N)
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
    (c : N → ℝ) (hc : ∀ z, 0 ≤ c z) (init : ∑ z ∈ nodes 0, c z = 1)
    (kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
    (cost : Bool → N → ℝ) (hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
    (complement : ∀ x, cost false x = 1 - cost true x)
    (fixed : ∀ i (j : Fin H), j.val + 1 < H →
      ∃ cst, ∀ x ∈ nodes (j.val+1), cost i x = cst)
    (cap : Bool → ℕ) (hcap : ∀ i, ((nodes H).image (act i)).card ≤ cap i)
    (name : ∀ i, D i → Names) (hn : ∀ i, Function.Injective (name i))
    (leaf₀ : ↥(nodes H)),
    let m : ℝ := 1
    let κ : ℝ := 1
    let K := fun _ : Fin 2 => (1:ℕ)
    let active : (i : Fin 2) → Fin (K i) → Fin H :=
      fun _ _ => ⟨H-1,Nat.sub_lt hH Nat.one_pos⟩
    let Kterm := max (cap false - 1) (cap true - 1)
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
    let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
    let A := fun i h => (nodes (h+1)).image (act i)
    let E := ∀ i, Option (D i)
    let tag := fun i (e : Option (D i)) => Function.update (fun j => (none : Option (D j))) i e
    let key := fun i (e : D i) => some e
    let code := fun i e => tag i (key i e)
      let project := fun (i : Fin 2) (u : D (i==1) → ℝ) (e : Fin (K i) × E) =>
        (e.2 (i==1)).elim (1:ℝ) u
      ∃ (ix : (i : Fin 2) → ↥(nodes H) → Option (Fin (K i) × E)),
      (∀ i u, u ∈ U (i == 1) → ∀ y : ↥(nodes H),
         (ix i y).elim (1:ℝ) (project i u) = u (act (i == 1) y.val)) ∧
      let label := fun (i : Fin 2) (_ : Fin (K i)) x => code (i==1) (act (i==1) x)
    let χ : ℕ → N → ℝ := Nat.rec (motive := fun _ => N → ℝ) c
      (fun _ prev z => prev (up z) * c z)
    let Z := ↥(nodes H)
    let S := Fin T → Option Z
    let Q := fun i => project i '' U (i == 1)
    let chance := fun y : Z => χ H y.val
    let d := fun i h => (active i h).val + 1
    let path := fun i h (y : Z) => (up^[H-d i h]) y.val
    let pick := fun i h y => label i h (path i h y)
    let loss := fun i h y => cost (i == 1) (path i h y)
    let menus := fun i (y : Z) => {x | ∃ j : Fin H,
      x = own i (act i ((up^[H-(j.val+1)]) y.val))}
    let readLeaf := fun (σ : S) (s : ℕ) => if h : s < T then (σ ⟨s,h⟩).getD leaf₀ else leaf₀
    let M := fun i σ s => menus i (readLeaf σ s)
    let form := fun i x => ((par i x).map (name i),(menu i x).image (name i))
    let I := log (16 * ((1:ℕ):ℝ) * ((T:ℝ)+1)^4 / δ)
    let L := log (4+2*(T:ℝ)/m)
    I = log (16 * ((T:ℝ)+1)^4 / δ) ∧
    ∃ plans : (i : Bool) → ℕ → S → D i → ℝ,
      (∀ i t, t ≤ T → ∀ σ, plans i t σ ∈ U i) ∧
      (∀ (i : Fin 2) t (σ τ : S), t ≤ T →
        (∀ s < t, M (i==1) σ s = M (i==1) τ s ∧
         (∀ h, pick i h (readLeaf σ s) = pick i h (readLeaf τ s)) ∧
         (∀ h, loss i h (readLeaf σ s) = loss i h (readLeaf τ s))) →
        plans (i==1) t σ = plans (i==1) t τ) ∧
    let q₀ := fun i t σ => project i (plans (i == 1) t σ)
    let r := fun i h t σ x => χ (d i h) x *
      plans (!(i == 1)) t σ (act (!(i == 1)) x)
    let v₀ := fun (k : Bool) (i : Fin 2) t σ (e : Fin (K i) × E) =>
      ∑ x ∈ nodes (d i e.1) with label i e.1 x = e.2,
        r i e.1 t σ x * (if k then (1:ℝ) else cost (i == 1) x)
    let P := fun t (σ : S) y =>
      chance y * (ix 0 y).elim (1:ℝ) (q₀ 0 t σ) * (ix 1 y).elim (1:ℝ) (q₀ 1 t σ)
    let Tape := Fin T → Z
    let past := fun t (x : Tape) j => if j.val < t then some (x j) else none
    let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else leaf₀
    let wt := fun n (x : Tape) => ∏ t ∈ range n, P t (past t x) (draw t x)
    let Ω := {x : Tape // 0 < wt T x}
    let w := fun ω : Ω => wt T ω.val
    let hist := fun t (ω : Ω) => past t ω.val
    let a := fun i (ω : Ω) t h => pick i h (draw t ω.val)
    let z := fun i (ω : Ω) t h => loss i h (draw t ω.val)
    let q := fun i (ω : Ω) t => q₀ i t (hist t ω)
    let v := fun k i (ω : Ω) t => v₀ k i t (hist t ω)
    let reward := fun y : Z => ∑ j : Fin H, cost true ((up^[H-(j.val+1)]) y.val)
    let J := fun (u : Fin (K 0) × E → ℝ) (b : Fin (K 1) × E → ℝ) =>
      ∑ y, chance y * (ix 0 y).elim (1:ℝ) u * (ix 1 y).elim (1:ℝ) b * reward y
    let lossTot := fun i ω t (u : Fin (K i) × E → ℝ) => ∑ h, ∑ e, u (h,e) * v false i ω t (h,e)
    ∃ n : (i : Fin 2) → Ω → ℕ → Fin (K i) × E → ℝ,
    (∀ i ω e, n i ω 0 e = 0) ∧
    let shift : ℝ := m / (3*m+2*T)
    let k := fun i ω h t => ((range t).image fun s => a i ω s h).card
    let V := fun i ω h => k i ω h T
    let scale := fun i ω h t => √((1+(k i ω h t:ℝ))/T)
    let b := fun i ω h t => 4*I + κ / scale i ω h t
    let g := fun i ω t (e : Fin (K i) × E) => b i ω e.1 t / (m + n i ω t e)
    let inc := fun i ω t (e : Fin (K i) × E) =>
      if a i ω t e.1 = e.2 then 1/(q i ω t e + g i ω t e) else 0
    let est := fun i ω t (e : Fin (K i) × E) =>
      if e.2 = a i ω t e.1 then z i ω t e.1/(q i ω t e + g i ω t e) else 0
    let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
    let weight := fun i ω t (e : Fin (K i) × E) =>
      scale i ω e.1 t * ((if 0 < n i ω t e then m else 0) + n i ω t e)
    let F := fun i ω t (x : Fin (K i) × E → ℝ) =>
      ∑ s ∈ range t, ∑ e, (x e * est i ω s e + (weight i ω (s+1) e-weight i ω s e)*B (x e) (q i ω s e))
    let recSet := fun i (ω : Ω) t => {x | ∃ s < t, x ∈ menus i (draw s ω.val)}
    let info := fun i ω t => form i '' (recSet i ω t)
    let sparse := fun i ω t (x : Xplan) => ∑ s ∈ range t, ∑ e : Fin (K i) × E
        with ∃ j < s+1, a i ω j e.1 = e.2,
      let r := (e.2 (i==1)).elim (1:ℝ) (fun d => x (name (i==1) d))
      r * est i ω s e + (weight i ω (s+1) e-weight i ω s e)*B r (q i ω s e)
    (∀ i ω t, t ≤ T →
      let b := i == (1 : Fin 2)
      let v := select (info b ω t) (sparse i ω t)
      (∀ e, own b e ∈ recSet b ω t → plans b t (hist t ω) e = v (name b e)) ∧
      (∀ e, own b e ∉ recSet b ω t →
        plans b t (hist t ω) e = base b (plans b t (hist t ω)) (own b e) / (menu b (own b e)).card) ∧
      (∀ x : Xplan, sparse i ω t x = F i ω t (project i (fun d => x (name b d)))) ∧
      IsMinOn (sparse i ω t) (visible (info b ω t)) v) ∧
    let avg := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • q i ω t.val
    let gap := fun ω => sSup ((fun u => J u (avg 1 ω)) '' Q 0) - sInf (J (avg 0 ω) '' Q 1)
    let R := fun i ω (u : Fin (K i) × E → ℝ) =>
      ∑ t ∈ range T, ∑ h, ∑ e, (q i ω t (h,e) - u (h,e))*v false i ω t (h,e)
    let Reg := fun i ω => sSup ((R i ω) '' Q i)
    let full := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • plans i t.val (hist t.val ω)
    let pay := fun (x : D false → ℝ) (y : D true → ℝ) =>
      ∑ z : Z, chance z * x (act false z.val) * y (act true z.val) * reward z
    let riskGap := fun ω => sSup ((fun x => pay x (full true ω)) '' U false) -
      sInf (pay (full false ω) '' U true)
    ((∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + inc i ω t e) ∧
    (∀ i ω t, t ≤ T → ∀ x ∈ Q i, F i ω t (q i ω t) ≤ F i ω t x)) ∧
    (∀ i ω, V i ω (0 : Fin 1) ≤ Kterm + 1) ∧
    (∑ ω, w ω = 1) ∧
    (∀ i ω, avg i ω ∈ Q i) ∧
    (∀ ω, (T:ℝ) * gap ω = ∑ i, Reg i ω) ∧
    (Kterm = 0 → ∀ u ∈ Q 0, ∀ v ∈ Q 1,
      sSup ((fun x => J x v) '' Q 0) - sInf (J u '' Q 1) = 0) ∧
    (∃ bad : Fin 2 → Ω → Bool,
      (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ ∧
      (∀ i ω, bad i ω = false →
        Reg i ω ≤ 48 * I * √((T:ℝ)*V i ω (0 : Fin 1))) ∧
      ∀ ε : ℝ, 0 < ε → 0 < Kterm → 8 * (48*I)^2 * Kterm / ε^2 ≤ T →
        (∑ ω, if ε < gap ω then w ω else 0) ≤ δ) ∧
    (∀ i ω, full i ω ∈ U i) ∧
    (∀ ε : ℝ, 0 < ε → 0 < Kterm → 8 * (48*I)^2 * Kterm / ε^2 ≤ T →
      (∑ ω, if ε < riskGap ω then w ω else 0) ≤ δ) ∧
    (Kterm = 0 → ∀ u ∈ U false, ∀ v ∈ U true,
      sSup ((fun x => pay x v) '' U false) - sInf (pay u '' U true) = 0) := fun {Names} => strengthened (terminalRun (Names := Names))

  obtain ⟨select,run⟩ := terminalFull (Names := ℕ × ℕ)
  intro candidate ht hp T Kterm hT hk cap budget
  subst pool
  let K := fun _ : Fin 2 => (1:ℕ)
  let active : (i : Fin 2) → Fin (K i) → Fin H :=
    fun _ _ => ⟨H-1,Nat.sub_lt hH Nat.one_pos⟩
  let I := log (16 * ((1:ℕ):ℝ) * ((T:ℝ)+1)^4 / δ)
  refine ⟨hT,K,active,I,1,1,select,?_⟩
  intro N nodes up X D inst own obs act par dep hmenu hdep hpar hprev hlegal hrec cost hloss
    complement name hinj leaf₀ stg menu base U A mark ok valid existence Z Tape Past past χ prob reward pay gap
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
  have hcap (i) : ((nodes H).image (act i)).card ≤ Kterm+1 := by
    have width := cap _ (ok L rule mass) i
    have inj : Function.Injective (fun e => mark i (some e)) := by
      intro x y heq
      have hh := congrFun heq i
      simpa only [mark,Function.update_self,Option.some.injEq] using hh
    simpa only [Bool.false_eq_true,if_false,Finset.card_image_of_injective _ inj,
      A,Nat.sub_add_cancel hH] using width
  have fixed (i) (j : Fin H) (hj : j.val+1 < H) :
      ∃ cst, ∀ x ∈ nodes (j.val+1), cost i x = cst := by
    by_cases nonempty : (nodes (j.val+1)).Nonempty
    · obtain ⟨z,hz⟩ := nonempty
      refine ⟨cost i z,?_⟩
      intro x hx
      have eq := stg ht j.val j.isLt hj x hx z hz
      cases i
      · rw [complement,complement,eq]
      · exact eq
    · exact ⟨0,fun x hx => (nonempty ⟨x,hx⟩).elim⟩
  refine ⟨L,rule,?_⟩
  intro code path₀ pick loss menus C draw₀ E₀ form outerwt avg follows c
  let cgap := fun (c : C) => gap c.val
  obtain ⟨ix,terminal,ilog,plans,fits,_,n,start,record,⟨update,_⟩,_,_,_,_,_,_,avgOK,accuracy,_⟩ :=
    run T H hH hT δ hδ hd1 nodes up X D own obs act par dep hmenu hdep hpar hprev hlegal hrec
      c.val c.property.1 c.property.2.1 c.property.2.2 cost hloss complement fixed (fun _ => Kterm+1)
      hcap name hinj leaf₀
  let E := ∀ i, Option (D i)
  let project := fun (i : Fin 2) (u : D (i==1) → ℝ) (e : Fin (K i) × E) =>
    (e.2 (i==1)).elim (1:ℝ) u
  let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else leaf₀
  let P := fun t (σ : Past) (y : Z) =>
    χ c.val H y.val * (ix 0 y).elim (1:ℝ) (project 0 (plans false t σ)) *
      (ix 1 y).elim (1:ℝ) (project 1 (plans true t σ))
  let wt := fun (x : Tape) => ∏ t ∈ range T, P t (past t x) (draw t x)
  have weightsEq : wt = outerwt c plans := by
    funext x
    unfold wt outerwt
    rw [← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun t _ => ?_
    unfold P
    rw [show draw t.val x = x t by simp [draw,t.isLt]]
    have left : (ix 0 (x t)).elim (1:ℝ) (project 0 (plans false t.val (past t.val x))) =
        plans false t.val (past t.val x) (act false (x t).val) :=
      terminal 0 _ (fits false t.val t.isLt.le _) _
    have right : (ix 1 (x t)).elim (1:ℝ) (project 1 (plans true t.val (past t.val x))) =
        plans true t.val (past t.val x) (act true (x t).val) :=
      terminal 1 _ (fits true t.val t.isLt.le _) _
    rw [left,right]
  have acc : ∀ ε : ℝ, 0 < ε → 0 < Kterm → 8 * (48*I)^2 * Kterm / ε^2 ≤ T →
      (∑ ω : {x : Tape // 0 < wt x},
        if ε < cgap c (∑ t : Fin T, (T:ℝ)⁻¹ • plans false t.val (past t.val ω.val))
                      (∑ t : Fin T, (T:ℝ)⁻¹ • plans true t.val (past t.val ω.val))
        then wt ω.val else 0) ≤ δ := by
    simp only [Nat.add_sub_cancel, max_self] at accuracy
    exact accuracy
  refine ⟨plans,fun i t ht => fits i t ht.le,?_⟩
  change (∀ x, 0 < outerwt c plans x → _) ∧ (∀ i x, 0 < outerwt c plans x → _) ∧
    (∑ ω : {x : Tape // 0 < outerwt c plans x},
      if ε < cgap c (∑ t : Fin T, (T:ℝ)⁻¹ • plans false t.val (past t.val ω.val))
                    (∑ t : Fin T, (T:ℝ)⁻¹ • plans true t.val (past t.val ω.val))
      then outerwt c plans ω.val else 0) ≤ δ
  rw [← weightsEq]
  refine ⟨?_,fun i x hx => avgOK i ⟨x,hx⟩,acc ε he hk ?_⟩
  · intro x hx i
    let ω : {x : Tape // 0 < wt x} := ⟨x,hx⟩
    refine ⟨n i ω,start i ω,update i ω,?_⟩
    intro t h
    have parts := record i ω t h
    have dec : (fun a b : ℕ × ℕ => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (ℕ × ℕ)) := Subsingleton.elim _ _
    rw [dec] at parts
    exact ⟨parts.1,parts.2.1⟩
  · simpa only [I,Nat.cast_one,mul_one] using budget

end AdaptiveFTRL.Foundations.TerminalCandidate
