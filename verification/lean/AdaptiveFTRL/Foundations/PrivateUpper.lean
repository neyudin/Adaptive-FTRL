import Mathlib

namespace AdaptiveFTRL.Foundations.PrivateUpper
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000
open Finset Real MeasureTheory
open scoped Classical Real

/- Private implementation of adaptive FTRL. The rule takes only own
   observations and a query along a named path. It is fixed before the
   tree is specified. The action law is defined on inconsistent and
   unsupported histories as well. On every supported play, the chosen
   probabilities agree with those of the realization plans and the final
   answer is their average. The external seed is a point mass. -/
theorem result (pair : ∀ (T R K : ℕ) (_hR : R ≤ T) (I m κ : ℝ)
    (select : Set (Option (ℕ × ℕ) × Finset (ℕ × ℕ)) → (((ℕ × ℕ) → ℝ) → ℝ) → ((ℕ × ℕ) → ℝ))
    (given : ℕ → Set (Option (ℕ × ℕ) × Finset (ℕ × ℕ)))
    (named : ℕ → Fin K → Option (ℕ × ℕ))
    (loss : ℕ → Fin K → ℝ)
    (path : ℕ → Option (Finset (ℕ × ℕ) × (ℕ × ℕ))),
    let P := fun ans : ℝ =>
      ∃ (D X E : Type) (_fd : Fintype D) (_fe : Fintype E) (_de : DecidableEq E)
        (own : D → X) (par : X → Option D) (dep : X → ℕ)
        (name : D → ℕ × ℕ) (tag : Option D → E) (key : E → Option D)
        (recSet : ℕ → Set X) (label : ℕ → Fin K → Option D) (z : ℕ → Fin K → ℝ)
        (plans : ℕ → D → ℝ) (n : ℕ → Fin K × E → ℝ) (e : D),
      let menu := fun x => univ.filter (fun d => own d = x)
      let base := fun (p : D → ℝ) x => (par x).elim (1:ℝ) p
      let form := fun x => ((par x).map name,(menu x).image name)
      let info := fun t => form '' (recSet t)
      let a := fun t h => tag (label t h)
      let q := fun t (d : Fin K × E) => (key d.2).elim (1:ℝ) (plans t)
      let shift : ℝ := m / (3*m+2*T)
      let k := fun h t => ((range t).image fun s => a s h).card
      let scale := fun h t => √((1+(k h t:ℝ))/T)
      let b := fun h t => 4*I + κ / scale h t
      let g := fun t (d : Fin K × E) => b d.1 t / (m + n t d)
      let inc := fun t (d : Fin K × E) =>
        if a t d.1 = d.2 then 1/(q t d + g t d) else 0
      let est := fun t (d : Fin K × E) =>
        if d.2 = a t d.1 then z t d.1/(q t d + g t d) else 0
      let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
      let weight := fun t (d : Fin K × E) =>
        scale d.1 t * ((if 0 < n t d then m else 0) + n t d)
      let sparse := fun t (x : (ℕ × ℕ) → ℝ) => ∑ s ∈ range t, ∑ d : Fin K × E
          with ∃ j < s+1, a j d.1 = d.2,
        let y := (key d.2).elim (1:ℝ) (fun u => x (name u))
        y * est s d + (weight (s+1) d-weight s d)*B y (q s d)
      let ancestors := Nat.rec (motive := fun _ => D → Option D)
        (fun d => some d) (fun _ prev d => (prev d).bind (fun j => par (own j)))
      let query := fun d t => (ancestors t d).map
        (fun j => ((menu (own j)).image name,name j))
      let avg := if R = 0 then plans 0 else ∑ j : Fin R, (R:ℝ)⁻¹ • plans j.val
      let play := fun (v : D → ℝ) d =>
        if base v (own d) = 0 then 1 / ((menu (own d)).card:ℝ) else v d / base v (own d)
      (∀ x u, par x = some u → dep (own u) < dep x) ∧
      Function.Injective name ∧ (∀ d, key (tag d) = d) ∧
      (∀ t, t ≤ R → ∀ x ∈ recSet t, ∀ d, par x = some d → own d ∈ recSet t) ∧
      (∀ t, t ≤ R → ∀ s < t, ∀ h d, label s h = some d → own d ∈ recSet t) ∧
      (∀ d, n 0 d = 0) ∧
      (∀ t, t < R → ∀ d, n (t+1) d = n t d + inc t d) ∧
      (∀ t, t ≤ R →
        let v := select (info t) (sparse t)
        (∀ d, own d ∈ recSet t → plans t d = v (name d)) ∧
        (∀ d, own d ∉ recSet t →
          plans t d = base (plans t) (own d) / (menu (own d)).card)) ∧
      (∀ t ≤ R, info t = given t) ∧
      (∀ s < R, ∀ h, (label s h).map name = named s h) ∧
      (∀ s < R, ∀ h, z s h = loss s h) ∧
      query e = path ∧ ans = play (if R < T then plans R else avg) e
    ∀ x y, P x → P y → x = y)
    (extend : ∀ {R : Type} (H : ℕ)
    (P : R → (ℕ → Option (Finset (ℕ × ℕ) × (ℕ × ℕ))) → ℝ → Prop)
    (_single : ∀ r p x y, P r p x → P r p y → x = y),
    let Name := ℕ × ℕ
    let Path := ℕ → Option (Finset Name × Name)
    ∃ move mass : R → Path → ℝ,
      ∀ {D X : Type} [Fintype D] (own : D → X) (par : X → Option D) (dep : X → ℕ)
      (name : D → Name)
      (_hmenu : ∀ x, ∃ e, own e = x) (_hdep : ∀ x, dep x < H)
      (_hpar : ∀ x e, par x = some e → dep (own e) < dep x)
      (_hinj : Function.Injective name) (r : R),
      let menu := fun x => univ.filter (fun e => own e = x)
      let base := fun (u : D → ℝ) x => (par x).elim (1:ℝ) u
      let U := {u : D → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu x, u e) = base u x}
      let ancestors := Nat.rec (motive := fun _ => D → Option D)
        (fun e => some e) (fun _ prev e => (prev e).bind (fun a => par (own a)))
      let query := fun e n => (ancestors n e).map
        (fun a => ((menu (own a)).image name,name a))
      let play := fun (u : D → ℝ) e =>
        if base u (own e) = 0 then 1 / ((menu (own e)).card:ℝ) else u e / base u (own e)
      (∀ e, 0 ≤ move r (query e)) ∧
      (∀ x, ∑ e ∈ menu x, move r (query e) = 1) ∧
      (fun e => mass r (query e)) ∈ U ∧
      ∀ u ∈ U, (∀ e, P r (query e) (play u e)) →
        ∀ e, move r (query e) = play u e ∧ mass r (query e) = u e)
    (riskBound : ∀ (H : ℕ) (_hH : 0 < H) {N : Type} (nodes : ℕ → Finset N) (up : N → N)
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
    (c : N → ℝ) (_hc : ∀ z, 0 ≤ c z) (_init : ∑ z ∈ nodes 0, c z = 1)
    (_kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
    (_leaf₀ : ↥(nodes H)) (T : ℕ) (ε δ : ℝ)
    (gap : (D false → ℝ) → (D true → ℝ) → ℝ),
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
    let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
    let Z := ↥(nodes H)
    let Tape := Fin T → Z
    let Past := Fin T → Option Z
    let past := fun (t : ℕ) (x : Tape) (j : Fin T) => if j.val < t then some (x j) else none
    let χ := Nat.rec (motive := fun _ => N → ℝ) c
      (fun _ prev z => prev (up z) * c z)
    let prob := fun (x : D false → ℝ) (y : D true → ℝ) (z : Z) =>
      χ H z.val * x (act false z.val) * y (act true z.val)
    ∀ p : ∀ i, ℕ → Past → D i → ℝ,
    (∀ i t, t < T → ∀ σ, p i t σ ∈ U i) →
    let avg := fun i (x : Tape) => ∑ t : Fin T, (T:ℝ)⁻¹ • p i t.val (past t.val x)
    let wt := fun x : Tape => ∏ t : Fin T,
      prob (p false t.val (past t.val x)) (p true t.val (past t.val x)) (x t)
    (∑ ω : {x : Tape // 0 < wt x},
      if ε < gap (avg false ω.val) (avg true ω.val) then wt ω.val else 0) ≤ δ →
    ∀ (strategy : ℕ → Past → ∀ i, D i → ℝ) (ans : ∀ i, Tape → D i → ℝ),
    (∀ t σ i e, 0 ≤ strategy t σ i e) →
    (∀ t σ i a, ∑ e ∈ menu i a, strategy t σ i e = 1) →
    let play := fun i (u : D i → ℝ) e =>
      if base i u (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ) else u e / base i u (own i e)
    (∀ x, 0 < wt x → ∀ t < T, ∀ i e, strategy t (past t x) i e = play i (p i t (past t x)) e) →
    (∀ i x, 0 < wt x → ans i x = avg i x) →
    let pathProb := fun (β : ∀ i, D i → ℝ) (z : Z) =>
      c ((up^[H]) z.val) * ∏ j ∈ range H,
        let y := (up^[H-(j+1)]) z.val
        β false (act false y) * β true (act true y) * c y
    let weight := fun x : Tape => ∏ t : Fin T, pathProb (strategy t.val (past t.val x)) (x t)
    (∑ x, if ε < gap (ans false x) (ans true x) then weight x else 0) ≤ δ)
    (H : ℕ) (hH : 0 < H) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop) (ε δ : ℝ) :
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
    let Name := ℕ × ℕ
    let Path := ℕ → Option (Finset Name × Name)
    let Obs := Fin H → Finset Name × Name × ℝ
    let localOK := fun T : ℕ =>
      ∃ (S : Type) (_ms : MeasurableSpace S) (μ : Measure S)
        (move : Bool → S → ℕ → (Fin T → Option Obs) → Path → ℝ)
        (answer : Bool → S → (Fin T → Obs) → Path → ℝ),
      IsProbabilityMeasure μ ∧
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
      (_leaf₀ : ↥(nodes H)),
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
      let record := fun i (z : Z) (j : Fin H) =>
        let y := (up^[H-(j.val+1)]) z.val
        let e := act i y
        ((menu i (own i e)).image (name i), name i e, cost i y)
      let ancestors := fun i => Nat.rec (motive := fun _ => D i → Option (D i))
        (fun e => some e) (fun _ prev e => (prev e).bind (fun a => par i (own i a)))
      let query := fun i e n => (ancestors i n e).map
        (fun a => ((menu i (own i a)).image (name i),name i a))
      let strategy := fun s t (σ : Past) i (e : D i) =>
        move i s t (fun j => (σ j).map (record i)) (query i e)
      let ans := fun i s (x : Tape) (e : D i) => answer i s (fun j => record i (x j)) (query i e)
      (∀ s t σ i e, 0 ≤ strategy s t σ i e) ∧
      (∀ s t σ i a, ∑ e ∈ menu i a, strategy s t σ i e = 1) ∧
      (∀ i s x, ans i s x ∈ U i) ∧
      ∀ c, valid c →
        let pathProb := fun (β : ∀ i, D i → ℝ) (z : Z) =>
          c ((up^[H]) z.val) * ∏ j ∈ range H,
            let y := (up^[H-(j+1)]) z.val
            β false (act false y) * β true (act true y) * c y
        let wt := fun s (x : Tape) => ∏ t : Fin T, pathProb (strategy s t.val (past t.val x)) (x t)
        let risk := fun s => ∑ x, if ε < gap c (ans false s x) (ans true s x) then wt s x else 0
        Integrable risk μ ∧ (∫ s, risk s ∂μ) ≤ δ
    ∀ T, candidate T → localOK T := by
  have decode {N X D : Type} [Fintype D]
      (H K R : ℕ) (nodes : ℕ → Finset N) (up : N → N)
      (own : D → X) (obs : N → X) (act : N → D) (par : X → Option D)
      (cost : N → ℝ) (name : D → (ℕ × ℕ)) (inj : Function.Injective name)
      (hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
      (hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), own (act z) = obs (up z))
      (hrec : ∀ t < H, ∀ z ∈ nodes t, par (obs z) = if t=0 then none else some (act z))
      (L : D → Option D) (pool : Bool) (active : Fin K → Fin H)
      (draw : ℕ → ↥(nodes H)) (data : ℕ → Fin H → Finset (ℕ × ℕ) × (ℕ × ℕ) × ℝ) :
      let menu := fun x => univ.filter (fun e => own e = x)
      let form := fun x => ((par x).map name,(menu x).image name)
      let path := fun s (j : Fin H) => (up^[H-(j.val+1)]) (draw s).val
      let a := fun s j => act (path s j)
      let recSet := fun t => {x | ∃ s < t, ∃ j : Fin H, x = own (a s j)}
      let key := fun e => if pool then L e else some e
      let label := fun s h => key (a s (active h))
      let previous := fun s (j : Fin H) =>
        if j.val=0 then none else some (data s ⟨j.val-1, by omega⟩).2.1
      let last := fun s => Nat.rec (motive := fun _ => Option (ℕ × ℕ)) none
        (fun j old => if hj : j < H then
          if 2 ≤ (data s ⟨j,hj⟩).1.card then some (data s ⟨j,hj⟩).2.1 else old
          else old)
      (∀ e, L e = if 2 ≤ (menu (own e)).card then some e else (par (own e)).bind L) →
      (∀ s < R, ∀ j, data s j = ((menu (own (a s j))).image name, name (a s j), cost (path s j))) →
      (∀ t ≤ R, ∀ x ∈ recSet t, ∀ e, par x = some e → own e ∈ recSet t) ∧
      (∀ t ≤ R, ∀ s < t, ∀ h e, label s h = some e → own e ∈ recSet t) ∧
      (∀ t ≤ R, form '' recSet t = {p | ∃ s < t, ∃ j : Fin H, p = (previous s j,(data s j).1)}) ∧
      (∀ s < R, ∀ h, (label s h).map name =
        if pool then last s ((active h).val+1) else some (data s (active h)).2.1) ∧
      (∀ s < R, ∀ h, cost (path s (active h)) = (data s (active h)).2.2) := by
    intro menu form path a recSet key label previous last rules records
    have ancestor (t : ℕ) (k : ℕ) (hk : t ≤ k) (le : k ≤ H) (w) (hw : w ∈ nodes k) :
        (up^[k-t]) w ∈ nodes t := by
      induction k, hk using Nat.le_induction generalizing w with
      | base => simpa using hw
      | succ k hk ih =>
        rw [show k+1-t=(k-t)+1 by omega,Function.iterate_succ_apply]
        exact ih (by omega) _ (hprev k le w hw)
    have parent (s) (j : Fin H) :
        par (own (a s j)) = if j.val=0 then none else some (a s ⟨j.val-1,by omega⟩) := by
      have hz := ancestor (j.val+1) H j.isLt le_rfl _ (draw s).property
      unfold a path
      rw [hlegal _ j.isLt _ hz,hrec _ j.isLt _ (hprev _ j.isLt _ hz)]
      split
      · rfl
      · change some (act (up _)) = some (act ((up^[H-(j.val-1+1)]) (draw s).val))
        rw [show H-(j.val-1+1) = H-(j.val+1)+1 by omega, Function.iterate_succ_apply']
    have stored (s) (j : Fin H) (e) (he : L (a s j) = some e) :
        ∃ k : Fin H, e = a s k := by
      obtain ⟨j,hj⟩ := j
      induction j with
      | zero =>
        rw [rules,parent] at he
        split at he
        · exact ⟨⟨0,hj⟩,(Option.some.inj he).symm⟩
        · simp at he
      | succ j ih =>
        rw [rules,parent] at he
        split at he
        · exact ⟨⟨j+1,hj⟩,(Option.some.inj he).symm⟩
        · exact ih (by omega) (by simpa using he)
    have translate (s) (hs : s < R) (j : Fin H) :
        form (own (a s j)) = (previous s j,(data s j).1) := by
      unfold form previous
      rw [parent,records s hs]
      split <;> simp [records s hs]
    have coded (s) (hs : s < R) (j : Fin H) :
        (L (a s j)).map name = last s (j.val+1) := by
      have step (k : ℕ) (hk : k < H) : last s (k+1) =
          if 2 ≤ (menu (own (a s ⟨k,hk⟩))).card then some (name (a s ⟨k,hk⟩))
          else last s k := by
        change (if hj : k < H then
          if 2 ≤ (data s ⟨k,hj⟩).1.card then some (data s ⟨k,hj⟩).2.1
          else last s k else last s k) = _
        rw [dif_pos hk,records s hs]
        simp only [Finset.card_image_of_injective _ inj]
      obtain ⟨j,hj⟩ := j
      change _ = last s (j+1)
      induction j with
      | zero =>
        rw [rules,parent,step 0 hj]
        split <;> rfl
      | succ j ih =>
        rw [rules,parent,step (j+1) hj]
        split
        · rfl
        · exact (by simpa using ih (by omega))
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro t _ x hx e he
      obtain ⟨s,hs,j,rfl⟩ := hx
      rw [parent] at he
      split at he
      · contradiction
      · exact ⟨s,hs,⟨j.val-1,by omega⟩,congrArg own (Option.some.inj he).symm⟩
    · intro t _ s hs h e he
      unfold label key at he
      split at he
      · obtain ⟨j,rfl⟩ := stored _ _ _ he
        exact ⟨s,hs,j,rfl⟩
      · exact ⟨s,hs,active h,congrArg own (Option.some.inj he).symm⟩
    · intro t ht
      ext p
      constructor
      · rintro ⟨x,⟨s,hs,j,rfl⟩,rfl⟩
        exact ⟨s,hs,j,translate s (hs.trans_le ht) j⟩
      · rintro ⟨s,hs,j,rfl⟩
        exact ⟨_,⟨s,hs,j,rfl⟩,translate s (hs.trans_le ht) j⟩
    · intro s hs h
      cases pool
      · simp [label,key,records s hs]
      · exact coded s hs (active h)
    · intro s hs h
      rw [records s hs]
  intro candidate Name Path Obs localOK T available
  obtain ⟨hT,K,active,I,m,κ,select,universal⟩ := available
  let Request := Fin 2 × ℕ × (Fin T → Option Obs)
  let data := fun (r : Request) (s : ℕ) =>
    if h : s < T then (r.2.2 ⟨s,h⟩).getD (fun _ => (∅,(0,0),0)) else fun _ => (∅,(0,0),0)
  let previous := fun r s (j : Fin H) =>
    if j.val=0 then none else some (data r s ⟨j.val-1, by omega⟩).2.1
  let last := fun r s => Nat.rec (motive := fun _ => Option Name) none
    (fun j old => if hj : j < H then
      if 2 ≤ (data r s ⟨j,hj⟩).1.card then some (data r s ⟨j,hj⟩).2.1 else old
      else old)
  let given := fun r t => {p | ∃ s < t, ∃ j : Fin H, p = (previous r s j,(data r s j).1)}
  let named := fun (r : Request) s (h : Fin (K r.1)) =>
    if pool then last r s ((active r.1 h).val+1) else some (data r s (active r.1 h)).2.1
  let losses := fun (r : Request) s (h : Fin (K r.1)) => (data r s (active r.1 h)).2.2
  let reply := fun (R K : ℕ) (given : ℕ → Set (Option Name × Finset Name))
      (named : ℕ → Fin K → Option Name) (loss : ℕ → Fin K → ℝ)
      (path : Path) (ans : ℝ) =>
      ∃ (D X E : Type) (_fd : Fintype D) (_fe : Fintype E) (_de : DecidableEq E)
        (own : D → X) (par : X → Option D) (dep : X → ℕ)
        (name : D → ℕ × ℕ) (tag : Option D → E) (key : E → Option D)
        (recSet : ℕ → Set X) (label : ℕ → Fin K → Option D) (z : ℕ → Fin K → ℝ)
        (plans : ℕ → D → ℝ) (n : ℕ → Fin K × E → ℝ) (e : D),
      let menu := fun x => univ.filter (fun d => own d = x)
      let base := fun (p : D → ℝ) x => (par x).elim (1:ℝ) p
      let form := fun x => ((par x).map name,(menu x).image name)
      let info := fun t => form '' (recSet t)
      let a := fun t h => tag (label t h)
      let q := fun t (d : Fin K × E) => (key d.2).elim (1:ℝ) (plans t)
      let shift : ℝ := m / (3*m+2*T)
      let k := fun h t => ((range t).image fun s => a s h).card
      let scale := fun h t => √((1+(k h t:ℝ))/T)
      let b := fun h t => 4*I + κ / scale h t
      let g := fun t (d : Fin K × E) => b d.1 t / (m + n t d)
      let inc := fun t (d : Fin K × E) =>
        if a t d.1 = d.2 then 1/(q t d + g t d) else 0
      let est := fun t (d : Fin K × E) =>
        if d.2 = a t d.1 then z t d.1/(q t d + g t d) else 0
      let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
      let weight := fun t (d : Fin K × E) =>
        scale d.1 t * ((if 0 < n t d then m else 0) + n t d)
      let sparse := fun t (x : (ℕ × ℕ) → ℝ) => ∑ s ∈ range t, ∑ d : Fin K × E
          with ∃ j < s+1, a j d.1 = d.2,
        let y := (key d.2).elim (1:ℝ) (fun u => x (name u))
        y * est s d + (weight (s+1) d-weight s d)*B y (q s d)
      let ancestors := Nat.rec (motive := fun _ => D → Option D)
        (fun d => some d) (fun _ prev d => (prev d).bind (fun j => par (own j)))
      let query := fun d t => (ancestors t d).map
        (fun j => ((menu (own j)).image name,name j))
      let avg := if R = 0 then plans 0 else ∑ j : Fin R, (R:ℝ)⁻¹ • plans j.val
      let play := fun (v : D → ℝ) d =>
        if base v (own d) = 0 then 1 / ((menu (own d)).card:ℝ) else v d / base v (own d)
      (∀ x u, par x = some u → dep (own u) < dep x) ∧
      Function.Injective name ∧ (∀ d, key (tag d) = d) ∧
      (∀ t, t ≤ R → ∀ x ∈ recSet t, ∀ d, par x = some d → own d ∈ recSet t) ∧
      (∀ t, t ≤ R → ∀ s < t, ∀ h d, label s h = some d → own d ∈ recSet t) ∧
      (∀ d, n 0 d = 0) ∧
      (∀ t, t < R → ∀ d, n (t+1) d = n t d + inc t d) ∧
      (∀ t, t ≤ R →
        let v := select (info t) (sparse t)
        (∀ d, own d ∈ recSet t → plans t d = v (name d)) ∧
        (∀ d, own d ∉ recSet t →
          plans t d = base (plans t) (own d) / (menu (own d)).card)) ∧
      (∀ t ≤ R, info t = given t) ∧
      (∀ s < R, ∀ h, (label s h).map name = named s h) ∧
      (∀ s < R, ∀ h, z s h = loss s h) ∧
      query e = path ∧ ans = play (if R < T then plans R else avg) e
  let P := fun (r : Request) (q : Path) (v : ℝ) =>
    r.2.1 ≤ T ∧ reply r.2.1 (K r.1) (given r) (named r) (losses r) q v
  have single : ∀ r q x y, P r q x → P r q y → x = y := by
    intro r q x y hx hy
    exact pair T r.2.1 (K r.1) hx.1 I m κ select (given r) (named r) (losses r) q x y hx.2 hy.2
  obtain ⟨move,mass,guarantee⟩ := extend H P single
  let idx := fun b : Bool => if b then (1:Fin 2) else 0
  have back (i : Fin 2) : idx (i==1) = i := by fin_cases i <;> rfl
  refine ⟨Unit,inferInstance,Measure.dirac (),fun i _ t σ => move (idx i,t,σ),
    fun i _ x => mass (idx i,T,fun j => some (x j)),inferInstance,?_⟩
  intro N nodes up X D ft own obs act par dep hmenu hdep hpar hprev hlegal hrec cost hloss
    complement name hinj leaf₀ timed menu base U A mark sizes valid hasKernel Z Tape Past past
    χ prob reward pay gap record ancestors query strategy ans
  let ctrl := fun i => guarantee (own i) (par i) (dep i) (name i) (hmenu i) (hdep i) (hpar i) (hinj i)
  have nn (t : ℕ) (σ : Past) (i : Bool) (e : D i) : 0 ≤ strategy () t σ i e :=
    (ctrl i (idx i,t,fun j => (σ j).map (record i))).1 e
  have total (t : ℕ) (σ : Past) (i : Bool) (a : X i) : ∑ e ∈ menu i a, strategy () t σ i e = 1 :=
    (ctrl i (idx i,t,fun j => (σ j).map (record i))).2.1 a
  refine ⟨fun _ => nn,fun _ => total,
    fun i _ x => (ctrl i (idx i,T,fun j => some (record i (x j)))).2.2.1,?_⟩
  intro c hc pathProb w risk
  obtain ⟨L,lab,run⟩ := universal nodes up X D own obs act par dep hmenu hdep hpar hprev hlegal hrec
    cost hloss complement name hinj leaf₀ timed sizes hasKernel
  obtain ⟨p,feas,rules,averages,accuracy⟩ := run ⟨c,hc⟩
  let avg := fun i (x : Tape) => ∑ t : Fin T, (T:ℝ)⁻¹ • p i t.val (past t.val x)
  let wt := fun x : Tape => ∏ t : Fin T,
    prob c (p false t.val (past t.val x)) (p true t.val (past t.val x)) (x t)
  let play := fun i (u : D i → ℝ) e =>
    if base i u (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ) else u e / base i u (own i e)
  let chosen := fun i (x : Tape) R => if R < T then p i R (past R x) else avg i x
  let request := fun i (x : Tape) R => (idx i,R,fun j => (past R x j).map (record i))
  have witness (x : Tape) (hx : 0 < wt x) (R : ℕ) (hr : R ≤ T) (i : Fin 2)
      (e : D (i==1)) : P (request (i==1) x R) (query (i==1) e) (play (i==1) (chosen (i==1) x R) e) := by
    let j := i==1
    let r : Request := (i,R,fun l => (past R x l).map (record j))
    have req : request j x R = r := by unfold request r j; rw [back]
    rw [req]
    let draw := fun t => if h : t < T then x ⟨t,h⟩ else leaf₀
    have readOK (s) (hs : s < R) (l : Fin H) : data r s l = record j (draw s) l := by
      have st := hs.trans_le hr
      simp only [data,r,dif_pos st,past,hs,ite_true,Option.map_some,Option.getD_some,draw]
    obtain ⟨closed,seen,forms,labels,values⟩ :=
      decode H (K i) R nodes up (own j) (obs j) (act j) (par j) (cost j) (name j) (hinj j) hprev
        (fun t ht y hy => hlegal t ht y hy j) (fun t ht y hy => hrec t ht y hy j)
        (L j) pool (active i) draw (data r) (lab j) readOK
    obtain ⟨n,start,step,update⟩ := rules x hx i
    let E := ∀ b, Option (D b)
    let key := fun a => if pool then L j a else some a
    let recSet := fun t => {u | ∃ s < t, ∃ l : Fin H, u = own j (act j ((up^[H-(l.val+1)]) (draw s).val))}
    let path := fun s h => (up^[H-((active i h).val+1)]) (draw s).val
    let plans := fun t => p j t (past t x)
    refine ⟨hr,D j,X j,E,inferInstance,inferInstance,inferInstance,own j,par j,dep j,name j,mark j,
      (fun a => a j),recSet,(fun s h => key (act j (path s h))),(fun s h => cost j (path s h)),
      plans,n,e,hpar j,hinj j,?_,closed,seen,start,fun t ht => step t (ht.trans_le hr),
      fun t ht => update t (ht.trans hr),forms,labels,values,rfl,?_⟩
    · intro a
      simp [mark]
    · change play j (chosen j x R) e =
        play j (if R < T then plans R else
          if R = 0 then plans 0 else ∑ t : Fin R, (R:ℝ)⁻¹ • plans t.val) e
      by_cases lt : R < T
      · rw [if_pos lt]
        simp only [chosen,lt,ite_true,plans]
      · have eq : R = T := by omega
        subst R
        simp only [chosen,lt_self_iff_false,ite_false,Nat.ne_of_gt hT,avg,plans]
  have agree (x : Tape) (hx : 0 < wt x) (R : ℕ) (hr : R ≤ T) (i : Bool) :
      ∀ e, move (request i x R) (query i e) = play i (chosen i x R) e ∧
        mass (request i x R) (query i e) = chosen i x R e := by
    have mem : chosen i x R ∈ U i := by
      unfold chosen
      split
      · exact feas i _ ‹R < T› _
      · exact averages i x hx
    apply (ctrl i (request i x R)).2.2.2 _ mem
    cases i
    · exact witness x hx R hr 0
    · exact witness x hx R hr 1
  have bound : risk () ≤ δ := by
    apply riskBound H hH nodes up X D own obs act par dep hmenu hdep hpar hprev hlegal hrec
      c hc.1 hc.2.1 hc.2.2 leaf₀ T ε δ (gap c) p feas accuracy (strategy ()) (fun i => ans i ()) nn total
    · intro x hx t ht i e
      have a := (agree x hx t ht.le i e).1
      rw [show chosen i x t = p i t (past t x) from if_pos ht] at a
      exact a
    · intro i x hx
      funext e
      have a := (agree x hx T le_rfl i e).2
      have lastReq : request i x T = (idx i,T,fun j => some (record i (x j))) := by
        unfold request past
        simp only [Fin.isLt,ite_true,Option.map_some]
      rw [lastReq,show chosen i x T = avg i x from if_neg (lt_irrefl _)] at a
      exact a
  have eq : risk = fun _ => risk () := by funext s; cases s; rfl
  rw [eq]
  refine ⟨integrable_const _,?_⟩
  rw [integral_const,probReal_univ,one_smul]
  exact bound

end AdaptiveFTRL.Foundations.PrivateUpper
