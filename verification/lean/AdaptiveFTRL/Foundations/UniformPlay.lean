import Mathlib

namespace AdaptiveFTRL.Foundations.UniformPlay
set_option autoImplicit false
set_option maxHeartbeats 173000000
set_option maxRecDepth 44000
open Finset Real Filter Topology
open scoped Classical

/- One choice rule on observed names, fixed before the game.
   Part 1: the private updates and simultaneous statistical guarantees for any
   valid set of retained stages and either ordinary or pooled labels.
   Part 2: the full-plan Nash gap for public profiles or public total caps.
   Part 3: the explicit budget with a virtual count and confidence parameter.
   Part 4: the player-wise regret at every positive episode budget.
   The four uses of the same rule share the same finite history model.
   Stage indices in the proof start from zero. -/
theorem result {Names : Type} : let Xplan := Names → ℝ
    let visible := fun (B : Set (Option Names × Finset Names)) =>
      {x : Xplan | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2,x e) = b.1.elim (1:ℝ) x}
    ∃ select : Set (Option Names × Finset Names) → (Xplan → ℝ) → Xplan,
    (∀ {N : Type} (T H : ℕ) (_hH : 0 < H) (_hT : 0 < T) (δ m κ : ℝ) (_hd : 0 < δ) (_hd1 : δ < 1) (_hm : 1 ≤ m) (nodes : ℕ → Finset N) (up : N → N)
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
    (cost : Bool → N → ℝ) (_hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
    (K : Fin 2 → ℕ) (active : (i : Fin 2) → Fin (K i) → Fin H)
    (_complement : ∀ x, cost false x = 1 - cost true x) (_inj : ∀ i, Function.Injective (active i))
    (name : ∀ i, D i → Names) (_hn : ∀ i, Function.Injective (name i))
    (leaf₀ : ↥(nodes H)),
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
      (
      (∀ i, (∃ h, (active i h).val+1 = H) ∨
        skip (i==1) (H-1)) →
      (∀ i (j : Fin H), (∀ h, active i h ≠ j) →
        (∃ cst, ∀ x ∈ nodes (j.val+1), cost (i==1) x = cst) ∨
        skip (i==1) j.val) →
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
    let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
    let L := log (4+2*(T:ℝ)/m)
    m ≤ 4*I → 1 ≤ κ → κ ≤ √(I/L) →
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
    let ok := fun i ω => ∀ h, m * (V i ω h:ℝ) ≤ T
    let C := √2*(6*L+7)+L+√(8*I*L)+4*κ*L+14*√2*I/κ+√(I/2)
    let Γ := if κ = 1 then 48 * I else 48 * √(I * L)
    ((∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + inc i ω t e) ∧
    (∀ i ω t, t ≤ T → ∀ x ∈ Q i, F i ω t (q i ω t) ≤ F i ω t x)) ∧
    (∀ i ω h, V i ω h ≤ width (i==1) (active i h).val) ∧
    (∑ ω, w ω = 1) ∧
    ((∀ i ω, avg i ω ∈ Q i) ∧ (∀ ω, (T:ℝ) * gap ω = ∑ i, Reg i ω) ∧
    (m = 1 → ∀ i ω, ok i ω) ∧
    (κ = 1 → C ≤ 48 * I) ∧ (κ = √(I/L) → C ≤ 48 * √(I*L)) ∧
    ∃ bad : Fin 2 → Ω → Bool,
      (∀ i, (∑ ω, if bad i ω then w ω else 0) ≤
        (2 * (H:ℝ) * T * (2*(T:ℝ)+1) + 1) * exp (-I)) ∧
      (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ ∧
      (∀ i ω, bad i ω = false → ok i ω → Reg i ω ≤ C * ∑ h, √((T:ℝ)*V i ω h)) ∧
      (κ = 1 ∨ κ = √(I/L) → ∀ ω, bad 0 ω = false → bad 1 ω = false →
        (∀ i, ok i ω → Reg i ω ≤ Γ * ∑ h, √((T:ℝ)*V i ω h)) ∧
        (ok 0 ω → ok 1 ω → gap ω ≤ Γ / √(T:ℝ) * ∑ i, ∑ h, √(V i ω h:ℝ)))) ∧
    (m = 1 → κ = 1 ∨ κ = √(I/L) →
    let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
    (∑ ω, if Γ / √(T:ℝ) * (∑ i, ∑ h, √(V i ω h:ℝ)) < gap ω then w ω else 0) ≤ δ ∧
    ∀ A : (i : Fin 2) → Fin (K i) → ℕ,
    (∀ i h, 2 ≤ A i h) → (∀ i ω h, V i ω h ≤ A i h) →
    ∀ ε : ℝ, 0 < ε →
    ((∀ Φ : ℝ, 0 ≤ Φ →
        (∀ i h, ((A i h:ℝ)-1) * ((H-(active i h).val : ℕ):ℝ)^2 ≤ Φ) →
        8 * Γ^2 * har^2 * Φ / ε^2 ≤ T →
        (∑ ω, if ε < gap ω then w ω else 0) ≤ δ) ∧
     (∀ E : Fin 2 → ℕ, (∀ i, ∑ h, (A i h - 1) ≤ E i) →
        4 * Γ^2 * (∑ i, (E i:ℝ) * (min (E i) H : ℕ)) / ε^2 ≤ T →
        (∑ ω, if ε < gap ω then w ω else 0) ≤ δ))))) ∧
    (∀ (T H : ℕ) (_hH : 0 < H) (_hT : 0 < T)
      (δ κ : ℝ) (_hd : 0 < δ) (_hd1 : δ < 1)
      (total : Bool) (u : Fin 2 → Fin H → ℕ) (E₀ : Fin 2 → ℕ),
    let m : ℝ := 1
    let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
    let L := log (4+2*(T:ℝ)/m)
    let Γ := if κ = 1 then 48 * I else 48 * √(I * L)
    let score := fun x : Fin 2 × Fin H => (u x.1 x.2 - 1) * (H - x.2.val)^2
    let Φ : ℝ := ↑(univ.sup score : ℕ)
    let D₀ := ∑ i, (E₀ i:ℝ) * (min (E₀ i) H : ℕ)
    let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
    let factor := if total then 4 * D₀ else 8 * har^2 * Φ
    κ = 1 ∨ κ = √(I/L) →
    ∃ (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H),
      (∀ i, Function.Injective (active i)) ∧
      (∀ i (j : Fin H), (∃ h, active i h = j) ↔
        if total then H-j.val ≤ E₀ i else 2 ≤ u i j) ∧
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
    (c : N → ℝ) (_hc : ∀ z, 0 ≤ c z) (_init : ∑ z ∈ nodes 0, c z = 1)
    (_kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
    (cost : Bool → N → ℝ) (_hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
    (_complement : ∀ x, cost false x = 1 - cost true x)
    (name : ∀ i, D i → Names) (_hn : ∀ i, Function.Injective (name i))
    (leaf₀ : ↥(nodes H)),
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
      let W := fun (i : Fin 2) (j : Fin H) => width (i==1) j.val
      (if total then ∀ i, (∑ j, W i j) ≤ H + E₀ i else ∀ i j, W i j ≤ u i j) →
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
    let _Q := fun i => project i '' U (i == 1)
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
    let _J := fun (u : Fin (K 0) × E → ℝ) (b : Fin (K 1) × E → ℝ) =>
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
    let _inc := fun i ω t (e : Fin (K i) × E) =>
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
    let full := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • plans i t.val (hist t.val ω)
    let pay := fun (x : D false → ℝ) (y : D true → ℝ) =>
      ∑ z : Z, chance z * x (act false z.val) * y (act true z.val) * reward z
    let riskGap := fun ω => sSup ((fun x => pay x (full true ω)) '' U false) -
      sInf (pay (full false ω) '' U true)
    (∑ ω, w ω = 1) ∧
    (∀ i ω, full i ω ∈ U i) ∧
    (∀ i ω h, V i ω h ≤ W i (active i h)) ∧
    (∀ ε : ℝ, 0 < ε → Γ^2 * factor / ε^2 ≤ T →
      (∑ ω, if ε < riskGap ω then w ω else 0) ≤ δ)) ∧
    (∀ (H : ℕ) (ε δ : ℝ) (E₀ : Fin 2 → ℕ)
      (_hH : 1 ≤ H) (_hE : 1 ≤ max (E₀ 0) (E₀ 1)) (_he : 0 < ε)
      (_hed : ε < min (max (E₀ 0:ℝ) (E₀ 1:ℝ)) H / 2)
      (_hd : 0 < δ) (_hd1 : δ < 1),
    let D₀ := (E₀ 0:ℝ) * min (E₀ 0:ℝ) H + (E₀ 1:ℝ) * min (E₀ 1:ℝ) H
    let ρ := if ε ≤ 1 then 1 else (H:ℝ)
    let u := max 2 (D₀/ε^2)
    let k₀ := 2^28 * u * log (8*ρ*u)
    let T := ⌈k₀ * log (32*H*k₀/δ)⌉₊
    let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
    let m := max 1 (I/ρ)
    let L := log (4+2*(T:ℝ)/m)
    let κ := √(I/L)
    ∃ (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H),
      (∀ i, Function.Injective (active i)) ∧
      (∀ i (j : Fin H), (∃ h, active i h = j) ↔ H-j.val ≤ E₀ i) ∧
      (0 < T ∧ 1 ≤ m ∧ m ≤ 4*I ∧ 1 ≤ κ) ∧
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
    (c : N → ℝ) (_hc : ∀ z, 0 ≤ c z) (_init : ∑ z ∈ nodes 0, c z = 1)
    (_kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
    (cost : Bool → N → ℝ) (_hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
    (_complement : ∀ x, cost false x = 1 - cost true x)
    (name : ∀ i, D i → Names) (_hn : ∀ i, Function.Injective (name i))
    (leaf₀ : ↥(nodes H)),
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
      let W := fun (i : Fin 2) (j : Fin H) => width (i==1) j.val
      (∀ i, (∑ j, W i j) ≤ H + E₀ i) →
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
    let _Q := fun i => project i '' U (i == 1)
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
    let _J := fun (u : Fin (K 0) × E → ℝ) (b : Fin (K 1) × E → ℝ) =>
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
    let _inc := fun i ω t (e : Fin (K i) × E) =>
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
    let full := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • plans i t.val (hist t.val ω)
    let pay := fun (x : D false → ℝ) (y : D true → ℝ) =>
      ∑ z : Z, chance z * x (act false z.val) * y (act true z.val) * reward z
    let riskGap := fun ω => sSup ((fun x => pay x (full true ω)) '' U false) -
      sInf (pay (full false ω) '' U true)
    (∑ ω, w ω = 1) ∧
    (∀ i ω, full i ω ∈ U i) ∧
    (∀ i ω h, V i ω h ≤ W i (active i h)) ∧
    (∀ i ω h, m * (V i ω h:ℝ) ≤ T) ∧
    (∑ ω, if ε < riskGap ω then w ω else 0) ≤ δ ∧
    1-δ ≤ ∑ ω, if riskGap ω ≤ ε then w ω else 0) ∧
    (∀ (T H : ℕ) (_hH : 0 < H) (_hT : 0 < T)
      (δ κ : ℝ) (_hd : 0 < δ) (_hd1 : δ < 1)
      (a₀ : Fin 2 → Fin H → ℕ) (_ha₀ : ∀ i j, 1 ≤ a₀ i j),
    let m : ℝ := 1
    let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
    let L := log (4+2*(T:ℝ)/m)
    let Γ := if κ = 1 then 48 * I else 48 * √(I * L)
    let u := fun (i : Fin 2) (j : Fin H) =>
      (Ici j).inf' ⟨j,mem_Ici.mpr le_rfl⟩ (a₀ i)
    let eligible := fun i => univ.filter (fun j => 2 ≤ u i j)
    let score := fun i (j : Fin H) =>
      ((H-j.val : ℕ):ℝ) * min (T:ℝ) (√((u i j:ℝ)*T))
    let maxReg := fun i => if hs : (eligible i).Nonempty then
      (eligible i).sup' hs (score i) else (0:ℝ)
    let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
    κ = 1 ∨ κ = √(I/L) →
    (∀ i, Monotone (u i)) ∧ (∀ i j, 1 ≤ u i j ∧ u i j ≤ a₀ i j) ∧
    (∀ i, (eligible i = ∅ → maxReg i = 0) ∧
      ((eligible i).Nonempty → IsGreatest ((score i) '' (eligible i : Set (Fin H))) (maxReg i))) ∧
    ∃ (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H),
      (∀ i, Function.Injective (active i)) ∧
      (∀ i (j : Fin H), (∃ h, active i h = j) ↔ 2 ≤ u i j) ∧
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
    (c : N → ℝ) (_hc : ∀ z, 0 ≤ c z) (_init : ∑ z ∈ nodes 0, c z = 1)
    (_kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
    (cost : Bool → N → ℝ) (_hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
    (_complement : ∀ x, cost false x = 1 - cost true x)
    (name : ∀ i, D i → Names) (_hn : ∀ i, Function.Injective (name i))
    (leaf₀ : ↥(nodes H)),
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
      let W := fun (i : Fin 2) (j : Fin H) => width (i==1) j.val
      (∀ i j, W i j ≤ a₀ i j) →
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
    let _Q := fun i => project i '' U (i == 1)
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
    let _J := fun (u : Fin (K 0) × E → ℝ) (b : Fin (K 1) × E → ℝ) =>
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
    let _inc := fun i ω t (e : Fin (K i) × E) =>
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
    let full := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • plans i t.val (hist t.val ω)
    let R := fun i ω (b : Fin (K i) × E → ℝ) =>
      ∑ t ∈ range T, ∑ h, ∑ e, (q i ω t (h,e) - b (h,e))*v false i ω t (h,e)
    let fullReg := fun i ω => sSup ((fun b => R i ω (project i b)) '' U (i==1))
    (∑ ω, w ω = 1) ∧
    (∀ i ω, full i ω ∈ U i) ∧
    (∀ i j, W i j ≤ u i j) ∧
    (∀ i ω h, V i ω h ≤ W i (active i h)) ∧
    (∀ i ω h, V i ω h ≤ min T (u i (active i h))) ∧
    (∀ i ω, (∑ h, √((T:ℝ)*V i ω h)) ≤ har * maxReg i) ∧
    1-δ ≤ ∑ ω, if ∀ i, fullReg i ω ≤ Γ * har * maxReg i then w ω else 0) := by
  have confidence : ∀ (H : ℕ) (ε δ : ℝ) (A : Fin 2 → ℕ)
      (_hH : 1 ≤ H) (_hE : 1 ≤ max (A 0) (A 1)) (_he : 0 < ε)
      (_hed : ε < min (max (A 0:ℝ) (A 1:ℝ)) H / 2)
      (_hd : 0 < δ) (_hd1 : δ < 1)
      (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H)
      (_inj : ∀ i, Function.Injective (active i))
      (_schedule : ∀ i (j : Fin H), (∃ h, active i h = j) ↔ H - j.val ≤ A i)
      (width : Fin 2 → Fin H → ℕ)
      (_hw : ∀ i j, 1 ≤ width i j)
      (_cap : ∀ i, ∑ j, width i j ≤ H + A i),
      let D := (A 0:ℝ) * min (A 0:ℝ) H + (A 1:ℝ) * min (A 1:ℝ) H
      let ρ := if ε ≤ 1 then 1 else (H:ℝ)
      let u := max 2 (D/ε^2)
      let k := 2^28 * u * log (8*ρ*u)
      let T := ⌈k * log (32*H*k/δ)⌉₊
      let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
      let m := max 1 (I/ρ)
      let L := log (4+2*(T:ℝ)/m)
      let κ := √(I/L)
      let C := √2*(6*L+7)+L+√(8*I*L)+4*κ*L+14*√2*I/κ+√(I/2)
      (0 < T ∧ 1 ≤ m ∧ m ≤ 4*I ∧ 1 ≤ κ ∧ κ ≤ √(I/L)) ∧
      ∀ {Ω E : Type} [Fintype Ω] [DecidableEq E] (w : Ω → ℝ),
      (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
      ∀ (a : (i : Fin 2) → Ω → ℕ → Fin (K i) → E)
        (Reg : Fin 2 → Ω → ℝ) (gap : Ω → ℝ) (bad : Fin 2 → Ω → Bool),
      let V := fun i ω h => ((range T).image fun t => a i ω t h).card
      let ok := fun i ω => ∀ h, m * (V i ω h:ℝ) ≤ T
      (∀ i ω h, V i ω h ≤ width i (active i h)) →
      (∀ ω, (T:ℝ) * gap ω = ∑ i, Reg i ω) →
      (κ = √(I/L) → C ≤ 48 * √(I*L)) →
      (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ →
      (∀ i ω, bad i ω = false → ok i ω → Reg i ω ≤ C * ∑ h, √((T:ℝ)*V i ω h)) →
      (∀ i ω, ok i ω) ∧
      (∀ ω, bad 0 ω = false → bad 1 ω = false → gap ω ≤ ε) ∧
      (∑ ω, if ε < gap ω then w ω else 0) ≤ δ ∧
      1 - δ ≤ ∑ ω, if gap ω ≤ ε then w ω else 0 := by
    have inversion (H ε δ : ℝ) (A : Fin 2 → ℝ)
        (hH : 1 ≤ H) (hA : ∀ i, 0 ≤ A i)
        (hE : 1 ≤ max (A 0) (A 1)) (hε : 0 < ε)
        (hεd : ε < min (max (A 0) (A 1)) H / 2)
        (hδ : 0 < δ) (hδ1 : δ < 1)
        (ℓ : Fin 2 → ℕ) (S : (i : Fin 2) → Finset (Fin (ℓ i)))
        (N V : (i : Fin 2) → Fin (ℓ i) → ℝ)
        (hsize : ∀ i, ((S i).card : ℝ) ≤ H)
        (hcount : ∀ i, ((S i).card : ℝ) ≤ A i)
        (hbudget : ∀ i, (∑ h ∈ S i, N i h) ≤ A i + (S i).card)
        (hV : ∀ i, ∀ h ∈ S i, 0 ≤ V i h ∧ V i h ≤ N i h) :
        let K := fun i => A i * min (A i) H
        let D := K 0 + K 1
        let ρ := if ε ≤ 1 then 1 else H
        let u := max 2 (D/ε^2)
        let L := log (8*ρ*u)
        let k := 2^28*u*L
        let s := log (32*H*k/δ)
        let T : ℝ := ↑⌈k*s⌉₊
        let I := log (16*H*(T+1)^4/δ)
        let m := max 1 (I/ρ)
        let M := log (4+2*T/m)
        (1 ≤ T ∧ 1 ≤ m ∧ m ≤ 4*I ∧ 1 ≤ √(I/M)) ∧
        (∀ i, ∀ h ∈ S i, V i h ≤ T → m*V i h ≤ T) ∧
        (∀ (R : Fin 2 → ℝ) (gap : ℝ), T * gap = R 0 + R 1 →
          (∀ i, R i ≤ 64*√(I*M)*∑ h ∈ S i, √(T*V i h)) → gap ≤ ε) := by
      intro K D ρ u L k s T I m M
      let E := max (A 0) (A 1)
      let d := min E H
      have H0 : 0 < H := by linarith only [hH]
      have E0 : 0 < E := by change 1 ≤ E at hE; linarith only [hE]
      have d1 : 1 ≤ d := le_min hE hH
      have d0 : 0 < d := by linarith only [d1]
      have r1 : 1 ≤ ρ := by unfold ρ; split <;> first | exact hH | exact le_rfl
      have r0 : 0 < ρ := by linarith only [r1]
      have K0 (i) : 0 ≤ K i := mul_nonneg (hA i) (le_min (hA i) H0.le)
      have D0 : 0 ≤ D := add_nonneg (K0 _) (K0 _)
      have DE : E*d ≤ D := by
        unfold D d E
        rcases le_total (A 0) (A 1) with l|l
        · rw [max_eq_right l]
          exact le_add_of_nonneg_left (K0 _)
        · rw [max_eq_left l]
          exact le_add_of_nonneg_right (K0 _)
      have u2 : 2 ≤ u := le_max_left _ _
      have u0 : 0 < u := by linarith only [u2]
      have ratio : D / ε^2 ≤ u := le_max_right _ _
      have eu : E / ρ ≤ u := by
        apply le_trans _ ratio
        apply (div_le_div_iff₀ r0 (by positivity)).mpr
        have ε2 : ε^2 ≤ d*ρ := by
          unfold ρ
          split
          · rename_i h
            nlinarith only [d1,h,hε]
          · have ed : ε < d/2 := hεd
            have dH : d ≤ H := min_le_right _ _
            nlinarith only [ed,hε,dH,d0]
        calc
          _ ≤ E*(d*ρ) := mul_le_mul_of_nonneg_left ε2 E0.le
          _ = E*d*ρ := by ring
          _ ≤ D*ρ := mul_le_mul_of_nonneg_right DE r0.le
      have L4 : 4*log 2 ≤ L := by
        have h : (2:ℝ)^4 ≤ 8*ρ*u := by nlinarith only [r1,u2]
        have w := log_le_log (by norm_num) h
        rw [log_pow] at w
        norm_num at w
        exact w
      have L1 : 1 ≤ L := by linarith only [L4,Real.log_two_gt_d9]
      have L0 : 0 < L := by linarith only [L1]
      have k2 : 2 ≤ k := by
        have xu := mul_le_mul_of_nonneg_left L1 u0.le
        unfold k
        linarith only [xu,u2]
      have k0 : 0 < k := by linarith only [k2]
      have s1 : 1 ≤ s := by
        have h : (2:ℝ)^2 ≤ 32*H*k/δ := by
          apply (le_div_iff₀ hδ).mpr
          nlinarith only [hH,k2,hδ1]
        have w := log_le_log (by norm_num) h
        rw [log_pow] at w
        norm_num at w
        unfold s
        linarith only [w,Real.log_two_gt_d9]
      have s0 : 0 < s := by linarith only [s1]
      have lower : k*s ≤ T := Nat.le_ceil _
      have kl : k ≤ T := by linarith only [lower,mul_le_mul_of_nonneg_left s1 k0.le]
      have Tl : 2 ≤ T := k2.trans kl
      have T0 : 0 < T := by linarith only [Tl]
      have upper : T+1 ≤ 2*k*s := by
        have h : T < k*s+1 := Nat.ceil_lt_add_one (by positivity)
        linarith only [h,mul_le_mul_of_nonneg_left s1 k0.le,k2]
      have Il : s ≤ I := by
        have T2 : 2*T ≤ (T+1)^2 := by nlinarith only [sq_nonneg T]
        have T4 : 2*k ≤ (T+1)^4 := by
          rw [show (T+1)^4 = ((T+1)^2)^2 by ring]
          nlinarith only [T2,Tl,kl]
        exact log_le_log (by positivity) (div_le_div_of_nonneg_right
          (by linarith only [mul_le_mul_of_nonneg_left T4 H0.le]) hδ.le)
      have I0 : 0 < I := s0.trans_le Il
      have Iu : I ≤ 9*s := by
        have a1 : log (16*H/δ) ≤ s := by
          apply log_le_log (by positivity)
          apply div_le_div_of_nonneg_right _ hδ.le
          nlinarith only [k2,H0]
        have a2 : log (2*k) ≤ s := by
          apply log_le_log (by positivity)
          apply (le_div_iff₀ hδ).mpr
          nlinarith only [hH,k0,hδ1,mul_le_mul_of_nonneg_right hδ1.le k0.le]
        have a3 : log (T+1) ≤ 2*s := by
          refine (log_le_log (by positivity) upper).trans ?_
          rw [log_mul (by positivity) s0.ne']
          linarith only [a2, log_le_sub_one_of_pos s0]
        unfold I
        rw [show 16*H*(T+1)^4/δ = 16*H/δ*(T+1)^4 by ring,
          log_mul (by positivity) (by positivity),log_pow]
        norm_num
        linarith only [a1,a3]
      have TI : k * I ≤ 9*T := by
        linarith only [lower,mul_le_mul_of_nonneg_left Iu k0.le]
      have Im : I/ρ ≤ m := le_max_right _ _
      have m0 : 0 < m := (div_pos I0 r0).trans_le Im
      have M0 : 0 ≤ M := log_nonneg (by linarith only [show 0 ≤ 2*T/m by positivity])
      have M13 : M ≤ 13*L := by
        have bound : T/m ≤ 2*ρ*k := by
          apply (div_le_iff₀ m0).mpr
          have im := (div_le_iff₀ r0).mp Im
          linarith only [upper,mul_le_mul_of_nonneg_left (Il.trans im) k0.le]
        have h : 4+2*T/m ≤ 8*ρ*k := by
          rw [mul_div_assoc]
          nlinarith only [r1,k2,bound]
        refine (log_le_log (by positivity) h).trans ?_
        have eq : 8*ρ*k = (8*ρ*u) * (2:ℝ)^28 * L := by unfold k; ring
        rw [eq,log_mul (by positivity) L0.ne',log_mul (by positivity) (by positivity), log_pow]
        norm_num
        change L + 28 * log 2 + log L ≤ _
        linarith only [L4, L1,log_le_sub_one_of_pos L0]
      have nb (i : Fin 2) : ((S i).card : ℝ) ≤ min (A i) H := by
        exact le_min (hcount i) (hsize i)
      have vs (i : Fin 2) : (∑ h ∈ S i, V i h) ≤ 2*A i := by
        refine (sum_le_sum (fun h hh => (hV i h hh).2)).trans ?_
        linarith only [hbudget i,(nb i).trans (min_le_left (A i) H)]
      have scale : 18*u ≤ k := by
        unfold k
        linarith only [mul_le_mul_of_nonneg_left L1 u0.le,u0]
      have mm : 2*I*u ≤ T := by
        linarith only [TI,mul_le_mul_of_nonneg_right scale I0.le]
      have m1 : 1 ≤ m := le_max_left _ _
      have m4 : m ≤ 4*I := by
        refine max_le (by linarith only [s1,Il]) ?_
        apply (div_le_iff₀ r0).mpr
        nlinarith only [I0,r1]
      have Mpos : 0 < M := Real.log_pos (by linarith only [show 0 ≤ 2*T/m by positivity])
      have MI : M ≤ I := by
        refine Real.log_le_log (by positivity) ?_
        apply (le_div_iff₀ hδ).mpr
        have low : 2*T/m ≤ 2*T := div_le_self (by positivity) m1
        have t4 : T+1 ≤ (T+1)^4 := le_self_pow₀ (by linarith only [Tl]) (by decide)
        calc
          _ ≤ 4 + 2*T/m := mul_le_of_le_one_right (by positivity) hδ1.le
          _ ≤ 16 * (T+1) := by linarith only [Tl,low]
          _ ≤ 16 * H * (T+1)^4 := mul_le_mul (by linarith only [hH]) t4 (by positivity) (by positivity)
      have kp : 1 ≤ √(I/M) := by
        refine (Real.le_sqrt (by norm_num) (by positivity)).mpr ?_
        rw [one_pow,le_div_iff₀ Mpos,one_mul]
        exact MI
      refine ⟨⟨by linarith only [Tl],m1,m4,kp⟩,?_,?_⟩
      · intro i h hh ht
        have vh := single_le_sum (f := V i) (fun j hj => (hV i j hj).1) hh
        have ae : A i ≤ E := by
          fin_cases i
          · exact le_max_left _ _
          · exact le_max_right _ _
        have half : V i h ≤ 2*E := by linarith only [vh,vs i,ae]
        unfold m
        rcases le_total (I / ρ) 1 with hm | hm
        · simpa only [max_eq_left hm,one_mul] using ht
        rw [max_eq_right hm]
        calc
          _ ≤ I / ρ * (2*E) := mul_le_mul_of_nonneg_left half (by positivity)
          _ = 2*I*(E/ρ) := by ring
          _ ≤ 2*I*u := mul_le_mul_of_nonneg_left eu (by positivity)
          _ ≤ T := mm
      intro R gap hgap hreg
      have tie : 128^2*D*I*M ≤ T*ε^2 := by
        have t1 : (D/ε^2)*M ≤ u*(13*L) := mul_le_mul ratio M13 M0 u0.le
        have t2 : 9*128^2*((D/ε^2)*M) ≤ k := by
          unfold k
          linarith only [t1,mul_nonneg u0.le L0.le]
        apply (div_le_iff₀ (by positivity : 0 < ε^2)).mp
        rw [show 128^2*D*I*M/ε^2 = 128^2*((D/ε^2)*M)*I by ring]
        linarith only [TI,mul_le_mul_of_nonneg_right t2 I0.le]
      clear_value M I T
      have rad (i : Fin 2) :
          (∑ h ∈ S i, √(T*V i h)) ≤ √(2*T*K i) := by
        have l := sum_mul_sq_le_sq_mul_sq (S i) (fun _ => (1:ℝ)) (fun h => √(T*V i h))
        simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at l
        have sq : (∑ h ∈ S i, √(T*V i h)^2) = T*∑ h ∈ S i, V i h := by
          rw [mul_sum]
          exact sum_congr rfl fun h hh => sq_sqrt (mul_nonneg T0.le (hV i h hh).1)
        rw [sq] at l
        have ki := K0 i
        apply (sq_le_sq₀ (by positivity) (by positivity)).mp
        rw [sq_sqrt (by positivity)]
        refine l.trans ?_
        calc
          _ ≤ (S i).card * (T * (2*A i)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (vs i) T0.le) (Nat.cast_nonneg (α := ℝ) (S i).card)
          _ ≤ min (A i) H * (T * (2*A i)) := mul_le_mul_of_nonneg_right
              (nb i) (mul_nonneg T0.le (mul_nonneg (by norm_num) (hA i)))
          _ = 2 * T * K i := by unfold K; ring
      have both : √(2*T*K 0) + √(2*T*K 1) ≤ 2*√(T*D) := by
        have A0 := K0 0
        have A1 := K0 1
        apply (sq_le_sq₀ (by positivity) (by positivity)).mp
        rw [mul_pow,sq_sqrt (by positivity)]
        unfold D
        nlinarith only [sq_nonneg (√(2*T*K 0) - √(2*T*K 1)),
          sq_sqrt (show 0 ≤ 2*T*K 0 by positivity),sq_sqrt (show 0 ≤ 2*T*K 1 by positivity)]
      apply le_of_mul_le_mul_left _ T0
      rw [hgap]
      refine (add_le_add (hreg 0) (hreg 1)).trans ?_
      rw [← mul_add]
      refine (mul_le_mul_of_nonneg_left
        ((add_le_add (rad 0) (rad 1)).trans both) (by positivity : 0 ≤ 64*√(I*M))).trans ?_
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      simp only [mul_pow,sq_sqrt (mul_nonneg I0.le M0),sq_sqrt (mul_nonneg T0.le D0)]
      linarith only [mul_le_mul_of_nonneg_left tie T0.le]
    intro H ε δ A hH hE he hed hd hd1 K active inj schedule width hwidth cap
    let N := fun i h => width i (active i h)
    have excess (i) : ∑ j, (width i j-1) ≤ A i := by
      have eq : (∑ j, (width i j-1)) + H = ∑ j, width i j := calc
        _ = ∑ j, ((width i j-1)+1) := by rw [sum_add_distrib]; simp
        _ = _ := sum_congr rfl fun j _ => Nat.sub_add_cancel (hwidth i j)
      have h := cap i
      rw [← eq] at h
      omega
    have hbudget (i) : ∑ h, (N i h-1) ≤ A i := calc
      _ = ∑ j ∈ univ.image (active i), (width i j - 1) := (sum_image (inj i).injOn).symm
      _ ≤ ∑ j, (width i j - 1) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ A i := excess i
    have hcount (i) : K i ≤ A i := by
      let back : Fin (K i) → Fin (A i) := fun h =>
        ⟨H-1-(active i h).val,by
          have b := (schedule i _).mp ⟨h,rfl⟩
          have := (active i h).isLt
          omega⟩
      have hb : Function.Injective back := by
        intro a b e
        apply inj i
        apply Fin.ext
        have he := congrArg Fin.val e
        change H-1-(active i a).val = H-1-(active i b).val at he
        have := (active i a).isLt
        have := (active i b).isLt
        omega
      simpa using Fintype.card_le_of_injective back hb
    intro D ρ u k T I m L κ C
    have inv := inversion H ε δ (fun i => (A i:ℝ)) (by exact_mod_cast hH)
      (fun i => Nat.cast_nonneg _) (by exact_mod_cast hE) he hed hd hd1 K
      (fun _ => univ) (fun i h => (N i h:ℝ))
    have hs (i) : ((univ : Finset (Fin (K i))).card:ℝ) ≤ H := by
      exact_mod_cast (show (univ : Finset (Fin (K i))).card ≤ H by
        simpa using Fintype.card_le_of_injective (active i) (inj i))
    have hn (i) : ((univ : Finset (Fin (K i))).card:ℝ) ≤ A i := by
      rw [card_univ,Fintype.card_fin]
      exact_mod_cast hcount i
    have hb (i) : (∑ h, (N i h:ℝ)) ≤ A i + (univ : Finset (Fin (K i))).card := by
      have hu := hbudget i
      rw [sum_tsub_distrib univ (fun h _ => (show 1 ≤ N i h from hwidth i _)),
        sum_const,smul_eq_mul,mul_one] at hu
      exact_mod_cast (show ∑ h, N i h ≤ A i + (univ : Finset (Fin (K i))).card by omega)
    have valid : 1 ≤ (T:ℝ) ∧ 1 ≤ m ∧ m ≤ 4*I ∧ 1 ≤ κ :=
      (inv (fun _ _ => 0) hs hn hb (fun _ _ _ => ⟨le_rfl, Nat.cast_nonneg _⟩)).1
    refine ⟨⟨by exact_mod_cast valid.1,valid.2.1,valid.2.2.1,valid.2.2.2,le_rfl⟩,?_⟩
    intro Ω E _ _ w hw norm a Reg gap bad V ok hv hgap coeff exceptional raw
    have path (ω) := (inv (fun i h => (V i ω h:ℝ)) hs hn hb
      (fun i h _ => ⟨Nat.cast_nonneg _,by exact_mod_cast hv i ω h⟩)).2
    have eligible (i ω) : ok i ω := by
      intro h
      have le : V i ω h ≤ T := card_image_le.trans (card_range _).le
      exact (path ω).1 i h (mem_univ _) (show (V i ω h:ℝ) ≤ T by exact_mod_cast le)
    have onEvent (ω) (h0 : bad 0 ω = false) (h1 : bad 1 ω = false) : gap ω ≤ ε := by
      have both (i : Fin 2) : bad i ω = false := by fin_cases i <;> assumption
      have eq := hgap ω
      rw [Fin.sum_univ_two] at eq
      refine (path ω).2 (fun i => Reg i ω) (gap ω) eq ?_
      intro i
      refine (raw i ω (both i) (eligible i ω)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      exact (coeff rfl).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    have failure : (∑ ω, if ε < gap ω then w ω else 0) ≤ δ := by
      refine le_trans (sum_le_sum ?_) exceptional
      intro ω _
      by_cases h : (bad 0 ω || bad 1 ω) = true
      · rw [if_pos h]
        split
        · exact le_rfl
        · exact hw _
      · rw [if_neg h]
        have both : bad 0 ω = false ∧ bad 1 ω = false := by simpa using h
        rw [if_neg (not_lt.mpr (onEvent ω both.1 both.2))]
    refine ⟨eligible,onEvent,failure,?_⟩
    rw [sub_le_comm,← norm,← sum_sub_distrib]
    refine le_trans (sum_le_sum ?_) failure
    intro ω _
    by_cases h : gap ω ≤ ε
    · rw [if_pos h,sub_self,if_neg (not_lt.mpr h)]
    · rw [if_neg h,sub_zero,if_pos (not_le.mp h)]
  have regret (H T : ℕ) (hT : 0 < T) (cap : Fin 2 → Fin H → ℕ)
      (hcap : ∀ i j, 1 ≤ cap i j) :
      let u := fun (i : Fin 2) (j : Fin H) =>
        (Ici j).inf' ⟨j,mem_Ici.mpr le_rfl⟩ (cap i)
      let eligible := fun i => univ.filter (fun j => 2 ≤ u i j)
      let score := fun i (j : Fin H) =>
        ((H-j.val : ℕ):ℝ) * min (T:ℝ) (√((u i j:ℝ)*T))
      let M := fun i => if hs : (eligible i).Nonempty then
        (eligible i).sup' hs (score i) else (0:ℝ)
      let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
      (∀ i, Monotone (u i)) ∧ (∀ i j, 1 ≤ u i j ∧ u i j ≤ cap i j) ∧
      (∀ i, (eligible i = ∅ → M i = 0) ∧
        ((eligible i).Nonempty → IsGreatest ((score i) '' (eligible i : Set (Fin H))) (M i))) ∧
      ∀ (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H),
      (∀ i, Function.Injective (active i)) →
      (∀ i (j : Fin H), (∃ h, active i h = j) ↔ 2 ≤ u i j) →
      ∀ (width : Fin 2 → Fin H → ℕ), (∀ i, Monotone (width i)) →
      (∀ i j, width i j ≤ cap i j) →
      (∀ i j, width i j ≤ u i j) ∧
      (∀ i (j : Fin H), (∀ h, active i h ≠ j) → width i j ≤ 1) ∧
      ∀ {E Ω : Type} [Fintype Ω] [DecidableEq E] (a : (i : Fin 2) → Ω → ℕ → Fin (K i) → E)
        (w : Ω → ℝ) (bad : Fin 2 → Ω → Bool) (Reg : Fin 2 → Ω → ℝ) (Γ δ : ℝ),
      let V := fun i ω h => ((range T).image fun t => a i ω t h).card
      (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) → 0 ≤ Γ →
      (∀ i ω h, V i ω h ≤ width i (active i h)) →
      (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ →
      (∀ ω, bad 0 ω = false → bad 1 ω = false →
        ∀ i, (∀ h, (1:ℝ) * V i ω h ≤ T) →
        Reg i ω ≤ Γ * ∑ h, √((T:ℝ)*V i ω h)) →
      (∀ i ω h, V i ω h ≤ min T (u i (active i h))) ∧
      (∀ i ω, (∑ h, √((T:ℝ)*V i ω h)) ≤ har * M i) ∧
      1-δ ≤ ∑ ω, if ∀ i, Reg i ω ≤ Γ * har * M i then w ω else 0 := by
    clear confidence
    intro u eligible score M har
    have mono (i) : Monotone (u i) := by
      intro j k hjk
      apply Finset.le_inf'
      intro x hx
      exact Finset.inf'_le (cap i) (mem_Ici.mpr (hjk.trans (mem_Ici.mp hx)))
    have caps (i j) : 1 ≤ u i j ∧ u i j ≤ cap i j :=
      ⟨Finset.le_inf' _ _ (fun x _ => hcap i x),
        Finset.inf'_le (cap i) (mem_Ici.mpr le_rfl)⟩
    have bound (i j) (hj : j ∈ eligible i) : score i j ≤ M i := by
      unfold M
      rw [dif_pos (show (eligible i).Nonempty from ⟨j,hj⟩)]
      exact Finset.le_sup' (score i) hj
    have mpos (i) : 0 ≤ M i := by
      by_cases h : (eligible i).Nonempty
      · obtain ⟨j,hj⟩ := h
        exact le_trans (by unfold score; positivity) (bound i j hj)
      · simp [M,h]
    refine ⟨mono,caps,?_,?_⟩
    · intro i
      constructor
      · intro he
        simp [M,he]
      · intro hs
        obtain ⟨j,hj,e⟩ := Finset.exists_mem_eq_sup' hs (score i)
        refine ⟨⟨j,hj,by unfold M; rw [dif_pos hs,e]⟩,?_⟩
        rintro _ ⟨k,hk,rfl⟩
        exact bound i k hk
    intro K active inj schedule width hmono hwidth
    have effective (i j) : width i j ≤ u i j := by
      apply Finset.le_inf'
      intro k hk
      exact (hmono i (mem_Ici.mp hk)).trans (hwidth i k)
    refine ⟨effective,?_,?_⟩
    · intro i j miss
      have low := mt (schedule i j).mpr (show ¬ ∃ h, active i h = j from fun ⟨h,hh⟩ => miss h hh)
      exact (effective i j).trans (Nat.le_of_lt_succ (not_le.mp low))
    intro E Ω _ _ a w bad Reg Γ δ V hw norm hΓ visits hbad good
    have capped (i ω h) : V i ω h ≤ min T (u i (active i h)) :=
      le_min (card_image_le.trans_eq (card_range T)) ((visits i ω h).trans (effective i _))
    let j := fun i h => H-1-(active i h).val
    have side (i ω) : (∑ h, √((T:ℝ)*V i ω h)) ≤ har * M i := by
      have ij : Function.Injective (j i) := by
        intro a b e
        apply inj i
        apply Fin.ext
        unfold j at e
        have := (active i a).isLt
        have := (active i b).isLt
        omega
      have sub : univ.image (j i) ⊆ range H := by
        intro k hk
        obtain ⟨h,_,rfl⟩ := mem_image.mp hk
        rw [mem_range]
        unfold j
        have := (active i h).isLt
        omega
      let g := fun n : ℕ => 1 / ((n:ℝ)+1) * M i
      have per (h) : √((T:ℝ)*V i ω h) ≤ g (j i h) := by
        have d : 0 < (j i h:ℝ)+1 := by positivity
        have eq : H - (active i h).val = j i h + 1 := by
          unfold j
          have := (active i h).isLt
          omega
        have mx := bound i (active i h) (mem_filter.mpr
          ⟨mem_univ _,(schedule i _).mp ⟨h,rfl⟩⟩)
        unfold score at mx
        rw [eq,Nat.cast_add,Nat.cast_one] at mx
        unfold g
        rw [one_div, inv_mul_eq_div, le_div_iff₀ d, mul_comm]
        apply le_trans _ mx
        apply mul_le_mul_of_nonneg_left _ d.le
        have hv := le_min_iff.mp (capped i ω h)
        have ht : 0 < (T:ℝ) := by exact_mod_cast hT
        apply le_min
        · apply Real.sqrt_le_iff.mpr
          refine ⟨ht.le,?_⟩
          rw [sq]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv.1) ht.le
        · apply Real.sqrt_le_sqrt
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv.2) ht.le
      unfold har
      rw [sum_mul]
      calc
        _ ≤ ∑ h, g (j i h) := sum_le_sum (fun h _ => per h)
        _ = ∑ n ∈ univ.image (j i), g n := (sum_image ij.injOn).symm
        _ ≤ ∑ n ∈ range H, g n := sum_le_sum_of_subset_of_nonneg sub
          (fun n _ _ => mul_nonneg (by positivity) (mpos i))
    refine ⟨capped,side,?_⟩
    have ok (ω) (h0 : bad 0 ω = false) (h1 : bad 1 ω = false) (i) :
        Reg i ω ≤ Γ * har * M i := by
      rw [mul_assoc]
      refine le_trans (good ω h0 h1 i ?_) (mul_le_mul_of_nonneg_left (side i ω) hΓ)
      intro h
      rw [one_mul]
      exact_mod_cast (le_min_iff.mp (capped i ω h)).1
    apply sub_le_iff_le_add.mpr
    rw [← norm]
    apply le_trans _ (add_le_add le_rfl hbad)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro ω _
    by_cases h : (bad 0 ω || bad 1 ω) = true
    · rw [if_pos h]
      exact le_add_of_nonneg_left (by split <;> [exact hw ω; exact le_rfl])
    · have hh : bad 0 ω = false ∧ bad 1 ω = false := by simpa using h
      rw [if_neg h,if_pos (ok ω hh.1 hh.2),add_zero]
  have stages (H : ℕ) (hH : 0 < H) (total : Bool) (u : Fin 2 → Fin H → ℕ)
      (E : Fin 2 → ℕ) :
      let score := fun x : Fin 2 × Fin H => (u x.1 x.2 - 1) * (H - x.2.val)^2
      let Φ : ℝ := ↑(univ.sup score : ℕ)
      let D := ∑ i, (E i:ℝ) * (min (E i) H : ℕ)
      let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
      let factor := if total then 4 * D else 8 * har^2 * Φ
      ∃ (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H),
        (∀ i, Function.Injective (active i)) ∧
        (∀ i (j : Fin H), (∃ h, active i h = j) ↔
          if total then H-j.val ≤ E i else 2 ≤ u i j) ∧
        ∀ w : Fin 2 → Fin H → ℕ, (∀ i j, 1 ≤ w i j) → (∀ i, Monotone (w i)) →
        (if total then ∀ i, (∑ j, w i j) ≤ H + E i else ∀ i j, w i j ≤ u i j) →
        (∀ i (j : Fin H), (∀ h, active i h ≠ j) → w i j ≤ 1) ∧
        ∀ V : (i : Fin 2) → Fin (K i) → ℕ,
        (∀ i h, V i h ≤ w i (active i h)) →
        (∑ i, ∑ h, √(V i h : ℝ))^2 ≤ factor := by
    clear confidence regret
    have caps (H : ℕ) (hH : 0 < H) (E : Fin 2 → ℕ)
        (w : Fin 2 → Fin H → ℕ) (hw : ∀ i j, 1 ≤ w i j)
        (mono : ∀ i, Monotone (w i))
        (cap : ∀ i, (∑ j, w i j) ≤ H + E i)
        (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H)
        (inj : ∀ i, Function.Injective (active i))
        (schedule : ∀ i (j : Fin H), (∃ h, active i h = j) ↔ H - j.val ≤ E i) :
        (∀ i (j : Fin H), (∀ h, active i h ≠ j) → w i j ≤ 1) ∧
        (∀ V : (i : Fin 2) → Fin (K i) → ℕ,
          (∀ i h, V i h ≤ w i (active i h)) →
          (∑ i, ∑ h, √(V i h : ℝ))^2 ≤
            4 * (∑ i, (E i:ℝ) * (min (E i) H : ℕ))) := by
      have excess (i) : ∑ j, (w i j-1) ≤ E i := by
        have eq : (∑ j, (w i j-1)) + H = ∑ j, w i j := calc
          _ = ∑ j, ((w i j-1)+1) := by rw [sum_add_distrib]; simp
          _ = _ := sum_congr rfl fun j _ => Nat.sub_add_cancel (hw i j)
        have h := cap i
        rw [← eq] at h
        omega
      constructor
      · intro i j miss
        by_contra! h
        have bound : H - j.val ≤ E i := calc
          _ = ∑ _k ∈ Ici j, (1:ℕ) := by simp [Fin.card_Ici]
          _ ≤ ∑ k ∈ Ici j, (w i k - 1) := by
            apply sum_le_sum
            intro k hk
            have := mono i (mem_Ici.mp hk)
            omega
          _ ≤ ∑ k, (w i k - 1) :=
            sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ ≤ E i := excess i
        obtain ⟨h,hh⟩ := (schedule i j).mpr bound
        exact miss h hh
      intro V hv
      let S := fun i => ∑ h, √(V i h : ℝ)
      let d := fun i => (E i:ℝ) * (min (E i) H : ℕ)
      have one (i) : S i ^ 2 ≤ 2*d i := by
        have hsize : K i ≤ min (E i) H := by
          refine le_min ?_ (by simpa using Fintype.card_le_of_injective (active i) (inj i))
          let back : Fin (K i) → Fin (E i) := fun h =>
            ⟨H-1-(active i h).val,by
              have b := (schedule i _).mp ⟨h,rfl⟩
              have := (active i h).isLt
              omega⟩
          have hb : Function.Injective back := by
            intro a b e
            apply inj i
            apply Fin.ext
            have he := congrArg Fin.val e
            change H-1-(active i a).val = H-1-(active i b).val at he
            have := (active i a).isLt
            have := (active i b).isLt
            omega
          simpa using Fintype.card_le_of_injective back hb
        have ex : ∑ h, (w i (active i h)-1) ≤ E i := calc
          _ = ∑ j ∈ univ.image (active i), (w i j - 1) := (sum_image (inj i).injOn).symm
          _ ≤ ∑ j, (w i j - 1) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ ≤ E i := excess i
        have htotal : (∑ h, V i h) ≤ 2 * E i := calc
          _ ≤ ∑ h, ((w i (active i h) - 1) + 1) := by
            apply sum_le_sum
            intro h _
            rw [Nat.sub_add_cancel (hw i _)]
            exact hv i h
          _ = (∑ h, (w i (active i h)-1)) + K i := by rw [sum_add_distrib]; simp
          _ ≤ 2 * E i := by omega
        have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (K i) => (1:ℝ))
          (fun h => √(V i h : ℝ))
        simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_sqrt (Nat.cast_nonneg _),
          card_univ,Fintype.card_fin] at cs
        refine le_trans cs ?_
        have hsize' : (K i : ℝ) ≤ (min (E i) H : ℕ) := by exact_mod_cast hsize
        have htotal' : (∑ h, (V i h : ℝ)) ≤ 2 * E i := by exact_mod_cast htotal
        refine (mul_le_mul hsize' htotal' (by positivity) (by positivity)).trans_eq ?_
        unfold d
        ring
      change (∑ i, S i)^2 ≤ 4 * (∑ i, d i)
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      nlinarith only [one 0,one 1,sq_nonneg (S 0 - S 1)]


    intro score Φ D har factor
    let keep := fun (i : Fin 2) (j : Fin H) => if total then H-j.val ≤ E i else 2 ≤ u i j
    let K := fun i => Fintype.card {j // keep i j}
    let idx := fun i => (Fintype.equivFin {j // keep i j}).symm
    let active := fun i (h : Fin (K i)) => (idx i h).val
    have inj (i) : Function.Injective (active i) := fun _ _ he =>
      (idx i).injective (Subtype.ext he)
    have schedule (i j) : (∃ h, active i h = j) ↔ keep i j := by
      constructor
      · rintro ⟨h,rfl⟩
        exact (idx i h).property
      · intro hj
        obtain ⟨h,hh⟩ := (idx i).surjective ⟨j,hj⟩
        exact ⟨h,congrArg Subtype.val hh⟩
    refine ⟨K,active,inj,schedule,?_⟩
    intro w hw mono cap
    by_cases mode : total = true
    · have sch : ∀ i j, (∃ h, active i h = j) ↔ H-j.val ≤ E i := by
        simpa only [keep,if_pos mode] using schedule
      rw [if_pos mode] at cap
      unfold factor
      rw [if_pos mode]
      exact caps H hH E w hw mono cap K active inj sch
    rw [if_neg mode] at cap
    have sch : ∀ i j, (∃ h, active i h = j) ↔ 2 ≤ u i j := by
      simpa only [keep,if_neg mode] using schedule
    constructor
    · intro i j miss
      have := mt (sch i j).mpr (show ¬ ∃ h, active i h = j from fun ⟨h,hh⟩ => miss h hh)
      exact (cap i j).trans (Nat.le_of_lt_succ (not_le.mp this))
    intro V hv0
    let A := fun i h => u i (active i h)
    have ha (i h) : 2 ≤ A i h := (sch i _).mp ⟨h,rfl⟩
    have hv (i h) : V i h ≤ A i h := (hv0 i h).trans (cap i _)
    have hp : 0 ≤ Φ := Nat.cast_nonneg _
    have hprof (i h) : ((A i h:ℝ)-1) * ((H-(active i h).val : ℕ):ℝ)^2 ≤ Φ := by
      have p : score (i, active i h) ≤ univ.sup score := le_sup (f := score) (mem_univ _)
      change (A i h - 1) * (H - (active i h).val)^2 ≤ _ at p
      have c := (Nat.cast_le (α := ℝ)).mpr p
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (show 1 ≤ A i h from le_trans (by decide) (ha _ _)),Nat.cast_one] at c
      exact c
    let S := fun i => ∑ h, √(V i h : ℝ)
    clear caps
    let j := fun i h => H-1-(active i h).val
    have side (i) : S i ≤ har * √(2*Φ) := by
      have ij : Function.Injective (j i) := by
        intro a b e
        apply inj i
        apply Fin.ext
        unfold j at e
        have := (active i a).isLt
        have := (active i b).isLt
        omega
      have sub : univ.image (j i) ⊆ range H := by
        intro k hk
        obtain ⟨h,_,rfl⟩ := mem_image.mp hk
        rw [mem_range]
        unfold j
        have := (active i h).isLt
        omega
      let g := fun n : ℕ => 1 / ((n:ℝ)+1) * √(2*Φ)
      have bound (h) : √(V i h : ℝ) ≤ g (j i h) := by
        have d : 0 < (j i h:ℝ) + 1 := by positivity
        have eq : H - (active i h).val = j i h + 1 := by
          unfold j
          have := (active i h).isLt
          omega
        have maxh := hprof i h
        rw [eq, Nat.cast_add, Nat.cast_one] at maxh
        have au : (2:ℝ) ≤ A i h := by exact_mod_cast ha i h
        have vu : (V i h:ℝ) ≤ A i h := by exact_mod_cast hv i h
        unfold g
        rw [one_div, inv_mul_eq_div]
        apply (le_div_iff₀ d).mpr
        apply (sq_le_sq₀ (by positivity) (by positivity)).mp
        rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
        calc
          _ ≤ 2*((A i h:ℝ)-1)*((j i h:ℝ)+1)^2 :=
            mul_le_mul_of_nonneg_right (by linarith only [au,vu]) (sq_nonneg _)
          _ ≤ _ := by linarith only [maxh]
      unfold har
      rw [sum_mul]
      calc
        S i ≤ ∑ h, g (j i h) := sum_le_sum (fun h _ => bound h)
        _ = ∑ n ∈ univ.image (j i), g n := (sum_image ij.injOn).symm
        _ ≤ ∑ n ∈ range H, g n :=
          sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => by unfold g; positivity)
    unfold factor
    rw [if_neg mode,Fin.sum_univ_two]
    change (S 0 + S 1)^2 ≤ _
    calc
      _ ≤ (2 * (har * √(2*Φ)))^2 := by
        apply pow_le_pow_left₀ (by unfold S; positivity) _ 2
        rw [two_mul]
        exact add_le_add (side 0) (side 1)
      _ = 8 * har^2 * Φ := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
        ring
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
    clear confidence regret stages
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
  have run {Names : Type} : let Xplan := Names → ℝ
      let visible := fun (B : Set (Option Names × Finset Names)) =>
        {x : Xplan | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2,x e) = b.1.elim (1:ℝ) x}
      ∃ select : Set (Option Names × Finset Names) → (Xplan → ℝ) → Xplan,
      ∀ {N : Type} (T H : ℕ) (hH : 0 < H) (hT : 0 < T) (δ m κ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (hm : 1 ≤ m) (nodes : ℕ → Finset N) (up : N → N)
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
      (K : Fin 2 → ℕ) (active : (i : Fin 2) → Fin (K i) → Fin H)
      (complement : ∀ x, cost false x = 1 - cost true x) (inj : ∀ i, Function.Injective (active i))
      (name : ∀ i, D i → Names) (hn : ∀ i, Function.Injective (name i))
      (leaf₀ : ↥(nodes H)),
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
        (
        (∀ i, (∃ h, (active i h).val+1 = H) ∨
          skip (i==1) (H-1)) →
        (∀ i (j : Fin H), (∀ h, active i h ≠ j) →
          (∃ cst, ∀ x ∈ nodes (j.val+1), cost (i==1) x = cst) ∨
          skip (i==1) j.val) →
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
      let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
      let L := log (4+2*(T:ℝ)/m)
      m ≤ 4*I → 1 ≤ κ → κ ≤ √(I/L) →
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
      let ok := fun i ω => ∀ h, m * (V i ω h:ℝ) ≤ T
      let C := √2*(6*L+7)+L+√(8*I*L)+4*κ*L+14*√2*I/κ+√(I/2)
      let Γ := if κ = 1 then 48 * I else 48 * √(I * L)
      ((∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + inc i ω t e) ∧
      (∀ i ω t, t ≤ T → ∀ x ∈ Q i, F i ω t (q i ω t) ≤ F i ω t x)) ∧
      (∀ i ω h, V i ω h ≤ width (i==1) (active i h).val) ∧
      (∑ ω, w ω = 1) ∧
      ((∀ i ω, avg i ω ∈ Q i) ∧ (∀ ω, (T:ℝ) * gap ω = ∑ i, Reg i ω) ∧
      (m = 1 → ∀ i ω, ok i ω) ∧
      (κ = 1 → C ≤ 48 * I) ∧ (κ = √(I/L) → C ≤ 48 * √(I*L)) ∧
      ∃ bad : Fin 2 → Ω → Bool,
        (∀ i, (∑ ω, if bad i ω then w ω else 0) ≤
          (2 * (H:ℝ) * T * (2*(T:ℝ)+1) + 1) * exp (-I)) ∧
        (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ ∧
        (∀ i ω, bad i ω = false → ok i ω → Reg i ω ≤ C * ∑ h, √((T:ℝ)*V i ω h)) ∧
        (κ = 1 ∨ κ = √(I/L) → ∀ ω, bad 0 ω = false → bad 1 ω = false →
          (∀ i, ok i ω → Reg i ω ≤ Γ * ∑ h, √((T:ℝ)*V i ω h)) ∧
          (ok 0 ω → ok 1 ω → gap ω ≤ Γ / √(T:ℝ) * ∑ i, ∑ h, √(V i ω h:ℝ)))) ∧
      (m = 1 → κ = 1 ∨ κ = √(I/L) →
      let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
      (∑ ω, if Γ / √(T:ℝ) * (∑ i, ∑ h, √(V i ω h:ℝ)) < gap ω then w ω else 0) ≤ δ ∧
      ∀ A : (i : Fin 2) → Fin (K i) → ℕ,
      (∀ i h, 2 ≤ A i h) → (∀ i ω h, V i ω h ≤ A i h) →
      ∀ ε : ℝ, 0 < ε →
      ((∀ Φ : ℝ, 0 ≤ Φ →
          (∀ i h, ((A i h:ℝ)-1) * ((H-(active i h).val : ℕ):ℝ)^2 ≤ Φ) →
          8 * Γ^2 * har^2 * Φ / ε^2 ≤ T →
          (∑ ω, if ε < gap ω then w ω else 0) ≤ δ) ∧
       (∀ E : Fin 2 → ℕ, (∀ i, ∑ h, (A i h - 1) ≤ E i) →
          4 * Γ^2 * (∑ i, (E i:ℝ) * (min (E i) H : ℕ)) / ε^2 ≤ T →
          (∑ ω, if ε < gap ω then w ω else 0) ≤ δ)))) := by
    clear confidence regret stages transfer
    have bound : ∀ {N E : Type} [Fintype E] [DecidableEq E] (T H : ℕ) (hH : 0 < H) (hT : 0 < T) (δ m κ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (hm : 1 ≤ m) (nodes : ℕ → Finset N) (up : N → N)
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
        (K : Fin 2 → ℕ) (active : (i : Fin 2) → Fin (K i) → Fin H)
        (complement : ∀ x, cost false x = 1 - cost true x) (inj : ∀ i, Function.Injective (active i))
        (project : (i : Fin 2) → (D (i == 1) → ℝ) → Fin (K i) × E → ℝ)
        (label : (i : Fin 2) → Fin (K i) → N → E)
        (ix : (i : Fin 2) → ↥(nodes H) → Option (Fin (K i) × E))
        (leaf₀ : ↥(nodes H))
        (plans : (i : Bool) → ℕ → (Fin T → Option ↥(nodes H)) → D i → ℝ),
        let menu := fun i x => univ.filter (fun e => own i e = x)
        let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
        let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                               ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
        let policyA := fun i (u : D i → ℝ) e =>
          if base i u (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ)
          else u e / base i u (own i e)
        let χ : ℕ → N → ℝ := Nat.rec (motive := fun _ => N → ℝ) c
          (fun _ prev z => prev (up z) * c z)
        let _law := fun (q : ∀ i, D i → ℝ) =>
          Nat.rec (motive := fun _ => N → ℝ) c (fun _ prev z =>
            prev (up z) * policyA false (q false) (act false z) * policyA true (q true) (act true z) * c z)
        let _ownmass := fun i (u : D i → ℝ) (t : ℕ) z => if t=0 then 1 else u (act i z)
        let Z := ↥(nodes H)
        let S := Fin T → Option Z
        let Q := fun i => project i '' U (i == 1)
        let chance := fun y : Z => χ H y.val
        let d := fun i h => (active i h).val + 1
        let path := fun i h (y : Z) => (up^[H-d i h]) y.val
        let pick := fun i h y => label i h (path i h y)
        let loss := fun i h y => cost (i == 1) (path i h y)
        (∀ i e, (∃ d, ∀ u ∈ U (i==1), project i u e = u d) ∨
          ∃ k ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ U (i==1), project i u e = k) →
        (∀ i u, u ∈ U (i == 1) → ∀ h, ∀ x ∈ nodes (d i h),
           project i u (h,label i h x) = u (act (i == 1) x)) →
        (∀ i u, u ∈ U (i == 1) → ∀ y : Z,
           (ix i y).elim (1:ℝ) (project i u) = u (act (i == 1) y.val)) →
        (∀ i (j : Fin H), (∀ h, active i h ≠ j) →
           (∃ cst, ∀ x ∈ nodes (j.val+1), cost (i==1) x = cst) ∨
           (∀ u ∈ U (i==1), ∀ b ∈ U (i==1), ∀ x ∈ nodes (j.val+1), u (act (i==1) x) = b (act (i==1) x))) →
        (∀ i t, t ≤ T → ∀ σ, plans i t σ ∈ U i) →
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
        ∀ n : (i : Fin 2) → Ω → ℕ → Fin (K i) × E → ℝ,
        (∀ i ω e, n i ω 0 e = 0) →
        let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
        let L := log (4+2*(T:ℝ)/m)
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
        let avg := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • q i ω t.val
        let gap := fun ω => sSup ((fun u => J u (avg 1 ω)) '' Q 0) - sInf (J (avg 0 ω) '' Q 1)
        let R := fun i ω (u : Fin (K i) × E → ℝ) =>
          ∑ t ∈ range T, ∑ h, ∑ e, (q i ω t (h,e) - u (h,e))*v false i ω t (h,e)
        let Reg := fun i ω => sSup ((R i ω) '' Q i)
        let ok := fun i ω => ∀ h, m * (V i ω h:ℝ) ≤ T
        let C := √2*(6*L+7)+L+√(8*I*L)+4*κ*L+14*√2*I/κ+√(I/2)
        let Γ := if κ = 1 then 48 * I else 48 * √(I * L)
        m ≤ 4*I → 1 ≤ κ → κ ≤ √(I/L) →
        (∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + inc i ω t e) →
        (∀ i ω t, t ≤ T → ∀ x ∈ Q i, F i ω t (q i ω t) ≤ F i ω t x) →
        (∑ ω, w ω = 1) ∧
        ((∀ i ω, avg i ω ∈ Q i) ∧ (∀ ω, (T:ℝ) * gap ω = ∑ i, Reg i ω) ∧
        (m = 1 → ∀ i ω, ok i ω) ∧
        (κ = 1 → C ≤ 48 * I) ∧ (κ = √(I/L) → C ≤ 48 * √(I*L)) ∧
        ∃ bad : Fin 2 → Ω → Bool,
          (∀ i, (∑ ω, if bad i ω then w ω else 0) ≤
            (2 * (H:ℝ) * T * (2*(T:ℝ)+1) + 1) * exp (-I)) ∧
          (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ ∧
          (∀ i ω, bad i ω = false → ok i ω → Reg i ω ≤ C * ∑ h, √((T:ℝ)*V i ω h)) ∧
          (κ = 1 ∨ κ = √(I/L) → ∀ ω, bad 0 ω = false → bad 1 ω = false →
            (∀ i, ok i ω → Reg i ω ≤ Γ * ∑ h, √((T:ℝ)*V i ω h)) ∧
            (ok 0 ω → ok 1 ω → gap ω ≤ Γ / √(T:ℝ) * ∑ i, ∑ h, √(V i ω h:ℝ)))) ∧
        (m = 1 → κ = 1 ∨ κ = √(I/L) →
        let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
        (∑ ω, if Γ / √(T:ℝ) * (∑ i, ∑ h, √(V i ω h:ℝ)) < gap ω then w ω else 0) ≤ δ ∧
        ∀ A : (i : Fin 2) → Fin (K i) → ℕ,
        (∀ i h, 2 ≤ A i h) → (∀ i ω h, V i ω h ≤ A i h) →
        ∀ ε : ℝ, 0 < ε →
        ((∀ Φ : ℝ, 0 ≤ Φ →
            (∀ i h, ((A i h:ℝ)-1) * ((H-(active i h).val : ℕ):ℝ)^2 ≤ Φ) →
            8 * Γ^2 * har^2 * Φ / ε^2 ≤ T →
            (∑ ω, if ε < gap ω then w ω else 0) ≤ δ) ∧
         (∀ E : Fin 2 → ℕ, (∀ i, ∑ h, (A i h - 1) ≤ E i) →
            4 * Γ^2 * (∑ i, (E i:ℝ) * (min (E i) H : ℕ)) / ε^2 ≤ T →
            (∑ ω, if ε < gap ω then w ω else 0) ≤ δ))) := by
      have model {N E : Type} [Fintype E] [DecidableEq E] (T H : ℕ) (hH : 0 < H) (nodes : ℕ → Finset N) (up : N → N)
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
          (K : Fin 2 → ℕ) (active : (i : Fin 2) → Fin (K i) → Fin H)
          (complement : ∀ x, cost false x = 1 - cost true x) (inj : ∀ i, Function.Injective (active i))
          (project : (i : Fin 2) → (D (i == 1) → ℝ) → Fin (K i) × E → ℝ)
          (label : (i : Fin 2) → Fin (K i) → N → E)
          (ix : (i : Fin 2) → ↥(nodes H) → Option (Fin (K i) × E))
          (leaf₀ : ↥(nodes H))
          (plans : (i : Bool) → ℕ → (Fin T → Option ↥(nodes H)) → D i → ℝ) :
          let menu := fun i x => univ.filter (fun e => own i e = x)
          let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
          let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                                 ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
          let policyA := fun i (u : D i → ℝ) e =>
            if base i u (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ)
            else u e / base i u (own i e)
          let χ : ℕ → N → ℝ := Nat.rec (motive := fun _ => N → ℝ) c
            (fun _ prev z => prev (up z) * c z)
          let _law := fun (q : ∀ i, D i → ℝ) =>
            Nat.rec (motive := fun _ => N → ℝ) c (fun _ prev z =>
              prev (up z) * policyA false (q false) (act false z) * policyA true (q true) (act true z) * c z)
          let _ownmass := fun i (u : D i → ℝ) (t : ℕ) z => if t=0 then 1 else u (act i z)
          let Z := ↥(nodes H)
          let S := Fin T → Option Z
          let Q := fun i => project i '' U (i == 1)
          let chance := fun y : Z => χ H y.val
          let d := fun i h => (active i h).val + 1
          let path := fun i h (y : Z) => (up^[H-d i h]) y.val
          let pick := fun i h y => label i h (path i h y)
          let loss := fun i h y => cost (i == 1) (path i h y)
          (∀ i u, u ∈ U (i == 1) → ∀ e, project i u e ∈ Set.Icc (0:ℝ) 1) →
          (∀ i u, u ∈ U (i == 1) → ∀ h, ∀ x ∈ nodes (d i h),
             project i u (h,label i h x) = u (act (i == 1) x)) →
          (∀ i u, u ∈ U (i == 1) → ∀ y : Z,
             (ix i y).elim (1:ℝ) (project i u) = u (act (i == 1) y.val)) →
          (∀ i (j : Fin H), (∀ h, active i h ≠ j) →
             (∃ cst, ∀ x ∈ nodes (j.val+1), cost (i==1) x = cst) ∨
             (∀ u ∈ U (i==1), ∀ b ∈ U (i==1), ∀ x ∈ nodes (j.val+1), u (act (i==1) x) = b (act (i==1) x))) →
          (∀ i t, t ≤ T → ∀ σ, plans i t σ ∈ U i) →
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
          (∀ u ∈ Q 0, ∀ b ∈ Q 1,
            ∑ y, chance y * (ix 0 y).elim (1:ℝ) u * (ix 1 y).elim (1:ℝ) b = 1) ∧
          (∀ i, ∀ x ∈ Q i, ∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
          (∀ i ω t, t ≤ T → q i ω t ∈ Q i) ∧
          (∀ i ω t, t < T → ∀ h, 0 ≤ z i ω t h ∧ z i ω t h ≤ 1) ∧
          (∀ i ω t, t < T → ∀ e,
             0 ≤ v false i ω t e ∧ v false i ω t e ≤ v true i ω t e ∧ v true i ω t e ≤ 1) ∧
          (∀ i ω t, t < T → ∀ x ∈ Q i, ∀ h, ∑ e, x (h,e)*v true i ω t (h,e) = 1) ∧
          (∀ ω, 0 < w ω) ∧ (∑ ω, w ω = 1) ∧
          (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ r < t, hist r ω = hist r η ∧
             ∀ i, ∀ h, a i ω r h = a i η r h ∧ z i ω r h = z i η r h) ∧
          (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ i k e,
             q i ω t e = q i η t e ∧ v k i ω t e = v k i η t e) ∧
          (∀ t < T, ∀ σ : S, ∀ F : Z → ℝ,
             (∑ ω with hist t ω = σ, w ω * F (draw t ω.val)) =
             (∑ ω with hist t ω = σ, w ω) * ∑ y, P t σ y * F y) ∧
          (∀ i k h e t, t < T → ∀ σ,
             (∑ ω with hist t ω = σ, w ω * (if a i ω t h = e then (if k then (1:ℝ) else z i ω t h) else 0)) =
             ∑ ω with hist t ω = σ, w ω * (q i ω t (h,e) * v k i ω t (h,e))) ∧
          (∀ ω t, t < T → ∀ u ∈ Q 0, lossTot 0 ω t (q 0 ω t) - lossTot 0 ω t u =
            J u (q 1 ω t) - J (q 0 ω t) (q 1 ω t)) ∧
          (∀ ω t, t < T → ∀ u ∈ Q 1, lossTot 1 ω t (q 1 ω t) - lossTot 1 ω t u =
            J (q 0 ω t) (q 1 ω t) - J (q 0 ω t) u) := by
        intro menu base U policyA χ law ownmass Z S Q chance d path pick loss box rep terminal inactive feasible
        have tree :
          (∀ i e, ∃ u ∈ U i, u e = 1) ∧
              (∀ i u, u ∈ U i → (∀ e, 0 ≤ policyA i u e ∧ u e = base i u (own i e) * policyA i u e) ∧
                 (∀ x, (∑ e ∈ menu i x, policyA i u e) = 1)) ∧
              ∀ q : ∀ i, D i → ℝ, (∀ i, q i ∈ U i) →
              (∀ t ≤ H, (∑ z ∈ nodes t, law q t z) = 1 ∧
                 ∀ z ∈ nodes t, 0 ≤ law q t z ∧ law q t z =
                   χ t z * ownmass false (q false) t z * ownmass true (q true) t z) ∧
              (∀ t ≤ H, ∀ z ∈ nodes t,
                 (∑ ω ∈ nodes H with (up^[H-t]) ω = z, law q H ω) = law q t z) ∧
              (∀ t ≤ H, ∀ f : N → ℝ,
                 (∑ ω ∈ nodes H, law q H ω * f ((up^[H-t]) ω)) =
                 ∑ z ∈ nodes t, law q t z * f z) ∧
              ∀ t < H, ∀ i,
                let r := fun z => χ (t+1) z * q (!i) (act (!i) z)
                let p := fun e => ∑ z ∈ nodes (t+1) with act i z = e, r z
                let ℓ := fun e => ∑ z ∈ nodes (t+1) with act i z = e, r z * cost i z
                (∀ e, 0 ≤ ℓ e ∧ ℓ e ≤ p e ∧ p e ≤ 1) ∧
                (∀ u ∈ U i, (∑ z ∈ nodes (t+1), u (act i z) * r z) = 1 ∧
                             (∑ e, u e * p e) = 1 ∧
                    ∀ z ∈ nodes (t+1), (∑ ω ∈ nodes H with (up^[H-(t+1)]) ω = z,
                      law (Function.update q i u) H ω) = u (act i z) * r z) ∧
                (∀ e, (∑ z ∈ nodes (t+1) with act i z = e, law q (t+1) z) = q i e * p e ∧
                      (∑ z ∈ nodes (t+1) with act i z = e, law q (t+1) z * cost i z) = q i e * ℓ e) ∧
                (∀ z ∈ nodes (t+1),
                   (∑ ω ∈ nodes H with (up^[H-(t+1)]) ω = z, law q H ω) = q i (act i z) * r z) := by

            have mem (i x e) : e ∈ menu i x ↔ own i e = x := by simp [menu]
            have size (i x) : 0 < ((menu i x).card:ℝ) := by
              obtain ⟨e,he⟩ := hmenu i x
              exact_mod_cast card_pos.mpr (show (menu i x).Nonempty from ⟨e,(mem i x e).mpr he⟩)
            have mpos (i) (u : D i → ℝ) (hu : ∀ e, 0 ≤ u e) (x) : 0 ≤ base i u x := by
              unfold base
              cases par i x with
              | none => exact zero_le_one
              | some e => exact hu e
            have compat (i) (u v : D i → ℝ) (x)
                (agree : ∀ a, dep i (own i a) < dep i x → u a = v a) : base i u x = base i v x := by
              unfold base
              cases hp : par i x with
              | none => rfl
              | some a => exact agree a (hpar i x a hp)
            have extend (i n) (hn : n ≤ H) (u : D i → ℝ) (hu : ∀ a, 0 ≤ u a)
                (flow : ∀ x, dep i x < n → (∑ a ∈ menu i x, u a) = base i u x) :
                ∃ v ∈ U i, ∀ e, dep i (own i e) < n → v e = u e := by
              have grow (k : ℕ) (hk : n ≤ k) :
                  ∃ v : D i → ℝ, (∀ a, 0 ≤ v a) ∧
                    (∀ x, dep i x < k → (∑ a ∈ menu i x, v a) = base i v x) ∧
                    (∀ e, dep i (own i e) < n → v e = u e) := by
                induction k, hk using Nat.le_induction with
                | base => exact ⟨u,hu,flow,fun _ _ => rfl⟩
                | succ k hk ih =>
                  obtain ⟨v,hv,fv,eq⟩ := ih
                  let w := fun a => if dep i (own i a) < k then v a
                      else base i v (own i a) / (menu i (own i a)).card
                  have old (a) (ha : dep i (own i a) < k) : w a = v a := if_pos ha
                  refine ⟨w,?_,?_,fun a ha => (old a (ha.trans_le hk)).trans (eq a ha)⟩
                  · intro a
                    unfold w
                    split
                    · exact hv a
                    · exact div_nonneg (mpos i v hv _) (size i _).le
                  · intro x hx
                    rw [compat i w v x (fun a ha => old a (ha.trans_le (Nat.lt_succ_iff.mp hx)))]
                    by_cases h : dep i x < k
                    · rw [← fv x h]
                      apply sum_congr rfl
                      intro a ha
                      exact old a (by rwa [(mem i x a).mp ha])
                    · calc
                        _ = ∑ _a ∈ menu i x, base i v x / (menu i x).card := by
                          refine sum_congr rfl fun a ha => ?_
                          simp only [w,(mem i x a).mp ha,if_neg h]
                        _ = _ := by
                          rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size i x).ne']
              obtain ⟨v,hv,fv,ev⟩ := grow H hn
              exact ⟨v, ⟨hv,fun x => fv x (hdep i x)⟩, ev⟩
            have witness (i) (e : D i) : ∃ u ∈ U i, u e = 1 := by
              have aux (n : ℕ) : ∀ a : D i, dep i (own i a) = n → ∃ u ∈ U i, u a = 1 := by
                induction n using Nat.strong_induction_on with
                | h n ih =>
                  intro a ha
                  let x := own i a
                  have dx : dep i x = n := ha
                  have prev : ∃ v ∈ U i, base i v x = 1 := by
                    unfold base
                    cases px : par i x with
                    | none =>
                      obtain ⟨v,hv,_⟩ := extend i 0 (Nat.zero_le H) (fun _ => 0)
                        (fun _ => le_rfl) (fun _ h => False.elim (Nat.not_lt_zero _ h))
                      exact ⟨v,hv,rfl⟩
                    | some b =>
                      obtain ⟨v,hv,eb⟩ := ih _ ((hpar i x b px).trans_eq dx) b rfl
                      exact ⟨v,hv,eb⟩
                  obtain ⟨v,hv,ef⟩ := prev
                  let w := fun b => if own i b = x then (if b = a then (1:ℝ) else 0) else v b
                  have nn (b) : 0 ≤ w b := by
                    unfold w
                    split_ifs <;> first | exact hv.1 b | norm_num
                  have old (b) (h : dep i (own i b) < n) : w b = v b := by
                    have ne : own i b ≠ x := fun eq => by rw [eq,dx] at h; exact lt_irrefl _ h
                    exact if_neg ne
                  have fw (y) (hy : dep i y < n+1) : ∑ b ∈ menu i y, w b = base i w y := by
                    rw [compat i w v y (fun b hb => old b (hb.trans_le (Nat.lt_succ_iff.mp hy)))]
                    by_cases ey : y = x
                    · subst y
                      rw [ef]
                      have ma : a ∈ menu i x := (mem i x a).mpr rfl
                      rw [sum_eq_single_of_mem a ma]
                      · simp [w,x]
                      · intro b hb ne
                        simp [w,(mem i x b).mp hb,ne]
                    · rw [← hv.2 y]
                      exact sum_congr rfl fun b hb => if_neg (by rwa [(mem i y b).mp hb])
                  obtain ⟨u,hu,eq⟩ := extend i (n+1) (by exact Nat.succ_le_of_lt (ha ▸ hdep i (own i a))) w nn fw
                  exact ⟨u,hu,by rw [eq a (by omega)]; simp [w,x]⟩
              exact aux _ e rfl
            have realize (i) (u : D i → ℝ) (hu : u ∈ U i) :
                (∀ e, 0 ≤ policyA i u e ∧ u e = base i u (own i e) * policyA i u e) ∧
                (∀ x, (∑ e ∈ menu i x, policyA i u e) = 1) := by
              constructor
              · intro a
                unfold policyA
                by_cases h : base i u (own i a) = 0
                · rw [if_pos h,h,zero_mul]
                  have le := single_le_sum (f:=u) (fun b _ => hu.1 b) ((mem i (own i a) a).mpr rfl)
                  rw [hu.2,h] at le
                  exact ⟨one_div_nonneg.mpr (size i _).le,le_antisymm le (hu.1 a)⟩
                · rw [if_neg h,mul_div_cancel₀ _ h]
                  exact ⟨div_nonneg (hu.1 a) (mpos i u hu.1 _),rfl⟩
              · intro x
                by_cases h : base i u x = 0
                · calc
                    _ = ∑ _e ∈ menu i x, 1 / ((menu i x).card:ℝ) := by
                      refine sum_congr rfl fun a ha => ?_
                      simp [policyA,(mem i x a).mp ha,h]
                    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size i x).ne']
                · calc
                    _ = ∑ e ∈ menu i x, u e / base i u x := by
                      refine sum_congr rfl fun a ha => ?_
                      simp [policyA,(mem i x a).mp ha,h]
                    _ = _ := by rw [← sum_div,hu.2,div_self h]
            refine ⟨witness,realize,?_⟩
            have factor (q : ∀ i, D i → ℝ) (hq : ∀ i, q i ∈ U i)
                (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
                law q t z = χ t z * ownmass false (q false) t z * ownmass true (q true) t z := by
              induction t generalizing z with
              | zero =>
                change c z = c z * _ * _
                simp [ownmass]
              | succ t ih =>
                have hy := hprev t ht z hz
                have step (i) :
                    q i (act i z) = ownmass i (q i) t (up z) * policyA i (q i) (act i z) := by
                  have eq := ((realize i (q i) (hq i)).1 (act i z)).2
                  rw [hlegal t ht z hz i] at eq
                  have prev : base i (q i) (obs i (up z)) = ownmass i (q i) t (up z) := by
                    unfold base ownmass
                    rw [hrec t ht _ hy i]
                    split <;> rfl
                  rwa [prev] at eq
                change law q t (up z) * policyA false (q false) (act false z) *
                  policyA true (q true) (act true z) * c z =
                  χ t (up z) * c z * q false (act false z) * q true (act true z)
                rw [ih (by omega) _ hy, step false, step true]
                ring
            have one (q : ∀ i, D i → ℝ) (hq : ∀ i, q i ∈ U i)
                (t : ℕ) (ht : t < H) (y) (hy : y ∈ nodes t) :
                ∑ z ∈ nodes (t+1) with up z = y, law q (t+1) z = law q t y := by
              let B := (nodes (t+1)).filter fun z => up z = y
              have memA (i) (z) (hz : z ∈ B) : act i z ∈ menu i (obs i y) := by
                obtain ⟨hz',eq⟩ := mem_filter.mp hz
                exact (mem i _ _).mpr ((hlegal t ht _ hz' i).trans (congrArg (obs i) eq))
              let S := (menu false (obs false y)) ×ˢ (menu true (obs true y))
              let pair := fun z => (act false z,act true z)
              have projects (z) (hz : z ∈ B) : pair z ∈ S :=
                mem_product.mpr ⟨memA false z hz,memA true z hz⟩
              let f := fun p : D false × D true =>
                law q t y * policyA false (q false) p.1 * policyA true (q true) p.2
              have group (p) (hp : p ∈ S) : (∑ z ∈ B with pair z = p, law q (t+1) z) = f p := by
                obtain ⟨a,b⟩ := p
                obtain ⟨ha,hb⟩ := mem_product.mp hp
                have cp : (∑ z ∈ B with pair z = (a,b), c z) = 1 := by
                  simpa only [B,pair,filter_filter,Prod.mk.injEq] using
                    kernel t ht y hy a b ((mem false _ _).mp ha) ((mem true _ _).mp hb)
                calc
                  _ = f (a,b) * ∑ z ∈ B with pair z = (a,b), c z := by
                    rw [mul_sum]
                    apply sum_congr rfl
                    intro z hz
                    have yz := (mem_filter.mp (mem_filter.mp hz).1).2
                    obtain ⟨az,bz⟩ := Prod.mk.inj (mem_filter.mp hz).2
                    change law q t (up z) * policyA false (q false) (act false z) *
                      policyA true (q true) (act true z) * c z = _
                    rw [yz,az,bz]
                  _ = f (a,b) := by rw [cp,mul_one]
              rw [← sum_fiberwise_of_maps_to projects]
              refine (sum_congr rfl group).trans ?_
              unfold S
              rw [sum_product]
              simp only [← mul_sum,(realize true _ (hq true)).2, (realize false _ (hq false)).2,
                mul_one]
            have pull (q : ∀ i, D i → ℝ) (hq : ∀ i, q i ∈ U i)
                (t : ℕ) (ht : t < H) (f : N → ℝ) :
                ∑ z ∈ nodes (t+1), law q (t+1) z * f (up z) = ∑ y ∈ nodes t, law q t y * f y := by
              rw [← sum_fiberwise_of_maps_to (hprev t ht)]
              apply sum_congr rfl
              intro y hy
              rw [← one q hq t ht y hy, sum_mul]
              refine sum_congr rfl fun z hz => ?_
              rw [(mem_filter.mp hz).2]
            have norm (q : ∀ i, D i → ℝ) (hq : ∀ i, q i ∈ U i)
                (t : ℕ) (ht : t ≤ H) : ∑ z ∈ nodes t, law q t z = 1 := by
              induction t with
              | zero => exact init
              | succ t ih =>
                simpa only [mul_one] using (pull q hq t ht (fun _ => 1)).trans
                  (by simpa only [mul_one] using ih (by omega))
            have prefixLaw (q : ∀ i, D i → ℝ) (hq : ∀ i, q i ∈ U i) (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
                ∑ ω ∈ nodes H with (up^[H-t]) ω = z, law q H ω = law q t z := by
              have aux (k : ℕ) (hk : t ≤ k) (le : k ≤ H) :
                  ∑ ω ∈ nodes k, law q k ω * (if (up^[k-t]) ω = z then 1 else 0) = law q t z := by
                induction k, hk using Nat.le_induction with
                | base => simp [hz]
                | succ k hk ih =>
                  rw [show k+1-t=(k-t)+1 by omega]
                  simp only [Function.iterate_succ_apply]
                  exact (pull q hq k le (fun y => if (up^[k-t]) y = z then 1 else 0)).trans
                    (ih (by omega))
              simpa only [sum_filter,mul_ite,mul_one,mul_zero] using aux H ht le_rfl
            intro q hq
            have mapPrefix (t : ℕ) (ht : t ≤ H) (f : N → ℝ) :
                ∑ ω ∈ nodes H, law q H ω * f ((up^[H-t]) ω) = ∑ z ∈ nodes t, law q t z * f z := by
              have memAt (k : ℕ) (hk : t ≤ k) (le : k ≤ H) (w) (hw : w ∈ nodes k) :
                  (up^[k-t]) w ∈ nodes t := by
                induction k, hk using Nat.le_induction generalizing w with
                | base => simpa using hw
                | succ k hk ih =>
                  rw [show k+1-t=(k-t)+1 by omega,Function.iterate_succ_apply]
                  exact ih (by omega) _ (hprev k le w hw)
              rw [← sum_fiberwise_of_maps_to (memAt H ht le_rfl)]
              apply sum_congr rfl
              intro z hz
              rw [← prefixLaw q hq t ht z hz,sum_mul]
              refine sum_congr rfl fun ω hw => ?_
              rw [(mem_filter.mp hw).2]
            have cn (t z) : 0 ≤ χ t z := by
              induction t generalizing z with
              | zero => exact hc z
              | succ t ih => exact mul_nonneg (ih (up z)) (hc z)
            have mn (i t z) : 0 ≤ ownmass i (q i) t z := by
              unfold ownmass
              split
              · exact zero_le_one
              · exact (hq i).1 _
            refine ⟨fun t ht => ⟨norm q hq t ht, fun z hz => ⟨?_,factor q hq t ht z hz⟩⟩,prefixLaw q hq,mapPrefix,?_⟩
            · rw [factor q hq t ht z hz]
              exact mul_nonneg (mul_nonneg (cn t z) (mn false _ _)) (mn true _ _)
            intro t ht i r p ℓ
            have rn (z : N) : 0 ≤ r z := mul_nonneg (cn (t+1) z) ((hq (!i)).1 _)
            have cond (z : N) (hz : z ∈ nodes (t+1)) :
                law q (t+1) z = q i (act i z) * r z := by
              rw [factor q hq (t+1) ht z hz]
              unfold r
              cases i
              · change χ (t+1) z * q false (act false z) * q true (act true z) =
                  q false (act false z) * (χ (t+1) z * q true (act true z))
                ring
              · change χ (t+1) z * q false (act false z) * q true (act true z) =
                  q true (act true z) * (χ (t+1) z * q false (act false z))
                ring
            have feasible (u : D i → ℝ) (hu : u ∈ U i) :
                ∀ j, (Function.update q i u) j ∈ U j := by
              intro j
              by_cases ji : j = i
              · subst j
                simpa using hu
              · simpa [ji] using hq j
            have dev (u : D i → ℝ) (hu : u ∈ U i) (z) (hz : z ∈ nodes (t+1)) :
                u (act i z) * r z = law (Function.update q i u) (t+1) z := by
              rw [factor _ (feasible u hu) (t+1) ht z hz]
              unfold r
              cases i
              · simp [ownmass]
                change u (act false z) * (χ (t+1) z * q true (act true z)) = _
                ring
              · simp [ownmass]
                change u (act true z) * (χ (t+1) z * q false (act false z)) = _
                ring
            have plan (u : D i → ℝ) (hu : u ∈ U i) :
                ∑ z ∈ nodes (t+1), u (act i z) * r z = 1 :=
              (sum_congr rfl (dev u hu)).trans (norm _ (feasible u hu) (t+1) ht)
            have grouped (u : D i → ℝ) (hu : u ∈ U i) : ∑ e, u e * p e = 1 := by
              rw [← plan u hu, ← sum_fiberwise (nodes (t+1)) (act i) (fun z => u (act i z) * r z)]
              apply sum_congr rfl
              intro a _
              unfold p
              rw [mul_sum]
              refine sum_congr rfl fun z hz => ?_
              rw [(mem_filter.mp hz).2]
            refine ⟨?_,fun u hu => ⟨plan u hu,grouped u hu,fun z hz =>
              (prefixLaw _ (feasible u hu) _ ht z hz).trans (dev u hu z hz).symm⟩,?_,fun z hz =>
              (prefixLaw q hq _ ht z hz).trans (cond z hz)⟩
            · intro a
              obtain ⟨u,hu,ua⟩ := witness i a
              refine ⟨sum_nonneg fun z _ => mul_nonneg (rn z) (hloss i z).1,
                sum_le_sum (fun z _ => mul_le_of_le_one_right (rn z) (hloss i z).2),?_⟩
              have le := single_le_sum (f := fun b => u b * p b)
                (fun b _ => mul_nonneg (hu.1 b) (sum_nonneg (fun z _ => rn z))) (mem_univ a)
              rwa [grouped u hu,ua,one_mul] at le
            · intro a
              unfold p ℓ
              rw [mul_sum,mul_sum]
              constructor
              · refine sum_congr rfl fun z hz => ?_
                rw [cond z (mem_filter.mp hz).1,(mem_filter.mp hz).2]
              · refine sum_congr rfl fun z hz => ?_
                rw [cond z (mem_filter.mp hz).1,(mem_filter.mp hz).2,mul_assoc]
        have applyTape (leaf₀ : Z)
            (T : ℕ) (K : Fin 2 → ℕ)
            (Q : (i : Fin 2) → Set (Fin (K i) × E → ℝ))
            (ix : (i : Fin 2) → Z → Option (Fin (K i) × E)) (chance : Z → ℝ)
            (pick : (i : Fin 2) → Fin (K i) → Z → E)
            (loss : (i : Fin 2) → Fin (K i) → Z → ℝ)
            (q₀ : (i : Fin 2) → ℕ → (Fin T → Option Z) → Fin (K i) × E → ℝ)
            (v₀ : Bool → (i : Fin 2) → ℕ → (Fin T → Option Z) → Fin (K i) × E → ℝ)
            (feas : ∀ i t, t ≤ T → ∀ σ, q₀ i t σ ∈ Q i)
            (box : ∀ i u, u ∈ Q i → ∀ e, 0 ≤ u e)
            (cn : ∀ z, 0 ≤ chance z)
            (norm : ∀ u ∈ Q 0, ∀ v ∈ Q 1,
              ∑ z, chance z * (ix 0 z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) v = 1) :
            let S := Fin T → Option Z
            let P := fun t (σ : S) z =>
              chance z * (ix 0 z).elim (1:ℝ) (q₀ 0 t σ) * (ix 1 z).elim (1:ℝ) (q₀ 1 t σ)
            (∀ i (k : Bool) h e t, t < T → ∀ σ,
               (∑ z, P t σ z * (if pick i h z = e then (if k then (1:ℝ) else loss i h z) else 0)) =
                 q₀ i t σ (h,e) * v₀ k i t σ (h,e)) →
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
            (∀ ω, 0 < w ω) ∧ (∑ ω, w ω = 1) ∧
            (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ r < t, hist r ω = hist r η ∧
               ∀ i, ∀ h, a i ω r h = a i η r h ∧ z i ω r h = z i η r h) ∧
            (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ i k e,
               q i ω t e = q i η t e ∧ v k i ω t e = v k i η t e) ∧
            (∀ t < T, ∀ σ : S, ∀ F : Z → ℝ,
               (∑ ω with hist t ω = σ, w ω * F (draw t ω.val)) =
               (∑ ω with hist t ω = σ, w ω) * ∑ y, P t σ y * F y) ∧
            (∀ i k h e t, t < T → ∀ σ,
               (∑ ω with hist t ω = σ, w ω * (if a i ω t h = e then (if k then (1:ℝ) else z i ω t h) else 0)) =
               ∑ ω with hist t ω = σ, w ω * (q i ω t (h,e) * v k i ω t (h,e))) := by
          intro S P moment Tape past draw wt Ω w hist a z q v
          have pn (t) (ht : t < T) (σ y) : 0 ≤ P t σ y := by
            have nonneg (i) : 0 ≤ (ix i y).elim (1:ℝ) (q₀ i t σ) := by
              cases ix i y with
              | none => exact zero_le_one
              | some e => exact box i _ (feas i t ht.le σ) e
            exact mul_nonneg (mul_nonneg (cn y) (nonneg 0)) (nonneg 1)
          have ps (t) (ht : t < T) (σ) : (∑ y, P t σ y) = 1 :=
            norm _ (feas 0 t ht.le σ) _ (feas 1 t ht.le σ)
          have pos (x : Tape) : 0 ≤ wt T x :=
            prod_nonneg (fun t ht => pn t (mem_range.mp ht) _ _)
          let C := (Fintype.card Z : ℝ)
          have cp : 0 < C := by have : Nonempty Z := ⟨leaf₀⟩; unfold C; exact_mod_cast (Fintype.card_pos (α:=Z))
          let rep := fun (t : Fin T) (x : Tape) (y : Z) => Function.update x t y
          have old (t : Fin T) (x : Tape) (y) (r : ℕ) (le : r ≤ t.val) :
              past r (rep t x y) = past r x := by
            funext j
            by_cases h : j.val < r
            · have ne : j ≠ t := fun jt => by rw [jt] at h; omega
              simp only [past,rep,Function.update_apply,ne,if_false]
            · simp [past,h]
          have before (t : Fin T) (x : Tape) (y) (r : ℕ) (lt : r < t.val) :
              draw r (rep t x y) = draw r x := by
            have hr : r < T := lt.trans t.isLt
            have ne : (⟨r,hr⟩:Fin T) ≠ t := fun eq => by
              have e : r = t.val := congrArg Fin.val eq
              omega
            simp [draw,hr,rep,ne]
          have frozen (t : Fin T) (x : Tape) (y) :
              wt t.val (rep t x y) = wt t.val x := by
            apply prod_congr rfl
            intro r hr
            rw [old t x y r (mem_range.mp hr).le,before t x y r (mem_range.mp hr)]
          have now (t : Fin T) (x : Tape) (y) : draw t.val (rep t x y) = y := by
            simp [draw,t.isLt,rep]
          have exchange (t : Fin T) (f : Tape → ℝ) :
              C * ∑ x, f x = ∑ x, ∑ y : Z, f (rep t x y) := by
            let g := fun p : Tape × Z => (rep t p.1 p.2, p.1 t)
            have inv : Function.Involutive g := by
              rintro ⟨x,y⟩
              simp [g,rep]
            have eq := Fintype.sum_equiv (inv.toPerm g) (fun p => f (rep t p.1 p.2))
              (fun p => f p.1) (fun _ => rfl)
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
            simpa only [C,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using eq.symm
          have one (t : Fin T) (f : Tape → ℝ) :
              C * ∑ x, wt (t.val+1) x * f x =
                ∑ x, wt t.val x * ∑ y, P t.val (past t.val x) y * f (rep t x y) := by
            rw [exchange t]
            apply sum_congr rfl
            intro x _
            rw [mul_sum]
            apply sum_congr rfl
            intro y _
            have upd (u : Tape) : wt (t.val+1) u = wt t.val u * P t.val (past t.val u) (draw t.val u) :=
              prod_range_succ _ _
            rw [upd,frozen,old t x y _ le_rfl,now,mul_assoc]
          have projection (s : ℕ) (hs : s ≤ T) (f : Tape → ℝ)
              (hp : ∀ j : Fin T, s ≤ j.val → ∀ x y, f (rep j x y) = f x) :
              C^(T-s) * ∑ x, wt T x * f x = ∑ x, wt s x * f x := by
            have pastOnly (t : Fin T) (le : s ≤ t.val) :
                C * ∑ x, wt (t.val+1) x * f x = ∑ x, wt t.val x * f x := by
              rw [one t f]
              refine sum_congr rfl fun x _ => ?_
              simp only [hp t le,← sum_mul,ps _ t.isLt,one_mul]
            have aux (n) (hn : s ≤ n) (hu : n ≤ T) :
                C^(n-s) * ∑ x, wt n x * f x = ∑ x, wt s x * f x := by
              induction n, hn using Nat.le_induction with
              | base => simp
              | succ n le ih =>
                rw [show n+1-s=n-s+1 by omega, pow_succ,mul_assoc]
                exact (congrArg (C^(n-s)*·) (pastOnly ⟨n,hu⟩ le)).trans (ih (by omega))
            exact aux T hs le_rfl
          have full : (∑ x, wt T x) = 1 := by
            have id := projection 0 (Nat.zero_le T) (fun _ => 1) (fun _ _ _ _ => rfl)
            apply mul_left_cancel₀ (pow_pos cp T).ne'
            have raw (x) : wt 0 x = 1 := by simp [wt]
            simpa only [Nat.sub_zero,mul_one,raw,sum_const,card_univ,nsmul_eq_mul,Tape,
               Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,C] using id
          have support (f : Tape → ℝ) :
              ∑ ω, w ω * f ω.val = ∑ x, wt T x * f x := by
            have eq := Fintype.sum_subtype_add_sum_subtype (fun x => 0 < wt T x) (fun x => wt T x * f x)
            have zero : ∑ x : {x : Tape // ¬0 < wt T x}, wt T x.val * f x.val = 0 := by
              refine sum_eq_zero fun x _ => ?_
              exact mul_eq_zero_of_left (le_antisymm (not_lt.mp x.property) (pos x.val)) _
            rw [zero,add_zero] at eq
            exact eq
          have cell (t : ℕ) (lt : t < T) (σ : S) (F : Z → ℝ) :
              (∑ ω with hist t ω = σ, w ω * F (draw t ω.val)) =
               (∑ ω with hist t ω = σ, w ω) * ∑ y, P t σ y * F y := by
            let j : Fin T := ⟨t,lt⟩
            let b := ∑ y, P t σ y * F y
            let f := fun x => if past t x = σ then F (draw t x) else 0
            let g := fun x => if past t x = σ then b else 0
            have localEq (x) :
                ∑ y, P t (past t x) y * f (rep j x y) =
                ∑ y, P t (past t x) y * g (rep j x y) := by
              have stable (y) : past t (rep j x y) = past t x := old j x y t le_rfl
              have present (y) : draw t (rep j x y) = y := now j x y
              simp only [f,g,stable,present]
              by_cases h : past t x = σ
              · simp only [h,if_true,← sum_mul,ps t lt,one_mul]
                rfl
              · simp [h]
            have fixed : ∑ x, wt (t+1) x * f x = ∑ x, wt (t+1) x * g x := by
              apply mul_left_cancel₀ cp.ne'
              refine (one j f).trans (Eq.trans ?_ (one j g).symm)
              refine sum_congr rfl fun x _ => ?_
              exact congrArg (wt t x * ·) (localEq x)
            have first := projection (t+1) lt f (by
              intro r le x y
              unfold f
              rw [old r x y t (by omega),before r x y t le])
            have second := projection (t+1) lt g (by
              intro r le x y
              unfold g
              rw [old r x y t (by omega)])
            have terminal := mul_left_cancel₀ (pow_pos cp (T-(t+1))).ne'
              (first.trans (fixed.trans second.symm))
            have top := (support f).trans (terminal.trans (support g).symm)
            rw [sum_mul]
            simpa only [sum_filter,f,g,hist,b,mul_ite,mul_zero] using top
          refine ⟨fun ω => ω.property,?_,?_,?_,cell,?_⟩
          · simpa only [mul_one] using (support (fun _ => 1)).trans
              (by simpa only [mul_one] using full)
          · intro t lt ω η same r hr
            have earlier (j : Fin T) (hj : j.val < t) : ω.val j = η.val j := by
              have eq := congrFun same j
              simpa only [hist,past,if_pos hj,Option.some.injEq] using eq
            have atR : draw r ω.val = draw r η.val := by
              have le := hr.trans lt
              simp only [draw,dif_pos le, earlier ⟨r,le⟩ hr]
            constructor
            · funext j
              by_cases jh : j.val < r
              · simp only [hist,past,earlier j (jh.trans hr)]
              · simp [hist,past,jh]
            · intro i h
              simp only [a,z,atR,and_self]
          · intro t _ ω η same i k e
            simp only [q,v,same,and_self]
          · intro i k h e t lt σ
            let F := fun y => if pick i h y = e then (if k then (1:ℝ) else loss i h y) else 0
            refine (cell t lt σ F).trans ?_
            unfold F
            rw [moment i k h e t lt σ,sum_mul]
            refine sum_congr rfl fun ω hω => ?_
            rw [← (mem_filter.mp hω).2]
        intro q₀ r v₀ P Tape past draw wt Ω w hist a z q v reward J lossTot
        have leaf (b : ∀ i, D i → ℝ) (hb : ∀ i, b i ∈ U i) (y : Z) :
            law b H y.val = chance y * (ix 0 y).elim (1:ℝ) (project 0 (b false)) *
              (ix 1 y).elim (1:ℝ) (project 1 (b true)) := by
          have X0 := terminal 0 (b false) (hb false) y
          have X1 := terminal 1 (b true) (hb true) y
          rw [((((tree.2.2 b hb).1 H le_rfl).2 _ y.property).2),X0,X1]
          simp only [ownmass,if_neg (Nat.ne_of_gt hH)]
          rfl
        have asLeaves (f : N → ℝ) :
            ∑ y : Z, f y.val = ∑ n ∈ nodes H, f n :=
          (sum_subtype (nodes H) (fun _ => Iff.rfl) f).symm
        have normal (u) (hu : u ∈ Q 0) (b) (hb : b ∈ Q 1) :
            ∑ y, chance y * (ix 0 y).elim (1:ℝ) u * (ix 1 y).elim (1:ℝ) b = 1 := by
          obtain ⟨f,hf,rfl⟩ := hu
          obtain ⟨g,hg,rfl⟩ := hb
          let p : ∀ i, D i → ℝ := fun i => match i with | false => f | true => g
          have hp : ∀ i, p i ∈ U i := by
            intro i
            cases i
            · exact hf
            · exact hg
          refine (sum_congr rfl fun y _ => (leaf p hp y).symm).trans ?_
          rw [asLeaves (law p H)]
          exact ((tree.2.2 p hp).1 H le_rfl).1
        let pair := fun t σ i => plans i t σ
        have fp (t) (ht : t ≤ T) (σ) : ∀ i, pair t σ i ∈ U i := fun i => feasible i t ht σ
        have leafP (t) (ht : t ≤ T) (σ) (y : Z) :
            P t σ y = law (pair t σ) H y.val := (leaf _ (fp t ht σ) y).symm
        have cn (t z) : 0 ≤ χ t z := by
          induction t generalizing z with
          | zero => exact hc z
          | succ t ih => exact mul_nonneg (ih (up z)) (hc z)
        have rn (i h t) (ht : t < T) (σ x) : 0 ≤ r i h t σ x :=
          mul_nonneg (cn (d i h) x) ((feasible (!(i==1)) t ht.le σ).1 (act (!(i==1)) x))
        have boxed (i) (u) (hu : u ∈ Q i) (e) : 0 ≤ u e ∧ u e ≤ 1 := by
          obtain ⟨b,hb,rfl⟩ := hu
          exact box i _ hb e
        have qok (i t) (ht : t ≤ T) (σ) : q₀ i t σ ∈ Q i :=
          ⟨plans (i==1) t σ,feasible (i==1) t ht σ,rfl⟩
        have gapLaw : (∀ ω t, t < T → ∀ u ∈ Q 0, lossTot 0 ω t (q 0 ω t) - lossTot 0 ω t u = J u (q 1 ω t) - J (q 0 ω t) (q 1 ω t)) ∧
            (∀ ω t, t < T → ∀ u ∈ Q 1, lossTot 1 ω t (q 1 ω t) - lossTot 1 ω t u = J (q 0 ω t) (q 1 ω t) - J (q 0 ω t) u) := by
          let stage := fun (i : Bool) (b : ∀ j, D j → ℝ) (j : Fin H) =>
            ∑ x ∈ nodes (j.val+1), law b (j.val+1) x * cost i x
          have payAll (b : ∀ j, D j → ℝ) (hb : ∀ j, b j ∈ U j) :
              (∑ j, stage true b j) = J (project 0 (b false)) (project 1 (b true)) := by
            unfold J reward
            simp_rw [← leaf b hb, mul_sum]
            rw [sum_comm (s := (univ : Finset Z))]
            refine sum_congr rfl fun j _ => ?_
            rw [asLeaves (fun y => law b H y * cost true ((up^[H-(j.val+1)]) y))]
            exact ((tree.2.2 b hb).2.2.1 (j.val+1) j.isLt (cost true)).symm
          have paid (b : ∀ j, D j → ℝ) (hb : ∀ j, b j ∈ U j) :
              (∑ j, stage false b j) = (H:ℝ) - J (project 0 (b false)) (project 1 (b true)) := by
            have sub (j : Fin H) : stage false b j = 1 - stage true b j := by
              unfold stage
              simp_rw [complement, mul_sub, mul_one, sum_sub_distrib]
              rw [((tree.2.2 b hb).1 _ j.isLt).1]
            simp_rw [sub, sum_sub_distrib, payAll b hb]
            simp
          have factor (i : Bool) (b : ∀ j, D j → ℝ) (hb : ∀ j, b j ∈ U j)
              (j : Fin H) x (hx : x ∈ nodes (j.val+1)) :
              law b (j.val+1) x =
                b i (act i x) * (χ (j.val+1) x * b (!i) (act (!i) x)) := by
            rw [(((tree.2.2 b hb).1 _ j.isLt).2 _ hx).2]
            simp only [ownmass,Nat.succ_ne_zero,if_false]
            change χ (j.val+1) x * b false (act false x) * b true (act true x) = _
            cases i
            · exact congrArg (· * b true (act true x)) (mul_comm _ _)
                |>.trans (mul_assoc _ _ _)
            · exact mul_comm _ _
          have compare (i : Fin 2) (ω : Ω) (t) (ht : t < T) (b : ∀ j, D j → ℝ)
              (hb : ∀ j, b j ∈ U j) (same : b (!(i==1)) = pair t (hist t ω) (!(i==1))) :
              lossTot i ω t (q i ω t) - lossTot i ω t (project i (b (i==1))) =
                (∑ j, stage (i==1) (pair t (hist t ω)) j) - ∑ j, stage (i==1) b j := by
            let g := pair t (hist t ω)
            have hg : ∀ j, g j ∈ U j := fp t ht.le (hist t ω)
            have activeLoss (p : ∀ j, D j → ℝ) (hp : ∀ j, p j ∈ U j)
                (eq : p (!(i==1)) = g (!(i==1))) (h : Fin (K i)) :
                (∑ e, project i (p (i==1)) (h,e) * v false i ω t (h,e)) =
                  stage (i==1) p (active i h) := by
              unfold stage
              rw [← sum_fiberwise (nodes (d i h)) (label i h)
                (fun x => law p (d i h) x * cost (i==1) x)]
              apply sum_congr rfl
              intro e _
              unfold v v₀
              rw [mul_sum]
              apply sum_congr rfl
              intro x hx
              obtain ⟨mem,lab⟩ := mem_filter.mp hx
              have ver : law p (d i h) x =
                  p (i==1) (act (i==1) x) * (χ (d i h) x * p (!(i==1)) (act (!(i==1)) x)) :=
                factor (i==1) p hp (active i h) x mem
              change label i h x = e at lab
              change x ∈ nodes (d i h) at mem
              rw [← lab,rep i _ (hp _) h x mem,ver,eq,← mul_assoc (p (i==1) (act (i==1) x))]
              rfl
            let f := fun j => stage (i==1) g j - stage (i==1) b j
            have dropEq : ∑ j ∈ univ.image (active i), f j = ∑ j, f j := by
              refine sum_subset (subset_univ _) ?_
              intro j _ out
              have off : ∀ h, active i h ≠ j := fun h eq => out (mem_image.mpr ⟨h,mem_univ _,eq⟩)
              apply sub_eq_zero.mpr
              rcases inactive i j off with ⟨cst,cons⟩ | fixed
              · have atConst (p : ∀ j, D j → ℝ) (hp : ∀ j, p j ∈ U j) :
                    stage (i==1) p j = cst := by
                  refine (sum_congr rfl (fun x hx => congrArg (law p (j.val+1) x * ·) (cons x hx))).trans ?_
                  rw [← sum_mul,((tree.2.2 p hp).1 _ j.isLt).1,one_mul]
                exact (atConst g hg).trans (atConst b hb).symm
              · refine sum_congr rfl fun x hx => ?_
                rw [factor (i==1) g hg j x hx,factor (i==1) b hb j x hx,
                  fixed _ (hg _) _ (hb _) x hx,same]
            rw [sum_image (inj i).injOn] at dropEq
            change (∑ h, ∑ e, project i (g (i==1)) (h,e) * v false i ω t (h,e)) -
              (∑ h, ∑ e, project i (b (i==1)) (h,e) * v false i ω t (h,e)) = _
            simp_rw [activeLoss g hg rfl,activeLoss b hb same]
            rw [← sum_sub_distrib,← sum_sub_distrib]
            exact dropEq
          constructor
          · intro ω t ht u hu
            obtain ⟨a,ha,rfl⟩ := hu
            let p : ∀ i, D i → ℝ := fun i => match i with
              | false => a
              | true => plans true t (hist t ω)
            have hp : ∀ i, p i ∈ U i := by
              intro i
              cases i
              · exact ha
              · exact feasible _ _ ht.le _
            have hh := compare 0 ω t ht p hp rfl
            change _ = (∑ j, stage false (pair t (hist t ω)) j) - ∑ j, stage false p j at hh
            rw [paid _ (fp t ht.le (hist t ω)),paid p hp] at hh
            exact hh.trans (by rw [sub_sub_sub_cancel_left]; rfl)
          · intro ω t ht u hu
            obtain ⟨a,ha,rfl⟩ := hu
            let p : ∀ i, D i → ℝ := fun i => match i with
              | false => plans false t (hist t ω)
              | true => a
            have hp : ∀ i, p i ∈ U i := by
              intro i
              cases i
              · exact feasible _ _ ht.le _
              · exact ha
            have hh := compare 1 ω t ht p hp rfl
            change _ = (∑ j, stage true (pair t (hist t ω)) j) - ∑ j, stage true p j at hh
            rw [payAll _ (fp t ht.le (hist t ω)),payAll p hp] at hh
            exact hh

        have grouped (i h t) (ht : t < T) (σ) (u) (hu : u ∈ Q i) :
            ∑ e, u (h,e) * v₀ true i t σ (h,e) = 1 := by
          obtain ⟨b,hb,rfl⟩ := hu
          have massAt := (((tree.2.2 _ (fp t ht.le σ)).2.2.2 (active i h).val
            (active i h).isLt (i==1)).2.1 b hb).1
          change (∑ x ∈ nodes (d i h), b (act (i == 1) x)*r i h t σ x) = 1 at massAt
          rw [← massAt,← sum_fiberwise (nodes (d i h)) (label i h) (fun x =>
            b (act (i == 1) x)*r i h t σ x)]
          refine sum_congr rfl fun e _ => ?_
          unfold v₀
          rw [mul_sum]
          refine sum_congr rfl fun x hx => ?_
          rw [← (mem_filter.mp hx).2,rep i b hb h x (mem_filter.mp hx).1]
          simp
        have bounds (i t) (ht : t < T) (σ) (e) :
            0 ≤ v₀ false i t σ e ∧ v₀ false i t σ e ≤ v₀ true i t σ e ∧ v₀ true i t σ e ≤ 1 := by
          obtain ⟨h,a⟩ := e
          have p (j : E) : 0 ≤ v₀ true i t σ (h,j) := by
            simp only [v₀,if_true,mul_one]
            exact sum_nonneg (fun x _ => rn i h t ht σ x)
          refine ⟨?_,?_,?_⟩
          · simp only [v₀,Bool.false_eq_true,if_false]
            exact sum_nonneg (fun x _ => mul_nonneg (rn i h t ht σ x) (hloss (i==1) x).1)
          · simp only [v₀,Bool.false_eq_true,if_false,if_true,mul_one]
            exact sum_le_sum (fun x _ => mul_le_of_le_one_right (rn i h t ht σ x) (hloss _ x).2)
          · by_cases occurs : ∃ x ∈ nodes (d i h), label i h x = a
            · obtain ⟨x,hx,rfl⟩ := occurs
              obtain ⟨b,hb,eq⟩ := tree.1 (i == 1) (act (i == 1) x)
              have inQ : project i b ∈ Q i := ⟨b,hb,rfl⟩
              have le := single_le_sum (f:=fun a => project i b (h,a) * v₀ true i t σ (h,a))
                (fun a _ => mul_nonneg (box i b hb (h,a)).1 (p a)) (mem_univ (label i h x))
              rw [grouped i h t ht σ _ inQ,rep i b hb h x hx,eq,one_mul] at le
              exact le
            · have empty : (nodes (d i h)).filter (fun x => label i h x = a) = ∅ := by
                ext x
                simp only [mem_filter,notMem_empty,iff_false]
                exact fun ⟨hx,ex⟩ => occurs ⟨x,hx,ex⟩
              simp [v₀,empty]
        have moment (i : Fin 2) (k : Bool) (h : Fin (K i)) e t (ht : t < T) (σ : S) :
            (∑ y, P t σ y * (if pick i h y = e then (if k then (1:ℝ) else loss i h y) else 0)) =
               q₀ i t σ (h,e) * v₀ k i t σ (h,e) := by
          let F := fun x => if label i h x = e then
            (if k then (1:ℝ) else cost (i==1) x) else 0
          have marg := (tree.2.2 _ (fp t ht.le σ)).2.2.1 (d i h) (active i h).isLt F
          have lawAt (x) (hx : x ∈ nodes (d i h)) :
              law (pair t σ) (d i h) x = q₀ i t σ (h,label i h x) * r i h t σ x := by
            have pre := (tree.2.2 _ (fp t ht.le σ)).2.1 (d i h) (active i h).isLt x hx
            have fact := (tree.2.2 _ (fp t ht.le σ)).2.2.2 _ (active i h).isLt (i==1)
            refine pre.symm.trans ((fact.2.2.2 x hx).trans ?_)
            unfold q₀
            rw [rep i _ (feasible _ t ht.le σ) h x hx]
          simp_rw [leafP t ht.le σ]
          refine (asLeaves (fun y => law (pair t σ) H y * F ((up^[H-d i h]) y))).trans (marg.trans ?_)
          unfold v₀
          rw [sum_filter,mul_sum]
          refine sum_congr rfl fun x hx => ?_
          rw [lawAt _ hx]
          by_cases same : label i h x = e
          · simp [F,same,mul_assoc]
          · simp [F,same]
        obtain ⟨positive,total,record,pred,cell,test⟩ :=
          applyTape leaf₀ T K Q ix chance pick loss q₀ v₀ qok (fun i u hu e =>
            (boxed i u hu e).1) (fun y => cn H y.val) normal moment
        refine ⟨normal,boxed,fun i ω t ht => qok i t ht (hist t ω),fun i ω t _ h =>
          hloss (i==1) (path i h (draw t ω.val)),fun i ω t ht e =>
          bounds i t ht (hist t ω) e,fun i ω t ht x hx h => grouped i h t ht (hist t ω) x hx,
          positive,total,record,pred,cell,test,gapLaw⟩
      have joint : ∀ {Ω S E Z : Type} [Fintype Ω] [Fintype S] [Fintype E] [Fintype Z] [DecidableEq E]
          (w : Ω → ℝ) (_wp : ∀ ω, 0 < w ω) (_norm : ∑ ω, w ω = 1)
          (T H : ℕ) (_t : 0 < T) (_h : 0 < H)
          (K : Fin 2 → ℕ) (_size : ∀ i, K i ≤ H)
          (δ m κ : ℝ) (_d : 0 < δ) (_d1 : δ < 1) (_m : 1 ≤ m)
          (Q : (i : Fin 2) → Set (Fin (K i) × E → ℝ))
          (_cv : ∀ i, Convex ℝ (Q i)) (_cp : ∀ i, IsCompact (Q i))
          (_box : ∀ i, ∀ x ∈ Q i, ∀ e, 0 ≤ x e ∧ x e ≤ 1)
          (ix : (i : Fin 2) → Z → Option (Fin (K i) × E)) (chance reward : Z → ℝ)
          (_law : ∀ u ∈ Q 0, ∀ v ∈ Q 1,
            ∑ z, chance z * (ix 0 z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) v = 1)
          (hist : ℕ → Ω → S)
          (a : (i : Fin 2) → Ω → ℕ → Fin (K i) → E)
          (z : (i : Fin 2) → Ω → ℕ → Fin (K i) → ℝ)
          (q n : (i : Fin 2) → Ω → ℕ → Fin (K i) × E → ℝ)
          (v : Bool → (i : Fin 2) → Ω → ℕ → Fin (K i) × E → ℝ)
          (_feas : ∀ i ω t, t ≤ T → q i ω t ∈ Q i)
          (_init : ∀ i ω e, n i ω 0 e = 0)
          (_obs : ∀ i ω t, t < T → ∀ h, 0 ≤ z i ω t h ∧ z i ω t h ≤ 1)
          (_order : ∀ i ω t, t < T → ∀ e,
            0 ≤ v false i ω t e ∧ v false i ω t e ≤ v true i ω t e ∧ v true i ω t e ≤ 1)
          (_mass : ∀ i ω t, t < T → ∀ x ∈ Q i, ∀ h, ∑ e, x (h,e)*v true i ω t (h,e) = 1)
          (_record : ∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ r < t, hist r ω = hist r η ∧
              ∀ i, ∀ h, a i ω r h = a i η r h ∧ z i ω r h = z i η r h)
          (_pred : ∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ i k e,
              q i ω t e = q i η t e ∧ v k i ω t e = v k i η t e)
          (_cell : ∀ i k h e t, t < T → ∀ σ,
              ∑ ω with hist t ω = σ, w ω * (if a i ω t h = e then (if k then (1:ℝ) else z i ω t h) else 0) =
              ∑ ω with hist t ω = σ, w ω * (q i ω t (h,e) * v k i ω t (h,e))),
          let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
          let L := log (4+2*(T:ℝ)/m)
          let c := m / (3*m+2*T)
          let k := fun i ω h t => ((range t).image fun s => a i ω s h).card
          let V := fun i ω h => k i ω h T
          let r := fun i ω h t => √((1+(k i ω h t:ℝ))/T)
          let b := fun i ω h t => 4*I + κ / r i ω h t
          let g := fun i ω t (e : Fin (K i) × E) => b i ω e.1 t / (m + n i ω t e)
          let d := fun i ω t (e : Fin (K i) × E) =>
            if a i ω t e.1 = e.2 then 1/(q i ω t e + g i ω t e) else 0
          let est := fun i ω t (e : Fin (K i) × E) =>
            if e.2 = a i ω t e.1 then z i ω t e.1/(q i ω t e + g i ω t e) else 0
          let B := fun x y : ℝ => (x+c)*(log (x+c) - log (y+c)) - x+y
          let weight := fun i ω t (e : Fin (K i) × E) =>
            r i ω e.1 t * ((if 0 < n i ω t e then m else 0) + n i ω t e)
          let F := fun i ω t (x : Fin (K i) × E → ℝ) =>
            ∑ s ∈ range t, ∑ e, (x e * est i ω s e + (weight i ω (s+1) e-weight i ω s e)*B (x e) (q i ω s e))
          let J := fun (u : Fin (K 0) × E → ℝ) (y : Fin (K 1) × E → ℝ) =>
            ∑ j, chance j * (ix 0 j).elim (1:ℝ) u * (ix 1 j).elim (1:ℝ) y * reward j
          let loss := fun i ω t (u : Fin (K i) × E → ℝ) => ∑ h, ∑ e, u (h,e) * v false i ω t (h,e)
          let avg := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • q i ω t.val
          let gap := fun ω => sSup ((fun u => J u (avg 1 ω)) '' Q 0) - sInf (J (avg 0 ω) '' Q 1)
          let R := fun i ω (u : Fin (K i) × E → ℝ) =>
            ∑ t ∈ range T, ∑ h, ∑ e, (q i ω t (h,e) - u (h,e))*v false i ω t (h,e)
          let Reg := fun i ω => sSup ((R i ω) '' Q i)
          let ok := fun i ω => ∀ h, m * (V i ω h:ℝ) ≤ T
          let C := √2*(6*L+7)+L+√(8*I*L)+4*κ*L+14*√2*I/κ+√(I/2)
          let Γ := if κ = 1 then 48 * I else 48 * √(I * L)
          m ≤ 4*I → 1 ≤ κ → κ ≤ √(I/L) →
          (∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + d i ω t e) →
          (∀ i ω t, t ≤ T → ∀ x ∈ Q i, F i ω t (q i ω t) ≤ F i ω t x) →
          (∀ ω t, t < T → ∀ u ∈ Q 0, loss 0 ω t (q 0 ω t) - loss 0 ω t u =
            J u (q 1 ω t) - J (q 0 ω t) (q 1 ω t)) →
          (∀ ω t, t < T → ∀ u ∈ Q 1, loss 1 ω t (q 1 ω t) - loss 1 ω t u =
            J (q 0 ω t) (q 1 ω t) - J (q 0 ω t) u) →
          (∀ i ω, avg i ω ∈ Q i) ∧ (∀ ω, (T:ℝ) * gap ω = ∑ i, Reg i ω) ∧
          (m = 1 → ∀ i ω, ok i ω) ∧
          (κ = 1 → C ≤ 48 * I) ∧ (κ = √(I/L) → C ≤ 48 * √(I*L)) ∧
          ∃ bad : Fin 2 → Ω → Bool,
            (∀ i, (∑ ω, if bad i ω then w ω else 0) ≤
              (2 * (H:ℝ) * T * (2*(T:ℝ)+1) + 1) * exp (-I)) ∧
            (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ ∧
            (∀ i ω, bad i ω = false → ok i ω → Reg i ω ≤ C * ∑ h, √((T:ℝ)*V i ω h)) ∧
            (κ = 1 ∨ κ = √(I/L) → ∀ ω, bad 0 ω = false → bad 1 ω = false →
              (∀ i, ok i ω → Reg i ω ≤ Γ * ∑ h, √((T:ℝ)*V i ω h)) ∧
              (ok 0 ω → ok 1 ω → gap ω ≤ Γ / √(T:ℝ) * ∑ i, ∑ h, √(V i ω h:ℝ))) := by
        clear model
        have ct {Ω S E : Type} [Fintype Ω] [Fintype S] [Fintype E] [DecidableEq E] (w : Ω → ℝ)
            (hwpos : ∀ ω, 0 < w ω) (hnorm : ∑ ω, w ω = 1)
            (H T : ℕ) (I κ μ : ℝ) (hμ : 0 < μ) (hI : 1 ≤ I) (hκ : 0 ≤ κ) (hκI : κ ≤ I)
            (hist : ℕ → Ω → S) (pick : Fin H → ℕ → Ω → E)
            (loss : Fin H → ℕ → Ω → ℝ)
            (z v : Bool → Fin H → E → ℕ → Ω → ℝ)
            (q g n : Fin H → E → ℕ → Ω → ℝ) (b : Fin H → ℕ → Ω → ℝ)
            (hloss : ∀ d t, t < T → ∀ ω, loss d t ω ∈ Set.Icc (0:ℝ) 1)
            (hobs : ∀ k d e t, t < T → ∀ ω, z k d e t ω =
              if pick d t ω = e then (if k then 1 else loss d t ω) else 0)
            (hq : ∀ d e t, t < T → ∀ ω, 0 ≤ q d e t ω)
            (hv : ∀ k d e t, t < T → ∀ ω, 0 ≤ v k d e t ω)
            (hscale : ∀ d t, t < T → ∀ ω, b d t ω = 4*I +
              κ / √((1 + (((range t).image fun r => pick d r ω).card:ℝ)) / T))
            (hg : ∀ d e t, t < T → ∀ ω, g d e t ω = b d t ω / (μ + n d e t ω))
            (hn : ∀ d e t, t ≤ T → ∀ ω, n d e t ω =
              ∑ r ∈ range t, z true d e r ω / (q d e r ω + g d e r ω))
            (hrecord : ∀ t < T, ∀ ω η, hist t ω = hist t η →
              ∀ r < t, hist r ω = hist r η ∧
                ∀ d, pick d r ω = pick d r η ∧ loss d r ω = loss d r η)
            (hpred : ∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ k d e,
              q d e t ω = q d e t η ∧ v k d e t ω = v k d e t η)
            (hcell : ∀ k d e t, t < T → ∀ σ,
              ∑ ω with hist t ω = σ, w ω * z k d e t ω =
                ∑ ω with hist t ω = σ, w ω * (q d e t ω * v k d e t ω)) :
            let P := fun (d : Fin H) (e : E) (s : ℕ) (ω : Ω) => ∑ r ∈ range s, v true d e r ω
            let ok := fun ω => ∀ d e s, s < T →
              n d e (s+1) ω ≤ 2*μ + 2 * P d e (s+1) ω ∧
              (∑ r ∈ range (s+1),
                (z false d e r ω / (q d e r ω + g d e r ω) - v false d e r ω)) ≤
                  7*I / b d s ω * (μ + P d e (s+1) ω)
            1 - 2*H*T*((2:ℝ)*T+1)*exp (-I) ≤ ∑ ω, if ok ω then w ω else 0 := by
          classical
          intro P ok
          have iPos : 0 < I := by linarith
          have hw (ω : Ω) : 0 ≤ w ω := (hwpos ω).le
          have hz (k d e t) (ht : t < T) (ω) : 0 ≤ z k d e t ω ∧ z k d e t ω ≤ 1 := by
            rw [hobs k d e t ht ω]
            have := hloss d t ht ω
            split_ifs <;> first | exact this | norm_num
          have hmiss (k d e t) (ht : t < T) (ω) (h : pick d t ω ≠ e) : z k d e t ω = 0 := by
            rw [hobs k d e t ht ω, if_neg h]
          have hzero (k d e t) (ht : t < T) (ω) (h : q d e t ω = 0) : z k d e t ω = 0 := by
            have hc := hcell k d e t ht (hist t ω)
            have hu : ∑ x ∈ univ.filter (fun x => hist t x = hist t ω), w x * z k d e t x = 0 := by
              rw [hc]
              apply sum_eq_zero
              intro x hx
              rw [(hpred t ht x ω (mem_filter.mp hx).2 k d e).1,h,zero_mul,mul_zero]
            have az := (sum_eq_zero_iff_of_nonneg
              (fun x _ => mul_nonneg (hw x) (hz k d e t ht x).1)).mp hu
            exact (mul_eq_zero.mp (az ω (by simp))).resolve_left (hwpos ω).ne'
          have hmean (k d e t) (ht : t < T) (f : Ω → ℝ)
              (hf : ∀ ω η, hist t ω = hist t η → f ω = f η) :
              ∑ ω, w ω * (f ω * (z k d e t ω - q d e t ω * v k d e t ω)) = 0 := by
            rw [← sum_fiberwise univ (hist t)]
            apply sum_eq_zero
            intro σ _
            by_cases occ : ∃ η, hist t η = σ
            · obtain ⟨η,rfl⟩ := occ
              calc
                _ = f η * ((∑ ω with hist t ω = hist t η, w ω * z k d e t ω) -
                    ∑ ω with hist t ω = hist t η, w ω * (q d e t ω * v k d e t ω)) := by
                      rw [← sum_sub_distrib,mul_sum]
                      apply sum_congr rfl
                      intro ω hω
                      rw [hf ω η (mem_filter.mp hω).2]
                      ring
                _ = 0 := by rw [hcell k d e t ht (hist t η), sub_self, mul_zero]
            · apply sum_eq_zero
              exact fun ω hω => (occ ⟨ω,(mem_filter.mp hω).2⟩).elim
          have hb (d t) (ht : t < T) (ω) : 4*I ≤ b d t ω ∧ b d t ω ≤ 4*I*2^T := by
            rw [hscale d t ht ω]
            have ht1 : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
            have ht2 : (T:ℝ) + 1 ≤ 2^T := by
              exact_mod_cast (show T+1 ≤ 2^T from Nat.lt_two_pow_self)
            have ht3 : √(T:ℝ) ≤ T := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
            constructor
            · exact le_add_of_nonneg_right (by positivity)
            · rw [sqrt_div (by positivity)]
              let m : ℝ := ((range t).image fun r => pick d r ω).card
              have hm : 0 ≤ m := by unfold m; positivity
              have hmd : 1 ≤ √(1+m) := by
                simpa using sqrt_le_sqrt (show (1:ℝ) ≤ 1+m by linarith only [hm])
              rw [div_div_eq_mul_div]
              have hκt : κ*√(T:ℝ) / √(1+m) ≤ I*T :=
                (div_le_self (by positivity) hmd).trans
                  (mul_le_mul hκI ht3 (sqrt_nonneg _) iPos.le)
              change 4*I + κ*√(T:ℝ) / √(1+m) ≤ _
              linarith only [hκt, mul_le_mul_of_nonneg_left ht2 iPos.le,
                mul_nonneg iPos.le (Nat.cast_nonneg (α := ℝ) T)]
          have hdec (d r t) (hrt : r ≤ t) (ht : t < T) (ω) : b d t ω ≤ b d r ω := by
            rw [hscale d t ht ω,hscale d r (hrt.trans_lt ht) ω]
            have t0 : 0 < T := by omega
            have sub := card_le_card (image_mono (fun s => pick d s ω) (range_mono hrt))
            apply add_le_add_right
            apply div_le_div_of_nonneg_left hκ (by positivity)
            exact sqrt_le_sqrt (div_le_div_of_nonneg_right
              (add_le_add_right (by exact_mod_cast sub) _) (by positivity))
          have hinfo (t : ℕ) (ht : t < T) (ω η : Ω) (h : hist t ω = hist t η)
              (k d e) :
              (∀ r ≤ t, q d e r ω = q d e r η ∧ g d e r ω = g d e r η ∧
                v k d e r ω = v k d e r η) ∧
              (∀ r < t, pick d r ω = pick d r η ∧ z k d e r ω = z k d e r η) := by
            have same (r : ℕ) (hr : r ≤ t) : hist r ω = hist r η := by
              rcases hr.eq_or_lt with rfl|lr
              · exact h
              · exact (hrecord t ht ω η h r lr).1
            have past (j : Bool) (r : ℕ) (hr : r < t) :
                pick d r ω = pick d r η ∧ z j d e r ω = z j d e r η := by
              obtain ⟨first,second⟩ := (hrecord t ht ω η h r hr).2 d
              exact ⟨first,by rw [hobs _ _ _ r (hr.trans ht) ω, hobs _ _ _ r (hr.trans ht) η, first,second]⟩
            refine ⟨?_,past k⟩
            intro r hr
            obtain ⟨he,hv'⟩ := hpred r (hr.trans_lt ht) ω η (same r hr) k d e
            refine ⟨he,?_,hv'⟩
            have eq (s : ℕ) (hs : s ≤ t) : g d e s ω = g d e s η := by
              induction s using Nat.strong_induction_on with
              | h s ih =>
                have hbEq : b d s ω = b d s η := by
                  rw [hscale _ s (hs.trans_lt ht) ω, hscale _ s (hs.trans_lt ht) η]
                  have records : (range s).image (fun i => pick d i ω) =
                      (range s).image (fun i => pick d i η) :=
                    image_congr (fun i hi => (past k i ((mem_range.mp hi).trans_le hs)).1)
                  rw [records]
                have hnEq : n d e s ω = n d e s η := by
                  rw [hn _ _ s (hs.trans ht.le) ω,hn _ _ s (hs.trans ht.le) η]
                  apply sum_congr rfl
                  intro i hi
                  have li := mem_range.mp hi
                  have earlier := li.trans_le hs
                  rw [(past true i earlier).2, ih i li earlier.le,
                    (hpred i (earlier.trans ht) ω η (same i earlier.le) k d e).1]
                rw [hg _ _ s (hs.trans_lt ht) ω,hg _ _ s (hs.trans_lt ht) η,hbEq,hnEq]
            exact eq r hr
          have fixed (H : ℕ → Ω → S) (z q g v : ℕ → Ω → ℝ)
              (hz : ∀ t < T, ∀ ω, 0 ≤ z t ω ∧ z t ω ≤ 1)
              (hq : ∀ t < T, ∀ ω, 0 ≤ q t ω)
              (hzero : ∀ t < T, ∀ ω, q t ω = 0 → z t ω = 0)
              (hv : ∀ t < T, ∀ ω, 0 ≤ v t ω)
              (hinfo : ∀ t < T, ∀ ω η, H t ω = H t η →
                (∀ r ≤ t, q r ω = q r η ∧ g r ω = g r η ∧ v r ω = v r η) ∧
                (∀ r < t, z r ω = z r η))
              (hmean : ∀ t < T, ∀ f : Ω → ℝ, (∀ ω η, H t ω = H t η → f ω = f η) →
                ∑ ω, w ω * (f ω * (z t ω - q t ω * v t ω)) = 0)
              (a I : ℝ) (ha : 0 < a) (hI : 0 < I) :
              let E := fun (t : ℕ) (ω : Ω) =>
                a * ∑ r ∈ range t, (z r ω / (q r ω + g r ω) - v r ω)
              let good := fun (t : ℕ) (ω : Ω) => ∀ r < t, a ≤ g r ω
              let hit := fun (t : ℕ) (ω : Ω) => ∃ s ≤ t, good s ω ∧ I ≤ E s ω
              (∑ ω, if hit T ω then w ω else 0) ≤ exp (-I) := by
            intro E good hit
            have step (x p b y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hp : 0 ≤ p)
                (hp0 : p = 0 → x = 0) (hy : 0 ≤ y) (hb : a ≤ b) :
                exp (a * (x / (p + b) - y)) ≤
                  1 + (a * exp (-(a * y)) / p) * (x - p * y) := by
              rcases hp.eq_or_lt with he|hp'
              · have h := hp0 he.symm
                rw [h, ← he]
                simp only [zero_div, zero_sub, mul_neg, div_zero, zero_mul, neg_zero, add_zero]
                exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hy))
              have hb' : 0 < p + b := by linarith
              have hu : exp (a * (x / (p + b))) ≤ 1 + a * x / p := by
                let u := a * (x / (p + b))
                have hu0 : 0 ≤ u := mul_nonneg ha.le (div_nonneg hx hb'.le)
                have hxb : a * x ≤ b := (mul_le_of_le_one_right ha.le hx').trans hb
                have hub : u * (p + a*x) ≤ a*x := by
                  calc
                    _ ≤ u * (p + b) := mul_le_mul_of_nonneg_left (by linarith) hu0
                    _ = a*x := by unfold u; field_simp
                have hr : 1 ≤ (1 + a*x/p) * (1-u) := by
                  apply le_of_mul_le_mul_right _ hp'
                  field_simp
                  nlinarith
                change exp u ≤ _
                apply (mul_le_mul_iff_left₀ (exp_pos (-u))).mp
                rw [← exp_add, add_neg_cancel, exp_zero]
                exact hr.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-u)])
                  (by positivity))
              rw [mul_sub, sub_eq_add_neg, exp_add]
              refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_
              have h1 : (1 + a*y) * exp (-(a*y)) ≤ 1 := by
                calc
                  _ ≤ exp (a*y) * exp (-(a*y)) := mul_le_mul_of_nonneg_right
                    (by linarith [add_one_le_exp (a*y)]) (exp_pos _).le
                  _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
              calc
                _ = (1+a*y) * exp (-(a*y)) + a * exp (-(a*y)) / p * (x-p*y) := by
                  field_simp
                  ring
                _ ≤ _ := add_le_add_left h1 _
            let M := fun (t : ℕ) (ω : Ω) =>
              if hit t ω then exp I else if good t ω then exp (E t ω) else 0
            let f := fun (t : ℕ) (ω : Ω) =>
              if ¬hit t ω ∧ good (t+1) ω then
                exp (E t ω) * (a * exp (-(a * v t ω)) / q t ω)
              else 0
            have predictable (t : ℕ) (ht : t < T) (ω η : Ω) (h : H t ω = H t η) :
                f t ω = f t η := by
              obtain ⟨pred, past⟩ := hinfo t ht ω η h
              have agree (s : ℕ) (hs : s ≤ t) : E s ω = E s η := by
                unfold E
                congr 1
                apply sum_congr rfl
                intro r hr
                have hrt := (mem_range.mp hr).trans_le hs
                obtain ⟨a1,a2,a3⟩ := pred r hrt.le
                rw [a1, a2, a3, past r hrt]
              have valid (s : ℕ) (hs : s ≤ t+1) : good s ω ↔ good s η := by
                unfold good
                apply forall_congr'
                intro r
                apply forall_congr'
                intro hr
                rw [(pred r (by omega)).2.1]
              have hitEq : hit t ω ↔ hit t η := by
                unfold hit
                apply exists_congr
                intro s
                by_cases hs : s ≤ t
                · rw [agree s hs, valid s (by omega)]
                · simp only [hs, false_and]
              unfold f
              simp only [hitEq, valid (t+1) le_rfl, agree t le_rfl, (pred t le_rfl).1,
                (pred t le_rfl).2.2]
            have drift (t : ℕ) (ht : t < T) (ω : Ω) :
                M (t+1) ω ≤ M t ω + f t ω * (z t ω - q t ω * v t ω) := by
              by_cases crossed : hit t ω
              · have next : hit (t+1) ω := by
                  obtain ⟨s,hs,d⟩ := crossed
                  exact ⟨s, by omega, d⟩
                simp [M, f, crossed, next]
              have fresh (hn : hit (t+1) ω) : good (t+1) ω ∧ I ≤ E (t+1) ω := by
                obtain ⟨s,hs,d⟩ := hn
                rcases Nat.eq_or_lt_of_le hs with rfl|hs'
                · exact d
                · exact (crossed ⟨s, by omega, d⟩).elim
              by_cases active : good (t+1) ω
              · have curr : good t ω := fun r hr => active r (by omega)
                have bound : M (t+1) ω ≤ exp (E (t+1) ω) := by
                  by_cases h : hit (t+1) ω
                  · simpa only [M, if_pos h] using exp_le_exp.mpr (fresh h).2
                  · simp [M, h, active]
                refine bound.trans ?_
                have inc : E (t+1) ω = E t ω + a * (z t ω / (q t ω + g t ω) - v t ω) := by
                  simp only [E, sum_range_succ, mul_add]
                rw [inc, exp_add]
                refine (mul_le_mul_of_nonneg_left
                  (step _ _ _ _ (hz t ht ω).1 (hz t ht ω).2 (hq t ht ω)
                    (hzero t ht ω) (hv t ht ω) (active t (by omega))) (exp_pos _).le).trans ?_
                simp only [M, f, if_neg crossed, if_pos curr, if_pos (And.intro crossed active),
                  mul_add, mul_one, mul_assoc, le_refl]
              · have nothit : ¬hit (t+1) ω := fun h => active (fresh h).1
                simp only [M, f, if_neg nothit, if_neg crossed, if_neg active,
                  if_neg (show ¬(¬hit t ω ∧ good (t+1) ω) from fun e => active e.2),
                  zero_mul, add_zero]
                split <;> positivity
            have budget (s : ℕ) (hs : s ≤ T) : ∑ ω, w ω * M s ω ≤ 1 := by
              induction s with
              | zero =>
                have m (ω : Ω) : M 0 ω = 1 := by
                  have ne : ¬hit 0 ω := by simp [hit, E, hI.not_ge]
                  simp [M, ne, good, E]
                simp [m, hnorm]
              | succ t ih =>
                have ht : t < T := by omega
                refine (sum_le_sum (s := univ) (fun ω _ =>
                  mul_le_mul_of_nonneg_left (drift t ht ω) (hw ω))).trans ?_
                simp only [mul_add, sum_add_distrib, hmean t ht (f t) (predictable t ht), add_zero]
                exact ih ht.le
            apply (mul_le_mul_iff_left₀ (exp_pos I)).mp
            rw [← exp_add, neg_add_cancel, exp_zero, sum_mul]
            refine le_trans (sum_le_sum ?_) (budget T le_rfl)
            intro ω _
            by_cases h : hit T ω
            · simp [M, h]
            · have := hw ω
              simp only [if_neg h, zero_mul, M]
              split <;> positivity


          -- Turn each first-visit candidate into a predictable process by
          -- masking all episodes up to and including the candidate episode.
          let U := 4*I*2^T/μ
          let J := Bool × Fin H × Fin T × Fin (2*T+1)
          let a := fun j : J => U / (2:ℝ)^j.2.2.2.val
          let eJ := fun (j : J) (ω : Ω) => pick j.2.1 j.2.2.1.val ω
          let Z := fun (j : J) (r : ℕ) (ω : Ω) => if j.2.2.1.val < r then
            z j.1 j.2.1 (eJ j ω) r ω else 0
          let Q := fun (j : J) (r : ℕ) (ω : Ω) => if j.2.2.1.val < r then
            q j.2.1 (eJ j ω) r ω else 0
          let G := fun (j : J) (r : ℕ) (ω : Ω) => if j.2.2.1.val < r then
            g j.2.1 (eJ j ω) r ω else U
          let V := fun (j : J) (r : ℕ) (ω : Ω) => if j.2.2.1.val < r then
            v j.1 j.2.1 (eJ j ω) r ω else 0
          let bad := fun (j : J) (ω : Ω) => ∃ s ≤ T, (∀ r < s, a j ≤ G j r ω) ∧
            I ≤ a j * ∑ r ∈ range s, (Z j r ω / (Q j r ω + G j r ω) - V j r ω)
          have ja (j : J) : 0 < a j := by unfold a U; positivity
          have be (j : J) : (∑ ω, if bad j ω then w ω else 0) ≤ exp (-I) := by
            have ep (t : ℕ) (ht : t < T) (ω η : Ω) (h : hist t ω = hist t η)
                (hp : j.2.2.1.val < t) : eJ j ω = eJ j η :=
              ((hinfo t ht ω η h j.1 j.2.1 (eJ j ω)).2 _ hp).1
            refine fixed hist (Z j) (Q j) (G j) (V j) ?_ ?_ ?_ ?_ ?_ ?_ (a j) I (ja j) iPos
            · intro t ht ω
              unfold Z
              split
              · exact hz _ _ _ _ ht ω
              · norm_num
            · intro t ht ω
              unfold Q
              split
              · exact hq _ _ _ ht ω
              · exact le_rfl
            · intro t ht ω
              unfold Q Z
              split
              · exact hzero _ _ _ _ ht ω
              · simp
            · intro t ht ω
              unfold V
              split
              · exact hv _ _ _ _ ht ω
              · exact le_rfl
            · intro t ht ω η h
              obtain ⟨pred,past⟩ := hinfo t ht ω η h j.1 j.2.1 (eJ j ω)
              constructor
              · intro r hr
                by_cases use : j.2.2.1.val < r
                · simp only [Q, G, V, if_pos use, ← ep t ht ω η h (use.trans_le hr)]
                  exact pred _ hr
                · simp [Q, G, V, use]
              · intro r hr
                by_cases use : j.2.2.1.val < r
                · simp only [Z, if_pos use, ← ep t ht ω η h (use.trans hr)]
                  exact (past _ hr).2
                · simp [Z, use]
            · intro t ht f hf
              by_cases use : j.2.2.1.val < t
              · simp only [Q, V, Z, if_pos use]
                calc
                  _ = ∑ ω, ∑ e, w ω * ((if eJ j ω = e then f ω else 0) *
                      (z j.1 j.2.1 e t ω - q j.2.1 e t ω * v j.1 j.2.1 e t ω)) := by
                      apply sum_congr rfl
                      intro ω _
                      simp [ite_mul, mul_ite]
                  _ = 0 := by
                    rw [sum_comm]
                    apply sum_eq_zero
                    intro e _
                    exact hmean _ _ _ _ ht (fun ω => if eJ j ω = e then f ω else 0)
                      (fun ω η h => by rw [hf ω η h, ep t ht ω η h use])
              · simp [Q, V, Z, use]
          have grid (x : ℝ) (low : 4*I / (μ*2^T) ≤ x) (hi : x ≤ U) :
              ∃ i : Fin (2*T+1), U / 2^i.val ≤ x ∧ x ≤ 2*(U / 2^i.val) := by
            have nonempty : ∃ j : ℕ, U / 2^j ≤ x := by
              refine ⟨2*T, ?_⟩
              convert low using 1
              unfold U
              rw [two_mul T, pow_add]
              field_simp
            let j := Nat.find nonempty
            have hj : j ≤ 2*T := by
              apply Nat.find_min'
              convert low using 1
              unfold U
              rw [two_mul T, pow_add]
              field_simp
            refine ⟨⟨j, by omega⟩, Nat.find_spec nonempty, ?_⟩
            change x ≤ 2*(U/2^j)
            by_cases hj0 : j = 0
            · simp only [hj0, pow_zero, div_one]
              have hU : 0 < U := by unfold U; positivity
              linarith
            have prev : x < U / 2^(j-1) := lt_of_not_ge (Nat.find_min nonempty
              (show j-1 < j by omega))
            have aux : (2:ℝ)^j = 2^(j-1)*2 := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            calc
              _ ≤ U / 2^(j-1) := prev.le
              _ = _ := by rw [aux]; field_simp
          have safe (ω : Ω) (all : ∀ j, ¬bad j ω) : ok ω := by
            intro d e s hs
            let N := fun t => n d e t ω
            let B := fun t => b d t ω
            let R := fun t => g d e t ω
            let D := fun (k : Bool) (t : ℕ) => z k d e t ω / (q d e t ω + R t)
            have nb (t : ℕ) (ht : t < T) : 4*I ≤ B t := (hb d t ht ω).1
            have stepN (t : ℕ) (ht : t < T) : N (t+1) = N t + D true t := by
              unfold N D R
              rw [hn d e _ ht ω, hn d e t ht.le ω, sum_range_succ]
            have estimate (k : Bool) (t : ℕ) (ht : t < T) (hN : 0 ≤ N t) :
                0 ≤ D k t ∧ D k t ≤ (μ+N t)/B t := by
              have hB : 0 < B t := by linarith only [nb t ht, iPos]
              have id : R t = B t / (μ + N t) := hg _ _ _ ht ω
              have rt : 0 < R t := by rw [id]; positivity
              have hqt := hq d e t ht ω
              obtain ⟨h0,h1⟩ := hz k d e t ht ω
              unfold D
              refine ⟨by positivity, ?_⟩
              calc
                _ ≤ 1 / R t := div_le_div₀ (by norm_num) h1 rt (by linarith only [hqt])
                _ = _ := by rw [id]; field_simp
            have hull (t : ℕ) (ht : t ≤ T) : 0 ≤ N t ∧ μ + N t ≤ μ*2^t := by
              induction t with
              | zero => simp [N, hn _ _ 0 (Nat.zero_le T)]
              | succ t ih =>
                have ht' : t < T := ht
                obtain ⟨nn, up⟩ := ih ht'.le
                obtain ⟨de, dw⟩ := estimate true t ht' nn
                have hB : 1 ≤ B t := by linarith only [nb t ht', hI]
                have aux : D true t ≤ μ + N t := dw.trans (div_le_self (by positivity) hB)
                rw [stepN t ht', pow_succ]
                exact ⟨add_nonneg nn de, by linarith only [aux, up]⟩
            have mono (r t : ℕ) (hr : r ≤ t) (ht : t ≤ T) : N r ≤ N t := by
              induction t with
              | zero => exact le_of_eq (congrArg N (Nat.eq_zero_of_le_zero hr))
              | succ t ih =>
                rcases Nat.eq_or_lt_of_le hr with h|h
                · rw [h]
                have ht' : t < T := ht
                rw [stepN t ht']
                exact le_add_of_le_of_nonneg (ih (Nat.le_of_lt_succ h) ht'.le)
                  (estimate true t ht' (hull t ht'.le).1).1
            have Bs := nb s hs
            have Bs0 : 0 < B s := by linarith only [Bs,iPos]
            have nn := (hull s hs.le).1
            have Rs : R s = B s / (μ+N s) := hg d e s hs ω
            have Rp : 0 < R s := by rw [Rs]; positivity
            have low : 4*I / (μ*2^T) ≤ R s := by
              rw [Rs]
              exact div_le_div₀ Bs0.le Bs (by positivity)
                ((hull s hs.le).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hs.le) hμ.le))
            have high : R s ≤ U := by
              rw [Rs]
              exact div_le_div₀ ((Bs0.le).trans (hb d s hs ω).2) (hb d s hs ω).2 hμ (by linarith only [nn])
            have rdec (t : ℕ) (ht : t ≤ s) : R s ≤ R t := by
              rw [Rs,show R t = B t / (μ+N t) from hg d e t (ht.trans_lt hs) ω]
              have nt := (hull t (ht.trans hs.le)).1
              exact div_le_div₀ (by linarith only [nb t (ht.trans_lt hs), iPos]) (hdec d t s ht hs ω)
                (by positivity) (by linarith only [mono t s ht hs.le])
            -- Bind the random coordinate to its earliest occurrence. The
            -- first sample itself cannot enter a predictable process.
            have unweighted (k : Bool) :
                (∑ r ∈ range (s+1), (D k r - v k d e r ω)) ≤ (μ+2*I*(μ+N s))/B s := by
              by_cases existsτ : ∃ t, t ≤ s ∧ pick d t ω = e
              · let τ := Nat.find existsτ
                obtain ⟨le, picked⟩ : τ ≤ s ∧ pick d τ ω = e := Nat.find_spec existsτ
                have hτ : τ < T := le.trans_lt hs
                have unseen (l : Bool) (r : ℕ) (hr : r < τ) : z l d e r ω = 0 :=
                  hmiss _ _ _ _ (hr.trans hτ) ω
                    (fun he => Nat.find_min existsτ hr ⟨hr.le.trans le, he⟩)
                have nτ : N τ = 0 := by
                  unfold N
                  rw [hn _ _ τ hτ.le ω]
                  exact sum_eq_zero fun r hr => by rw [unseen _ r (mem_range.mp hr), zero_div]
                have init : D k τ ≤ μ / B s := by
                  refine (estimate k τ hτ nτ.ge).2.trans ?_
                  rw [nτ, add_zero]
                  exact div_le_div_of_nonneg_left hμ.le Bs0 (hdec d τ s le hs ω)
                obtain ⟨i, il, iu⟩ := grid (R s) low high
                let j : J := (k,d,⟨τ,hτ⟩,i)
                let X := fun r => Z j r ω / (Q j r ω + G j r ω) - V j r ω
                have compliant (r : ℕ) (hr : r < s+1) : a j ≤ G j r ω := by
                  unfold G
                  by_cases h : τ < r
                  · rw [if_pos (show j.2.2.1.val < r from h)]
                    change U / 2^i.val ≤ g d (pick d τ ω) r ω
                    rw [picked]
                    exact il.trans (rdec r (Nat.le_of_lt_succ hr))
                  · rw [if_neg (show ¬j.2.2.1.val < r from h)]
                    exact il.trans high
                have tail : a j * (∑ r ∈ range (s+1), X r) < I :=
                  lt_of_not_ge (fun big => all j ⟨s+1,hs,compliant,big⟩)
                have bound : (∑ r ∈ range (s+1), X r) ≤ 2*I*(μ+N s)/B s := by
                  have ha : R s ≤ 2*a j := iu
                  calc
                    _ ≤ I / a j := ((le_div_iff₀ (ja j)).mpr (by rw [mul_comm]; exact tail.le))
                    _ ≤ (2*I) / R s := (div_le_div_iff₀ (ja j) Rp).mpr
                      (by nlinarith only [mul_le_mul_of_nonneg_left ha iPos.le])
                    _ = _ := by rw [Rs]; field_simp
                have each (r : ℕ) (hr : r ∈ range (s+1)) :
                    D k r - v k d e r ω ≤ X r + (if r = τ then D k τ else 0) := by
                  have vp := hv k d e r ((Nat.le_of_lt_succ (mem_range.mp hr)).trans_lt hs) ω
                  change D k r - v k d e r ω ≤
                    (if τ < r then z k d (pick d τ ω) r ω else 0) /
                    ((if τ < r then q d (pick d τ ω) r ω else 0) +
                      (if τ < r then g d (pick d τ ω) r ω else U)) -
                      (if τ < r then v k d (pick d τ ω) r ω else 0) + _
                  rw [picked]
                  rcases lt_trichotomy r τ with lt|eq|gt
                  · simp [lt.not_gt,lt.ne,D,unseen k r lt,vp]
                  · subst r
                    simp only [lt_self_iff_false, if_false, zero_div, sub_zero, if_true, zero_add]
                    exact sub_le_self _ vp
                  · simp [gt,gt.ne',D,R]
                refine (sum_le_sum each).trans ?_
                rw [sum_add_distrib, sum_ite_eq' (range (s+1)) τ,
                  if_pos (mem_range.mpr (Nat.lt_succ_of_le le))]
                convert add_le_add bound init using 1
                ring
              · have rhs : 0 ≤ (μ+2*I*(μ+N s))/B s := by positivity
                refine le_trans (sum_nonpos ?_) rhs
                intro r hr
                have h := Nat.le_of_lt_succ (mem_range.mp hr)
                have notpicked : pick d r ω ≠ e := fun a => existsτ ⟨r,h,a⟩
                unfold D
                rw [hmiss _ _ _ _ (h.trans_lt hs) ω notpicked, zero_div, zero_sub]
                exact neg_nonpos.mpr (hv _ _ _ _ (h.trans_lt hs) ω)
            have ps : 0 ≤ P d e (s+1) ω :=
              sum_nonneg fun r hr => hv _ _ _ r ((Nat.le_of_lt_succ (mem_range.mp hr)).trans_lt hs) ω
            have counts : N (s+1) ≤ 2*μ+2*P d e (s+1) ω := by
              have reach := unweighted true
              rw [sum_sub_distrib] at reach
              change (∑ r ∈ range (s+1), D true r) - P d e (s+1) ω ≤ _ at reach
              have nh : N (s+1) = ∑ r ∈ range (s+1), D true r := hn d e _ hs ω
              rw [← nh] at reach
              have ub : (μ + 2 * I * (μ + N s)) / B s ≤ μ + N s / 2 := by
                apply (div_le_iff₀ Bs0).mpr
                have monoB := mul_le_mul_of_nonneg_left Bs (show 0 ≤ μ + N s/2 by positivity)
                linarith only [monoB, mul_le_mul_of_nonneg_left hI hμ.le, hμ]
              linarith only [reach,ub,mono s (s+1) (by omega) hs]
            refine ⟨counts,(unweighted false).trans ?_⟩
            rw [div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right ?_ Bs0.le
            have x := mul_le_mul_of_nonneg_left
              ((mono s (s+1) (by omega) hs).trans counts) iPos.le
            linarith only [x,mul_le_mul_of_nonneg_left hI hμ.le,mul_nonneg iPos.le ps]
          -- The grid and the two estimators are the only multiplicity costs
          -- besides the H*T possible discovery opportunities.
          have cover (ω : Ω) :
              w ω ≤ (if ok ω then w ω else 0) + ∑ j : J, if bad j ω then w ω else 0 := by
            have pos (j : J) (_ : j ∈ (univ : Finset J)) :
                0 ≤ (if bad j ω then w ω else 0) := by split <;> first | exact hw ω | exact le_rfl
            by_cases h : ok ω
            · rw [if_pos h]
              exact le_add_of_nonneg_right (sum_nonneg pos)
            · rw [if_neg h, zero_add]
              obtain ⟨j,hj⟩ : ∃ j, bad j ω := by
                by_contra! contra
                exact h (safe ω contra)
              simpa only [if_pos hj] using
                (single_le_sum (f := fun j : J => if bad j ω then w ω else 0) pos (mem_univ j))
          have p := sum_le_sum (s := univ) (fun ω _ => cover ω)
          rw [hnorm,sum_add_distrib,sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset J))] at p
          have bound := sum_le_sum (s := (univ : Finset J)) (fun j _ => be j)
          simp only [sum_const,card_univ,J,Fintype.card_prod,Fintype.card_bool,
            Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at bound
          linarith only [p,bound]
        have rg {Ω U : Type} [Fintype Ω] (w : Ω → ℝ)
            (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
            (T H : ℕ) (hT : 0 < T) (hH : 0 < H)
            (K : Fin 2 → ℕ) (I L δ κ M : ℝ) (hM : 1 ≤ M) (hd : 0 < δ) (hd' : δ < 1)
            (eI : I = log (16 * H * ((T:ℝ)+1)^4 / δ)) (eL : L = log (4+2*(T:ℝ)/M))
            (hk : 1 ≤ κ)
            (x p : Fin 2 → ℕ → Ω → ℝ)
            (hx : ∀ i t, t < T → ∀ ω, x i t ω ∈ Set.Icc (0:ℝ) 1)
            (hp : ∀ i t, t < T → ∀ ω, p i t ω ∈ Set.Icc (0:ℝ) 1)
            (hmean : ∀ i t, t < T → ∀ f : Ω → ℝ,
              (∀ ω η, p i t ω = p i t η →
                (∀ r < t, x i r ω = x i r η ∧ p i r ω = p i r η) → f ω = f η) →
              ∑ ω, w ω * (f ω * (x i t ω - p i t ω)) = 0)
            (V : (i : Fin 2) → Ω → Fin (K i) → ℕ)
            (hV : ∀ i ω h, 1 ≤ V i ω h ∧ V i ω h ≤ T)
            (R Rhat : Fin 2 → Ω → U → ℝ) (gap : Ω → ℝ)
            (hgap : ∀ ω, ∃ u : Fin 2 → U, T * gap ω = ∑ i, R i ω (u i))
            (D : (i : Fin 2) → Ω → Fin (K i) → ℝ)
            (m : (i : Fin 2) → Ω → U → Fin (K i) → ℕ → ℝ)
            (P err : (i : Fin 2) → Ω → Fin (K i) → ℕ → ℝ)
            (n : (i : Fin 2) → Ω → Fin (K i) → ℕ → ℕ → ℝ)
            (Q Z : (i : Fin 2) → Ω → Fin (K i) → ℕ → ℝ)
            (A J : (i : Fin 2) → Ω → Fin (K i) → ℕ → ℕ)
            (hhist : ∀ i ω h t, t < T → A i ω h t < V i ω h ∧
               A i ω h t ≤ J i ω h t ∧ 0 ≤ Q i ω h t ∧ Z i ω h t ∈ Set.Icc (0:ℝ) 1)
            (hinit : ∀ i ω h j, j < V i ω h → n i ω h j 0 = 0)
            (hupdate : ∀ i ω h j, j < V i ω h → ∀ t < T,
               let b := 4*I + κ*√(T:ℝ)/√((J i ω h t:ℝ)+1)
               n i ω h j (t+1) = n i ω h j t + if A i ω h t = j then
                 1 / (M * Q i ω h t + b / (1 + n i ω h j t)) else 0)
            (hDdef : ∀ i ω h, D i ω h =
               ∑ t ∈ range T, (Z i ω h t - Q i ω h t * (Z i ω h t / (Q i ω h t +
                 (4*I+κ*√(T:ℝ)/√((J i ω h t:ℝ)+1))/(M*(1+n i ω h (A i ω h t) t))))))
            (hmass : ∀ i ω u h, (∀ j < V i ω h, m i ω u h j ∈ Set.Icc (0:ℝ) 1) ∧
              ∑ j ∈ range (V i ω h), m i ω u h j * P i ω h j ≤ T)
            (hdiff : ∀ i ω u, R i ω u ≤ Rhat i ω u +
               K i * (∑ t ∈ range T, (x i t ω - p i t ω)) +
               ∑ h, (D i ω h + ∑ j ∈ range (V i ω h), m i ω u h j * err i ω h j))
            (G : Fin 2 → Ω → Prop) [∀ i ω, Decidable (G i ω)]
            (hG : ∀ i, (∑ ω, if G i ω then 0 else w ω) ≤
                2 * (H:ℝ) * T * (2*(T:ℝ)+1) * exp (-I))
            (hcnt : ∀ i ω, G i ω → ∀ h j, j < V i ω h →
               n i ω h j T ≤ 2+2*(T:ℝ)/M)
            (herr : ∀ i ω, G i ω → ∀ h j, j < V i ω h →
               err i ω h j ≤ 7 * I / (4 * I + κ / √((1+(V i ω h:ℝ))/T)) * (M+P i ω h j))
            (hest : ∀ i ω, G i ω → (∀ h, M * (V i ω h:ℝ) ≤ T) → ∀ u, Rhat i ω u ≤
               ∑ h, ((6*L+7) * T * √((1+(V i ω h:ℝ))/T) + L*√((T:ℝ)*V i ω h))) :
            let eligible := fun i ω => ∀ h, M * (V i ω h:ℝ) ≤ T
            let C := √2*(6*L+7)+L+√(8*I*L)+4*κ*L+14*√2*I/κ+√(I/2)
            let S := fun i ω => ∑ h, √((T:ℝ)*V i ω h)
            (κ = 1 → C ≤ 48*I) ∧ (κ = √(I/L) → C ≤ 48*√(I*L)) ∧
            (M = 1 → ∀ i ω, eligible i ω) ∧
            ∃ B : Fin 2 → Ω → Bool,
              (∀ i, (∑ ω, if B i ω then w ω else 0) ≤
                (2 * (H:ℝ) * T * (2*(T:ℝ)+1) + 1) * exp (-I)) ∧
              (∀ i ω, B i ω = false → eligible i ω → ∀ u, R i ω u ≤ C * S i ω) ∧
              (∑ ω, if B 0 ω || B 1 ω then w ω else 0) ≤ δ ∧
              (∀ ω, B 0 ω = false → B 1 ω = false → eligible 0 ω → eligible 1 ω →
                 gap ω ≤ C / √(T:ℝ) * ∑ i, ∑ h, √(V i ω h:ℝ)) := by
          clear ct
          intro eligible C S
          have mp : 0 < M := by linarith
          have tpos : (0:ℝ) < T := by exact_mod_cast hT
          have hpos : (1:ℝ) ≤ H := by exact_mod_cast hH
          have hl : 1 ≤ L := by
            rw [eL]
            exact (le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9, show (0:ℝ) ≤ 2*T/M by positivity])
          have hi : L ≤ I := by
            rw [eI,eL]
            apply log_le_log (by positivity)
            have cut : 2*(T:ℝ)/M ≤ 2*T := (div_le_iff₀ mp).mpr (by nlinarith)
            apply le_trans (add_le_add (le_refl _) cut)
            apply (le_div_iff₀ hd).mpr
            have hc := mul_le_mul_of_nonneg_left hd'.le (show 0 ≤ 4+2*(T:ℝ) by positivity)
            have hg := mul_le_mul_of_nonneg_right hpos (show 0 ≤ ((T:ℝ)+1)^4 by positivity)
            linarith [show (4:ℝ)+2*T ≤ 16*((T:ℝ)+1)^4 from by
              nlinarith [pow_nonneg tpos.le 3, pow_nonneg tpos.le 4]]
          have hI : 0 < I := by linarith
          have hL : 0 < L := by linarith
          have hκ : 0 < κ := by linarith
          have hIL : L ≤ √(I*L) := by
            exact (Real.le_sqrt hL.le (by positivity)).mpr (by nlinarith)
          have hLI : √(I*L) ≤ I := by
            exact Real.sqrt_le_iff.mpr ⟨hI.le,by nlinarith⟩
          have small : √(I/2) ≤ √(I*L) := sqrt_le_sqrt (by nlinarith)
          have bound (X : ℝ) (LX : L ≤ X) (sX : √(I*L) ≤ X)
              (k1 : κ*L ≤ X) (k2 : I/κ ≤ X) : C ≤ 48 * X := by
            have Xp : 0 ≤ X := by linarith
            have r2 : √2 ≤ (10:ℝ)/7 := Real.sqrt_le_iff.mpr (by norm_num)
            have r8 : √8 ≤ (3:ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
            have l1 : √2*(6*L+7) ≤ (10:ℝ)/7 * (13*X) :=
              mul_le_mul r2 (by linarith) (by linarith) (by norm_num)
            have l2 : √(8*I*L) ≤ 3*X := by
              rw [mul_assoc, sqrt_mul (by norm_num)]
              exact mul_le_mul r8 sX (by positivity) (by norm_num)
            have l3 : 14 * √2 * I / κ ≤ 14 * (10:ℝ)/7 * X := by
              rw [mul_div_assoc, mul_div_assoc]
              have h := mul_le_mul r2 k2 (by positivity) (by norm_num : (0:ℝ) ≤ 10/7)
              linarith
            unfold C
            linarith
          constructor
          · intro he
            exact bound I hi hLI (by rw [he,one_mul]; exact hi) (by rw [he,div_one])
          constructor
          · intro he
            have hh : κ * L = √(I*L) := by
              rw [he, sqrt_div hI.le, sqrt_mul hI.le, div_mul_eq_mul_div,
                div_eq_iff (by positivity)]
              rw [mul_assoc, Real.mul_self_sqrt hL.le]
            have h2 : I/κ = √(I*L) := by
              rw [div_eq_iff hκ.ne', he, sqrt_div hI.le, sqrt_mul hI.le]
              field_simp
              nlinarith [sq_sqrt hI.le]
            exact bound _ hIL le_rfl hh.le h2.le
          constructor
          · intro hm i ω h
            rw [hm,one_mul]
            exact_mod_cast (hV i ω h).2
          have tail (i : Fin 2) :
            (∑ ω, if √((T:ℝ) * I / 2) < ∑ t ∈ range T, (x i t ω - p i t ω) then w ω else 0)
              ≤ exp (-I) := by
            let x := x i
            let p := p i
            have hx := hx i
            have hp := hp i
            have hmean := hmean i
            have mgf (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
                1-p + p * exp s ≤ exp (s*p + s^2/8) := by
              let a (x : ℝ) := p * exp x
              let d (x : ℝ) := 1 - p + a x
              have dpos (x : ℝ) : 0 < d x := by
                unfold d a
                rcases hp.eq_or_lt with h|h
                · simp [← h]
                · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h (exp_pos x))
              have da (x : ℝ) : HasDerivAt a (a x) x := (Real.hasDerivAt_exp x).const_mul p
              have dd (x : ℝ) : HasDerivAt d (a x) x := (da x).const_add (1-p)
              let f (x : ℝ) := p + x / 4 - a x / d x
              have df (x : ℝ) : HasDerivAt f (1/4 - (a x * d x - a x * a x) / d x ^ 2) x := by
                exact (((hasDerivAt_id' x).div_const 4).const_add p).sub
                  ((da x).div (dd x) (dpos x).ne')
              have fmono : Monotone f := by
                have m := monotoneOn_of_deriv_nonneg (convex_univ (𝕜 := ℝ) (E := ℝ))
                  (f := f) (fun x _ => (df x).continuousAt.continuousWithinAt)
                  (fun x _ => (df x).differentiableAt.differentiableWithinAt) (by
                    intro x _
                    rw [(df x).deriv, sub_nonneg]
                    exact (div_le_iff₀ (pow_pos (dpos x) 2)).mpr (by nlinarith [sq_nonneg (d x - 2*a x)]))
                exact fun _ _ h => m (Set.mem_univ _) (Set.mem_univ _) h
              let g (x : ℝ) := x*p + x^2/8 - log (d x)
              have dg (x : ℝ) : HasDerivAt g (f x) x := by
                convert (((hasDerivAt_id' x).mul_const p).add
                  (((hasDerivAt_id' x).pow 2).div_const 8)).sub
                  ((dd x).log (dpos x).ne') using 1
                all_goals first | rfl | (unfold f; ring)
              have ng : MonotoneOn g (Set.Ici 0) := by
                apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
                  (fun x _ => (dg x).continuousAt.continuousWithinAt)
                  (fun x _ => (dg x).differentiableAt.differentiableWithinAt)
                intro x hx
                rw [(dg x).deriv]
                have h := fmono (show 0 ≤ x from interior_subset hx)
                have f0 : f 0 = 0 := by simp [f, a, d, sub_add_cancel]
                rwa [f0] at h
              have g0 : g 0 = 0 := by simp [g, d, a, sub_add_cancel]
              have h := ng (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
              rw [g0] at h
              exact (log_le_iff_le_exp (dpos s)).mp (sub_nonneg.mp h)
            let τ := √((T:ℝ)*I/2)
            let s := 4*τ/T
            have tpos : (0:ℝ) < T := by exact_mod_cast hT
            have hs : 0 < s := by unfold s τ; positivity
            let R (t : ℕ) (ω : Ω) := ∑ r ∈ range t, (x r ω - p r ω)
            let M (t : ℕ) (ω : Ω) := exp (s*R t ω - (t:ℝ)*s^2/8)
            let f (t : ℕ) (ω : Ω) := M t ω * ((exp s-1)/exp (s*p t ω + s^2/8))
            have bound (t : ℕ) (ht : t ≤ T) : ∑ ω, w ω * M t ω ≤ 1 := by
              induction t with
              | zero => simp [M, R, hnorm]
              | succ t ih =>
                have meas (ω η : Ω) (h : p t ω = p t η)
                    (h' : ∀ r < t, x r ω = x r η ∧ p r ω = p r η) : f t ω = f t η := by
                  have eq : R t ω = R t η := by
                    apply sum_congr rfl
                    intro r hr
                    rw [(h' r (mem_range.mp hr)).1, (h' r (mem_range.mp hr)).2]
                  unfold f M
                  rw [eq, h]
                have step (ω : Ω) : M (t+1) ω ≤ M t ω + f t ω * (x t ω - p t ω) := by
                  obtain ⟨hl,hu⟩ := hx t ht ω
                  obtain ⟨pl,pu⟩ := hp t ht ω
                  have ch := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ s)
                    (sub_nonneg.mpr hu) hl (sub_add_cancel 1 (x t ω))
                  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at ch
                  have hh : exp (s * x t ω) / exp (s * p t ω + s^2 / 8) ≤
                      1 + (exp s - 1) / exp (s * p t ω + s^2 / 8) * (x t ω - p t ω) := by
                    rw [mul_comm s (x t ω), div_mul_eq_mul_div (exp s - 1) (exp (s * p t ω + s^2 / 8)) (x t ω - p t ω), one_add_div (exp_pos _).ne']
                    apply div_le_div_of_nonneg_right _ (exp_pos _).le
                    linarith [mgf _ pl pu s hs.le]
                  have eq : M (t+1) ω = M t ω * (exp (s * x t ω) / exp (s * p t ω + s^2 / 8)) := by
                    unfold M R
                    rw [sum_range_succ, Nat.cast_add, Nat.cast_one, ← exp_sub, ← exp_add]
                    congr 1
                    ring
                  rw [eq]
                  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ M t ω from (exp_pos _).le)).trans ?_
                  unfold f
                  exact le_of_eq (by ring)
                refine (sum_le_sum (s := univ) (fun ω _ =>
                  mul_le_mul_of_nonneg_left (step ω) (hw ω))).trans ?_
                have he : ∑ ω, w ω * (f t ω * (x t ω - p t ω)) = 0 := hmean t ht (f t) meas
                simp only [mul_add, sum_add_distrib, he, add_zero]
                exact ih (by omega)
            have th : s*τ - (T:ℝ)*s^2/8 = I := by
              have q : τ^2 = (T:ℝ)*I/2 := sq_sqrt (by positivity)
              unfold s
              field_simp
              linarith
            apply (mul_le_mul_iff_left₀ (exp_pos I)).mp
            rw [← exp_add, neg_add_cancel, exp_zero, sum_mul]
            refine le_trans (sum_le_sum ?_) (bound T le_rfl)
            intro ω _
            split
            · rename_i h
              apply mul_le_mul_of_nonneg_left _ (hw ω)
              apply Real.exp_le_exp.mpr
              rw [← th]
              exact sub_le_sub (mul_le_mul_of_nonneg_left h.le hs.le) le_rfl
            · rw [zero_mul]
              exact mul_nonneg (hw ω) (exp_pos _).le
          let B (i : Fin 2) (ω : Ω) : Bool := decide (¬G i ω ∨
            √((T:ℝ)*I/2) < ∑ t ∈ range T, (x i t ω - p i t ω))
          have prob (i : Fin 2) : (∑ ω, if B i ω then w ω else 0) ≤
              (2*(H:ℝ)*T*(2*(T:ℝ)+1)+1) * exp (-I) := by
            rw [add_mul, one_mul]
            refine le_trans ?_ (add_le_add (hG i) (tail i))
            rw [← sum_add_distrib]
            apply sum_le_sum
            intro ω _
            simp only [B, decide_eq_true_eq]
            by_cases h : G i ω
            · simp [h]
            · simp [h]
              split <;> linarith [hw ω]
          have joint : (∑ ω, if B 0 ω || B 1 ω then w ω else 0) ≤ δ := by
            have h0 : (∑ ω, if B 0 ω || B 1 ω then w ω else 0) ≤
                (2*(H:ℝ)*T*(2*(T:ℝ)+1)+1) * exp (-I) +
                (2*(H:ℝ)*T*(2*(T:ℝ)+1)+1) * exp (-I) := by
              refine le_trans ?_ (add_le_add (prob 0) (prob 1))
              rw [← sum_add_distrib]
              apply sum_le_sum
              intro ω _
              cases u : B 0 ω <;> cases v : B 1 ω <;> simp [hw ω]
            refine h0.trans ?_
            have h1 : (0:ℝ) < H := by positivity
            rw [← two_mul, ← mul_assoc, exp_neg, eI, exp_log (by positivity), inv_div,
              ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm δ]
            apply mul_le_mul_of_nonneg_right _ hd.le
            have h2 := mul_le_mul_of_nonneg_left (show 4*(T:ℝ)*(2*T+1)+2 ≤ 16*((T:ℝ)+1)^4 from by
              nlinarith [pow_nonneg tpos.le 3, pow_nonneg tpos.le 4]) h1.le
            linarith
          have account (N : ℕ) (Q Z : ℕ → ℝ) (A J : ℕ → ℕ) (n : ℕ → ℕ → ℝ)
              (hx : ∀ t < T, A t < N ∧ A t ≤ J t ∧ 0 ≤ Q t ∧ Z t ∈ Set.Icc (0:ℝ) 1)
              (init : ∀ j < N, n j 0 = 0)
              (recn : ∀ j < N, ∀ t < T,
                let b := 4*I + κ*√(T:ℝ)/√((J t:ℝ)+1)
                n j (t+1) = n j t + if A t = j then
                  1 / (M * Q t + b / (1 + n j t)) else 0) :
              let d := ∑ t ∈ range T, (Z t - Q t*(Z t / (Q t +
                (4*I+κ*√(T:ℝ)/√((J t:ℝ)+1))/(M*(1+n (A t) t)))))
              d ≤ T ∧ d ≤ ∑ j ∈ range N, (4*I + κ*√(T:ℝ)/√((j:ℝ)+1)) *
                ∑ t ∈ range T, (n j (t+1) - n j t) / (1 + n j t) ∧
              (∀ j < N, ∀ t < T, 0 ≤ n j t ∧ n j t ≤ n j (t+1) ∧
                n j (t+1) - n j t ≤ 1 + n j t) := by
            intro d
            let B (j : ℕ) := 4*I + κ*√(T:ℝ)/√((j:ℝ)+1)
            have big (j : ℕ) : 1 ≤ B j := by
              unfold B
              exact le_add_of_le_of_nonneg (by linarith) (by positivity)
            have incr (j : ℕ) (hj : j < N) (t : ℕ) (ht : t < T) (nn : 0 ≤ n j t) :
                n j t ≤ n j (t+1) ∧ n j (t+1) - n j t ≤ 1 + n j t := by
              have q := (hx t ht).2.2.1
              have h : 0 < 1+n j t := by linarith
              have y : 0 < M * Q t + B (J t) / (1+n j t) := by unfold B; positivity
              have eq := recn j hj t ht
              dsimp only at eq
              rw [eq]
              split
              · refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
                rw [add_sub_cancel_left]
                apply (div_le_iff₀ y).mpr
                rw [mul_add, mul_div_cancel₀ _ h.ne']
                exact le_add_of_nonneg_of_le (by positivity) (big _)
              · simp; linarith
            have nonneg (j : ℕ) (hj : j < N) (t : ℕ) (ht : t ≤ T) : 0 ≤ n j t := by
              induction t with
              | zero => rw [init j hj]
              | succ t ih => exact (ih (by omega)).trans (incr j hj t ht (ih (by omega))).1
            refine ⟨?_,?_,fun j hj t ht => ⟨nonneg j hj t ht.le, incr j hj t ht (nonneg j hj t ht.le)⟩⟩
            · have h : (T:ℝ) = ∑ _t ∈ range T, (1:ℝ) := by simp
              apply le_trans _ h.ge
              refine sum_le_sum ?_
              intro t ht
              obtain ⟨ha,_,q,l,u⟩ := hx t (mem_range.mp ht)
              have n0 := nonneg _ ha t (mem_range.mp ht).le
              exact (sub_le_self _ (by positivity)).trans u
            · simp_rw [mul_sum]
              rw [sum_comm (s := range N)]
              refine sum_le_sum ?_
              intro t ht
              have ht' := mem_range.mp ht
              obtain ⟨ha,hj,q,l,u⟩ := hx t ht'
              have n0 := nonneg _ ha t ht'.le
              have z := (incr _ ha t ht' n0).1
              let k := A t
              have bl : B (J t) ≤ B k := by unfold B k; gcongr
              have h1 : Z t * B (J t) ≤ B k := by
                exact (mul_le_of_le_one_left (by unfold B; positivity) u).trans bl
              have hn : 0 < 1+n k t := by unfold k; linarith
              have hh : 0 < B (J t) := by linarith [big (J t)]
              have div1 : 0 < Q t + B (J t)/(M*(1+n k t)) := by positivity
              have div2 : 0 < M * Q t + B (J t) / (1+n k t) := by positivity
              apply le_trans _ (single_le_sum (f := fun j => B j *
                  ((n j (t+1) - n j t) / (1+n j t))) (fun j hjj => by
                have a := nonneg j (mem_range.mp hjj) t ht'.le
                have b := sub_nonneg.mpr (incr j (mem_range.mp hjj) t ht' a).1
                unfold B; positivity) (mem_range.mpr ha))
              change Z t - Q t * (Z t / (Q t + B (J t) / (M*(1+n k t)))) ≤ _
              calc
                _ = Z t * B (J t) * ((n k (t+1) - n k t)/(1+n k t)) := by
                  have re : n k (t+1) = n k t + 1/(M*Q t + B (J t)/(1+n k t)) := by
                    simpa only [k,B,if_true] using recn k ha t ht'
                  rw [re,add_sub_cancel_left]
                  field_simp
                  ring
                _ ≤ _ := mul_le_mul_of_nonneg_right h1
                  (div_nonneg (sub_nonneg.mpr z) hn.le)
          have hD (i : Fin 2) (ω : Ω) (h : Fin (K i)) : D i ω h ≤ T ∧ D i ω h ≤
              ∑ j ∈ range (V i ω h), (4*I + κ*√(T:ℝ)/√((j:ℝ)+1)) *
                ∑ t ∈ range T, (n i ω h j (t+1) - n i ω h j t) / (1 + n i ω h j t) := by
            have H' := account (V i ω h) (Q i ω h) (Z i ω h) (A i ω h) (J i ω h) (n i ω h)
              (hhist i ω h) (hinit i ω h) (hupdate i ω h)
            rw [hDdef]
            exact ⟨H'.1, H'.2.1⟩
          have offset (i : Fin 2) (ω : Ω) (hgood : G i ω) (h : Fin (K i)) :
              D i ω h ≤ (√(8*I*L)+4*κ*L)*√((T:ℝ)*V i ω h) := by
            let N := V i ω h
            have charge (j : ℕ) (hj : j < N) :
                (∑ t ∈ range T, (n i ω h j (t+1) - n i ω h j t) / (1 + n i ω h j t)) ≤ 2*L := by
              have start := hinit i ω h j hj
              have cap := hcnt i ω hgood h j hj
              have step := (account (V i ω h) (Q i ω h) (Z i ω h) (A i ω h) (J i ω h) (n i ω h)
                (hhist i ω h) (hinit i ω h) (hupdate i ω h)).2.2 j hj
              let m := n i ω h j
              have nc : 0 ≤ m T := by
                rcases T with _|k
                · omega
                · exact le_trans (step k (by omega)).1 (step k (by omega)).2.1
              calc
                _ ≤ ∑ t ∈ range T, (2*log (1+m (t+1))-2*log (1+m t)) := by
                  refine sum_le_sum ?_
                  intro t ht
                  obtain ⟨a,b,c⟩ := step t (mem_range.mp ht)
                  change (m (t+1) - m t)/(1+m t) ≤ _
                  have ap : 0 < 1+m t := by unfold m; linarith
                  have bp : 0 < 1+m (t+1) := by unfold m; linarith
                  have e := Real.log_le_sub_one_of_pos (div_pos ap bp)
                  rw [Real.log_div ap.ne' bp.ne'] at e
                  have q : (m (t+1) - m t)/(1+m t) ≤ 2*(1-(1+m t)/(1+m (t+1))) := by
                    have sub : 1 - (1+m t)/(1+m (t+1)) = (m (t+1)-m t)/(1+m (t+1)) := by
                      field_simp
                      ring
                    rw [sub, ← mul_div_assoc, div_le_div_iff₀ ap bp]
                    have fact := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)
                    unfold m
                    linarith
                  linarith
                _ = 2*log (1+m T) := by
                  rw [sum_range_sub (fun k => 2*log (1+m k))]
                  simp [m,start]
                _ ≤ 2*L := by
                  rw [eL]
                  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
                    (by unfold m; linarith)) (by norm_num)
            have series : ∑ j ∈ range N, 1 / √((j:ℝ)+1) ≤ 2 * √(N:ℝ) := by
              calc
                _ ≤ ∑ j ∈ range N, (2*√(↑(j+1):ℝ) - 2*√(j:ℝ)) := by
                  refine sum_le_sum ?_
                  intro j _
                  have A := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
                  have B := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (j+1))
                  push_cast at B ⊢
                  rw [div_le_iff₀ (by positivity : 0 < √((j:ℝ)+1))]
                  nlinarith only [A, B, sq_nonneg (√((j:ℝ)+1) - √(j:ℝ))]
                _ = _ := by
                  rw [sum_range_sub (fun k => 2 * √(k:ℝ))]
                  simp
            have upper : D i ω h ≤ 8*I*L*N + 4*κ*L*√((T:ℝ)*N) := by
              apply (hD i ω h).2.trans
              calc
                _ ≤ ∑ j ∈ range N, (4*I + κ*√(T:ℝ)/√((j:ℝ)+1)) * (2*L) := by
                  exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (charge j (mem_range.mp hj))
                    (by positivity))
                _ = (4*I*N + κ*√(T:ℝ)*(∑ j ∈ range N, 1 / √((j:ℝ)+1))) * (2*L) := by
                  rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
                  congr 2
                  · ring
                  · apply sum_congr rfl
                    intro j _
                    ring
                _ ≤ (4*I*N + κ*√(T:ℝ)*(2*√(N:ℝ))) * (2*L) := by gcongr
                _ = _ := by rw [Real.sqrt_mul tpos.le]; ring
            have cap : min (T:ℝ) (8*I*L*N) ≤ √(8*I*L)*√((T:ℝ)*N) := by
              rw [← Real.sqrt_mul (by positivity)]
              apply (le_sqrt (by positivity) (by positivity)).mpr
              rw [sq]
              refine (mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) tpos.le).trans ?_
              exact le_of_eq (by ring)
            rw [add_mul]
            apply (sub_le_iff_le_add).mp
            apply le_trans _ cap
            apply le_min
            · exact (sub_le_self _ (by positivity)).trans (hD i ω h).1
            · exact sub_le_iff_le_add.mpr upper
          have endrate (m : ℕ) (hm : 1 ≤ m) :
              T * √((1+(m:ℝ))/T) ≤ √2 * √((T:ℝ)*m) := by
            have mpos : 1 ≤ (m:ℝ) := by exact_mod_cast hm
            apply (sq_le_sq₀ (by positivity) (by positivity)).mp
            rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by norm_num), sq_sqrt (by positivity)]
            rw [sq, mul_assoc (T:ℝ) (T:ℝ), mul_div_cancel₀ _ tpos.ne']
            nlinarith
          have cmp (i : Fin 2) (ω : Ω) (hgood : G i ω) (safe : eligible i ω) (u : U) (h : Fin (K i)) :
              (∑ j ∈ range (V i ω h), m i ω u h j * err i ω h j) ≤
                14*√2*I/κ*√((T:ℝ)*V i ω h) := by
            let N := V i ω h
            let r := √((1+(N:ℝ))/T)
            let b := 4 * I + κ / r
            have rp : 0 < r := by unfold r; positivity
            have bp : 0 < b := by unfold b; positivity
            have tm : M * (N:ℝ) ≤ T := safe h
            have sm : ∑ j ∈ range N, m i ω u h j ≤ (N:ℝ) := by
              simpa using sum_le_sum (s := range N) (fun j hj => ((hmass i ω u h).1 j (mem_range.mp hj)).2)
            calc
              _ ≤ ∑ j ∈ range N, 7*I/b * (M * m i ω u h j + m i ω u h j * P i ω h j) := by
                apply sum_le_sum
                intro j hj
                have hj' := mem_range.mp hj
                exact (mul_le_mul_of_nonneg_left (herr i ω hgood h j hj')
                  ((hmass i ω u h).1 j hj').1).trans (le_of_eq (by change _ * (7*I/b*(M+_)) = _; ring))
              _ ≤ 7*I/b * (2*T) := by
                rw [← mul_sum, sum_add_distrib]
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [two_mul]
                rw [← mul_sum]
                exact add_le_add ((mul_le_mul_of_nonneg_left sm mp.le).trans tm) (hmass i ω u h).2
              _ ≤ 7*I/(κ/r) * (2*T) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by unfold b; linarith)
              _ = 14*I/κ * ((T:ℝ)*r) := by field_simp; ring
              _ ≤ 14*I/κ * (√2 * √((T:ℝ)*N)) := by
                exact mul_le_mul_of_nonneg_left (endrate N (hV i ω h).1) (by positivity)
              _ = _ := by unfold N; ring
          have reg (i : Fin 2) (ω : Ω) (hB : B i ω = false) (safe : eligible i ω) (u : U) : R i ω u ≤ C * S i ω := by
            simp only [B, decide_eq_false_iff_not, not_or, not_not, not_lt] at hB
            have samp : (K i:ℝ) * (∑ t ∈ range T, (x i t ω - p i t ω)) ≤
                ∑ h : Fin (K i), √(I/2) * √((T:ℝ)*V i ω h) := by
              have hh : (K i:ℝ)*√((T:ℝ)*I/2) =
                  ∑ _h : Fin (K i), √((T:ℝ)*I/2) := by simp
              apply (mul_le_mul_of_nonneg_left hB.2 (by positivity : 0 ≤ (K i:ℝ))).trans
              rw [hh]
              apply sum_le_sum
              intro h _
              have hv : 1 ≤ (V i ω h : ℝ) := by exact_mod_cast (hV i ω h).1
              rw [← sqrt_mul (by positivity)]
              apply sqrt_le_sqrt
              nlinarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ (T:ℝ)*I by positivity)]
            apply (hdiff i ω u).trans
            apply (add_le_add (add_le_add (hest i ω hB.1 safe u) samp) (le_refl _)).trans
            unfold S
            rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
            apply sum_le_sum
            intro h _
            have a := mul_le_mul_of_nonneg_left (endrate _ (hV i ω h).1)
                (show 0 ≤ 6*L+7 by linarith)
            unfold C
            linarith only [a, offset i ω hB.1 h, cmp i ω hB.1 safe u h]
          refine ⟨B,prob,reg,joint,?_⟩
          intro ω h0 h1 e0 e1
          have safe : ∀ i, eligible i ω := by intro i; fin_cases i <;> assumption
          obtain ⟨u,he⟩ := hgap ω
          have good : ∀ i, B i ω = false := by intro i; fin_cases i <;> assumption
          apply le_of_mul_le_mul_left _ tpos
          rw [he]
          apply (sum_le_sum (s := univ) (fun i _ => reg i ω (good i) (safe i) (u i))).trans
          unfold S
          simp only [sqrt_mul tpos.le, ← mul_sum]
          have ts : 0 < √(T:ℝ) := by positivity
          apply le_of_eq
          field_simp
          rw [Real.sq_sqrt tpos.le]
          ring
        have avgid : ∀ {E Z : Type} [Fintype E] [Fintype Z] (T _H : ℕ) (_ht : 0 < T)
            (K : Fin 2 → ℕ)
            (Q : (i : Fin 2) → Set (Fin (K i) × E → ℝ))
            (_cv : ∀ i, Convex ℝ (Q i)) (_cp : ∀ i, IsCompact (Q i))
            (ix : (i : Fin 2) → Z → Option (Fin (K i) × E)) (chance reward : Z → ℝ)
            (_law : ∀ u ∈ Q 0, ∀ v ∈ Q 1, ∑ z, chance z * (ix 0 z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) v = 1)
            (q ℓ : (i : Fin 2) → ℕ → Fin (K i) × E → ℝ)
            (_feas : ∀ i t, t < T → q i t ∈ Q i),
            let J := fun (u : Fin (K 0) × E → ℝ) (v : Fin (K 1) × E → ℝ) =>
              ∑ z, chance z * (ix 0 z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) v * reward z
            let loss := fun i t (u : Fin (K i) × E → ℝ) => ∑ h, ∑ e, u (h,e) * ℓ i t (h,e)
            let avg := fun i => ∑ t : Fin T, (T:ℝ)⁻¹ • q i t.val
            let gap := sSup ((fun w => J w (avg 1)) '' Q 0) - sInf (J (avg 0) '' Q 1)
            let R := fun i (u : Fin (K i) × E → ℝ) =>
              ∑ t ∈ range T, ∑ h, ∑ e, (q i t (h,e) - u (h,e))*ℓ i t (h,e)
            (∀ t < T, ∀ u ∈ Q 0, loss 0 t (q 0 t) - loss 0 t u = J u (q 1 t) - J (q 0 t) (q 1 t)) →
            (∀ t < T, ∀ v ∈ Q 1, loss 1 t (q 1 t) - loss 1 t v = J (q 0 t) (q 1 t) - J (q 0 t) v) →
            (∀ i, avg i ∈ Q i) ∧ (∃ u : (i : Fin 2) → ↥(Q i),
              (∀ i, IsGreatest ((R i) '' Q i) (R i (u i))) ∧
              (T:ℝ) * gap = ∑ i, R i (u i)) := by
          clear ct rg
          intro E Z _ _ T _H ht K Q cv cp ix chance reward _law q ℓ feas J loss avg gap R lx ly
          have pos : 0 < (T : ℝ) := by exact_mod_cast ht
          have norm : (∑ _t : Fin T, (T:ℝ)⁻¹) = 1 := by simp [pos.ne']
          have av (i) : avg i ∈ Q i :=
            (cv i).sum_mem (fun _ _ => by positivity) norm (fun t _ => feas i _ t.isLt)
          have readout (i) (z) :
              Continuous (fun p : Fin (K i) × E → ℝ => (ix i z).elim (1:ℝ) p) := by
            cases ix i z with
            | none => exact continuous_const
            | some e => exact continuous_apply e
          have cx : Continuous (fun w => J w (avg 1)) := by
            refine continuous_finsetSum _ fun z _ => ?_
            exact ((continuous_const.mul (readout 0 z)).mul continuous_const).mul continuous_const
          have cy : Continuous (J (avg 0)) := by
            refine continuous_finsetSum _ fun z _ => ?_
            exact (continuous_const.mul (readout 1 z)).mul continuous_const
          obtain ⟨u,hu,mx⟩ := (cp 0).exists_isMaxOn ⟨_,av 0⟩ cx.continuousOn
          obtain ⟨v,hv,mn⟩ := (cp 1).exists_isMinOn ⟨_,av 1⟩ cy.continuousOn
          have uj : IsGreatest ((fun w => J w (avg 1)) '' Q 0) (J u (avg 1)) := by
            refine ⟨⟨u,hu,rfl⟩,?_⟩
            rintro _ ⟨w,hw,rfl⟩
            exact mx hw
          have vj : IsLeast (J (avg 0) '' Q 1) (J (avg 0) v) := by
            refine ⟨⟨v,hv,rfl⟩,?_⟩
            rintro _ ⟨w,hw,rfl⟩
            exact mn hw
          have linear (i) (z) :
              (T:ℝ) * (ix i z).elim (1:ℝ) (avg i) =
                ∑ t : Fin T, (ix i z).elim (1:ℝ) (q i t.val) := by
            cases ix i z with
            | none => simp
            | some e =>
              change (T:ℝ) * avg i e = ∑ t : Fin T, q i t.val e
              simp only [avg,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← mul_sum]
              rw [← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
          have xb (w) : (T:ℝ)*J w (avg 1) = ∑ t : Fin T, J w (q 1 t.val) := by
            unfold J
            rw [mul_sum,sum_comm (s := (univ : Finset (Fin T)))]
            refine sum_congr rfl fun z _ => ?_
            rw [← sum_mul,← mul_sum,← linear]
            ring
          have ya (w) : (T:ℝ)*J (avg 0) w = ∑ t : Fin T, J (q 0 t.val) w := by
            unfold J
            rw [mul_sum,sum_comm (s := (univ : Finset (Fin T)))]
            refine sum_congr rfl fun z _ => ?_
            rw [← sum_mul,← sum_mul,← mul_sum,← linear]
            ring
          have rewriteR (i) (p : Fin (K i) × E → ℝ) :
              R i p = ∑ t : Fin T, (loss i t.val (q i t.val) - loss i t.val p) := by
            unfold R
            rw [sum_range]
            simp only [loss,sub_mul,sum_sub_distrib]
          let played := ∑ t : Fin T, J (q 0 t.val) (q 1 t.val)
          have rx (w) (hw : w ∈ Q 0) : R 0 w = T * J w (avg 1) - played := by
            unfold played
            rw [xb,rewriteR,← sum_sub_distrib]
            exact sum_congr rfl (fun t _ => lx _ t.isLt w hw)
          have ry (w) (hw : w ∈ Q 1) : R 1 w = played - T * J (avg 0) w := by
            unfold played
            rw [ya,rewriteR,← sum_sub_distrib]
            exact sum_congr rfl (fun t _ => ly _ t.isLt w hw)
          let best : (i : Fin 2) → ↥(Q i) :=
            Fin.cons ⟨u,hu⟩ (Fin.cons ⟨v,hv⟩ (fun i => Fin.elim0 i))
          refine ⟨av,best,?_,?_⟩
          · intro i
            refine ⟨⟨_,(best i).property,rfl⟩,?_⟩
            rintro _ ⟨p,hp,rfl⟩
            fin_cases i
            · change R 0 p ≤ R 0 u
              rw [rx _ hp,rx _ hu]
              exact sub_le_sub (mul_le_mul_of_nonneg_left (uj.2 ⟨p,hp,rfl⟩) pos.le) le_rfl
            · change R 1 p ≤ R 1 v
              rw [ry _ hp,ry _ hv]
              exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (vj.2 ⟨p,hp,rfl⟩) pos.le)
          · rw [Fin.sum_univ_two]
            change (T:ℝ)*gap = R 0 u + R 1 v
            unfold gap
            rw [uj.csSup_eq,vj.csInf_eq,rx _ hu,ry _ hv]
            ring
        have regEst : ∀ {E : Type} [Fintype E] [DecidableEq E] (T H : ℕ) (I κ m : ℝ)
            (_hm1 : 1 ≤ m) (_hmI : m ≤ 4*I) (_hk : 0 ≤ κ) (_hT : 0 < T)
            (Q : Set (Fin H × E → ℝ)) (_hQ : Convex ℝ Q)
            (_hbox : ∀ x ∈ Q, ∀ e, 0 ≤ x e ∧ x e ≤ 1)
            (q n p : ℕ → Fin H × E → ℝ) (pick : ℕ → Fin H → E) (z : ℕ → Fin H → ℝ)
            (_hqn : ∀ t ≤ T, q t ∈ Q)
            (_hn0 : ∀ e, n 0 e = 0)
            (_hp : ∀ t < T, ∀ e, 0 ≤ p t e ∧ p t e ≤ 1)
            (_hmass : ∀ t < T, ∀ x ∈ Q, ∀ h, ∑ e, x (h,e)*p t (h,e) = 1)
            (_hz : ∀ t < T, ∀ h, 0 ≤ z t h ∧ z t h ≤ 1),
            let k := fun (h : Fin H) t => ((range t).image fun r => pick r h).card
            let V := fun h => k h T
            let c : ℝ := m/(3*m+2*(T:ℝ))
            let L := log (4+2*(T:ℝ)/m)
            let r := fun h t => √((1+(k h t:ℝ))/T)
            let b := fun h t => 4*I + κ / r h t
            let g := fun t (a : Fin H × E) => b a.1 t / (m + n t a)
            let d := fun t (a : Fin H × E) => if pick t a.1 = a.2 then 1/(q t a + g t a) else 0
            let ℓ := fun t (a : Fin H × E) => if a.2 = pick t a.1 then z t a.1/(q t a + g t a) else 0
            let B := fun x v : ℝ => (x+c)*(log (x+c) - log (v+c)) - x+v
            let w := fun t e => (if 0 < n t e then m else 0) + n t e
            let lam := fun t (e : Fin H × E) => r e.1 t * w t e
            let F := fun t (x : Fin H × E → ℝ) =>
              ∑ s ∈ range t, ∑ e, (x e * ℓ s e + (lam (s+1) e-lam s e)*B (x e) (q s e))
            (∀ t < T, ∀ e, n (t+1) e = n t e + d t e) →
            (∀ t ≤ T, ∀ x ∈ Q, F t (q t) ≤ F t x) →
            (∀ s < T, ∀ e, n (s+1) e ≤ 2*m+2*(∑ t ∈ range (s+1), p t e)) →
            (∀ h, m * V h ≤ T) →
            ∀ u ∈ Q, (∑ t ∈ range T, ∑ h, ∑ e, (q t (h,e)-u (h,e))*ℓ t (h,e)) ≤
              ∑ h, ((6*L+7)*T*√((1+(V h:ℝ))/T) + L*√((T:ℝ)*V h)) := by
          clear ct rg avgid
          have charge {E : Type} [Fintype E] [DecidableEq E] (T H : ℕ) (m : ℝ) (hm1 : 1 ≤ m) (hT : 0 < T)
              (Q : Set (E → ℝ)) (hQ : Convex ℝ Q)
              (hbox : ∀ x ∈ Q, ∀ e, 0 ≤ x e ∧ x e ≤ 1)
              (q n P z : ℕ → E → ℝ) (b : Fin H → ℕ → ℝ)
              (depth : E → Fin H) (V : Fin H → ℕ)
              (idx : (Σ h : Fin H, Fin (V h)) → E)
              (hi : Function.Injective idx) (hdepth : ∀ h j, depth (idx ⟨h,j⟩) = h)
              (hit : ∀ h, ℕ → Fin (V h)) (k : Fin H → ℕ → ℕ)
              (hk : ∀ h, Monotone (k h)) (hkT : ∀ h, k h T = V h)
              (hV : ∀ h, m * V h ≤ T)
              (hrank : ∀ h t, t ≤ T → ∀ j : Fin (V h), 0 < n t (idx ⟨h,j⟩) ↔ j.val < k h t)
              (hqn : ∀ t ≤ T, q t ∈ Q)
              (hn0 : ∀ e, n 0 e = 0)
              (hcumul : ∀ t ≤ T, ∀ e, n t e ≤ 2*m+2*P t e ∧ 0 ≤ P t e ∧ P t e ≤ t)
              (hm : ∀ t ≤ T, ∀ x ∈ Q, ∀ h, ∑ e, (if depth e = h then x e*P t e else 0) = t)
              (hb : ∀ h t, t < T → m ≤ b h t)
              (hz : ∀ t < T, ∀ e, 0 ≤ z t e ∧ z t e ≤ 1) :
              let c : ℝ := m/(3*m+2*(T:ℝ))
              let L := log (4+2*(T:ℝ)/m)
              let g := fun t e => b (depth e) t / (m + n t e)
              let d := fun t e => if e = idx ⟨depth e, hit (depth e) t⟩ then 1/(q t e + g t e) else 0
              let ℓ := fun t e => z t e*d t e
              let B := fun x v : ℝ => (x+c)*(log (x+c) - log (v+c)) - x+v
              let r := fun h t => √((1+(k h t:ℝ))/T)
              let w := fun t e => (if 0 < n t e then m else 0) + n t e
              let lam := fun t e => r (depth e) t * w t e
              let F := fun t (x : E → ℝ) =>
                ∑ s ∈ range t, ∑ e, (x e * ℓ s e + (lam (s+1) e-lam s e)*B (x e) (q s e))
              (∀ t < T, ∀ e, n (t+1) e = n t e + d t e) →
              (∀ t ≤ T, ∀ x ∈ Q, F t (q t) ≤ F t x) →
              ∀ u ∈ Q, (∑ t ∈ range T, ∑ e, (q t e-u e)*ℓ t e) ≤
                ∑ h, ((6*L+7)*T*√((1+(V h:ℝ))/T) + L*√((T:ℝ)*V h)) := by
            have mp : 0 < m := lt_of_lt_of_le zero_lt_one hm1
            have variational {E : Type} [Fintype E] (T : ℕ) (Q : Set (E → ℝ)) (hQ : Convex ℝ Q)
                (hnn : ∀ x ∈ Q, ∀ i, 0 ≤ x i)
                (q ℓ w : ℕ → E → ℝ) (c : ℝ) (hc : 0 < c)
                (hq : ∀ t ≤ T, q t ∈ Q)
                (hw0 : ∀ i, w 0 i = 0)
                (hw : ∀ t < T, ∀ i, 0 ≤ w (t+1) i)
                (hl : ∀ t < T, ∀ i, 0 ≤ ℓ t i)
                (hvisit : ∀ t < T, ∀ i, 0 < ℓ t i → 0 < w (t+1) i) :
                let B := fun x v : ℝ => (x+c) * (Real.log (x+c) - Real.log (v+c)) - x + v
                let Δ := fun (t : ℕ) (i : E) => w (t+1) i - w t i
                let F := fun (t : ℕ) (x : E → ℝ) =>
                  ∑ s ∈ Finset.range t, ∑ i, (x i * ℓ s i + Δ s i * B (x i) (q s i))
                (∀ t ≤ T, ∀ x ∈ Q, F t (q t) ≤ F t x) →
                ∀ u ∈ Q,
                  (∑ t ∈ Finset.range T, ∑ i, (q t i - u i) * ℓ t i) ≤
                    (∑ t ∈ Finset.range T, ∑ i, Δ t i * B (u i) (q t i)) +
                    (∑ t ∈ Finset.range T, ∑ i, (q t i + c) * (ℓ t i)^2 / (2 * w (t+1) i)) := by
              intro B Δ F hmin u hu
              let G := fun x v : ℝ => Real.log (x+c) - Real.log (v+c)
              have diffB (x v : ℝ) (hx : 0 ≤ x) :
                  HasDerivAt (fun z => B z v) (G x v) x := by
                have H := (hasDerivAt_id' x).add_const c
                have hpos : 0 < x+c := by linarith
                have HH := (H.fun_mul ((H.log hpos.ne').sub_const (Real.log (v+c)))).fun_sub
                  (hasDerivAt_id' x)
                convert HH.add_const v using 1
                all_goals first | rfl | (unfold G; field_simp; ring)
              /- One-sided quadratic lower bound. On [0,v] the derivative of
                 B(z,v) - (z-v)^2/(2(v+c)) is log r - (r-1), r=(z+c)/(v+c). -/
              have lower (x v : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v) (hxv : x ≤ v) :
                  (x-v)^2 / (2*(v+c)) ≤ B x v := by
                let f := fun z : ℝ => B z v - (z-v)^2 / (2*(v+c))
                let df := fun z : ℝ => G z v - (z-v)/(v+c)
                have hpos : 0 < v+c := by linarith
                have hd (z : ℝ) (hz : z ∈ Set.Icc x v) : HasDerivAt f (df z) z := by
                  have hh := ((((hasDerivAt_id' z).sub_const v).fun_pow 2).div_const (2*(v+c)))
                  convert (diffB z v (hx.trans hz.1)).fun_sub hh using 1
                  all_goals first | rfl | (unfold df; norm_num; field_simp)
                have hm : AntitoneOn f (Set.Icc x v) := by
                  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := df) (convex_Icc x v)
                  · exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
                  · exact fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt
                  · intro z hz
                    have hz' : 0 ≤ z := hx.trans (show z ∈ Set.Icc x v from interior_subset hz).1
                    have hzp : 0 < z+c := by linarith
                    have H := Real.log_le_sub_one_of_pos (div_pos hzp hpos)
                    rw [Real.log_div hzp.ne' hpos.ne'] at H
                    dsimp [df, G]
                    have he : (z-v)/(v+c) = (z+c)/(v+c) - 1 := by field_simp; ring
                    rw [he]
                    linarith
                have H := hm (Set.left_mem_Icc.mpr hxv) (Set.right_mem_Icc.mpr hxv) hxv
                have h0 : f v = 0 := by simp [f, B]
                rw [h0] at H
                exact sub_nonneg.mp H
              have Bnn (x v : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v) : 0 ≤ B x v := by
                have hpos : 0 < x+c := by linarith
                have hpv : 0 < v+c := by linarith
                have H := Real.log_le_sub_one_of_pos (div_pos hpv hpos)
                rw [Real.log_div hpv.ne' hpos.ne'] at H
                have HH := mul_le_mul_of_nonneg_left H hpos.le
                rw [mul_sub _ (_ / _) 1, mul_div_cancel₀ _ hpos.ne'] at HH
                dsimp [B]
                linarith
              have scalar (x v l a : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v) (hl' : 0 ≤ l)
                  (ha : 0 ≤ a) (hap : 0 < l → 0 < a) :
                  (v-x)*l - a * B x v ≤ (v+c)*l^2/(2*a) := by
                by_cases hz : l = 0
                · simpa [hz] using (mul_nonneg ha (Bnn x v hx hv))
                have ha' := hap (lt_of_le_of_ne hl' (Ne.symm hz))
                rcases le_total x v with h | h
                · have hp : 0 < v+c := by linarith
                  have H := mul_le_mul_of_nonneg_left (lower x v hx hv h) ha
                  apply le_trans (sub_le_sub_left H ((v-x)*l))
                  field_simp
                  nlinarith only [sq_nonneg ((v-x)*a - (v+c)*l)]
                · have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hl'
                  exact le_trans (sub_nonpos.mpr (hn.trans (mul_nonneg ha (Bnn x v hx hv)))) (by positivity)
              /- First-order condition along a feasible line from q t to q (t+1). -/
              have step (t : ℕ) (ht : t < T) :
                  ∑ i, q t i * ℓ t i ≤ F (t+1) (q (t+1)) - F t (q t) +
                    ∑ i, (q t i + c) * (ℓ t i)^2 / (2 * w (t+1) i) := by
                let x := q (t+1)
                let v := q t
                have hx : x ∈ Q := hq (t+1) ht
                have hv : v ∈ Q := hq t ht.le
                let p : ℝ → E → ℝ := fun y => v + y • (x-v)
                let grad := fun (s : ℕ) (i : E) => (x i - v i) * ℓ s i +
                  Δ s i * (G (v i) (q s i) * (x i - v i))
                have hd : HasDerivAt (fun y => F t (p y))
                    (∑ s ∈ Finset.range t, ∑ i, grad s i) 0 := by
                  unfold F
                  apply HasDerivAt.fun_sum
                  intro s _
                  apply HasDerivAt.fun_sum
                  intro i _
                  have hpi : HasDerivAt (fun y => p y i) (x i - v i) 0 := by
                    simpa [p, smul_eq_mul] using
                      (((hasDerivAt_id' (0 : ℝ)).mul_const (x i - v i)).const_add (v i))
                  have hp0 : p 0 i = v i := by simp [p]
                  have hbi : HasDerivAt (fun z => B z (q s i)) (G (v i) (q s i)) (p 0 i) := by
                    rw [hp0]
                    exact diffB _ _ (hnn _ hv i)
                  have hbcomp := HasDerivAt.comp (h := fun y => p y i) (h₂ := fun z => B z (q s i)) 0 hbi hpi
                  exact (hpi.mul_const (ℓ s i)).fun_add (hbcomp.const_mul (Δ s i))
                have hdir : 0 ≤ ∑ s ∈ Finset.range t, ∑ i, grad s i := by
                  apply ge_of_tendsto hd.tendsto_slope_zero_right
                  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with y hy
                  have hyQ : p y ∈ Q := hQ.add_smul_sub_mem hv hx ⟨hy.1.le, hy.2⟩
                  have H := hmin t ht.le _ hyQ
                  have hp0 : p 0 = q t := by simp [p,v]
                  rw [zero_add, hp0, smul_eq_mul]
                  exact mul_nonneg (inv_nonneg.mpr hy.1.le) (sub_nonneg.mpr H)
                /- Expand every past divergence around v, then telescope weight changes. -/
                have hexpand : F t x - F t v =
                    (∑ s ∈ Finset.range t, ∑ i, grad s i) + ∑ i, w t i * B (x i) (v i) := by
                  have htel : (∑ i, w t i * B (x i) (v i)) =
                      ∑ s ∈ Finset.range t, ∑ i, Δ s i * B (x i) (v i) := by
                    rw [Finset.sum_comm (s := Finset.range t)]
                    apply Finset.sum_congr rfl
                    intro i _
                    rw [← Finset.sum_mul]
                    unfold Δ
                    rw [Finset.sum_range_sub (fun k => w k i),hw0,sub_zero]
                  rw [htel]
                  unfold F
                  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro s _
                  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro i _
                  dsimp [grad,B,G]
                  ring
                have hupp : F (t+1) x = F t x + ∑ i, (x i * ℓ t i + Δ t i * B (x i) (v i)) :=
                  Finset.sum_range_succ _ t
                have hsum : (∑ i, v i * ℓ t i) ≤ (∑ i, w t i * B (x i) (v i)) +
                    (∑ i, (x i * ℓ t i + Δ t i * B (x i) (v i))) +
                    ∑ i, (v i + c) * (ℓ t i)^2 / (2 * w (t+1) i) := by
                  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  apply Finset.sum_le_sum
                  intro i _
                  have H := scalar (x i) (v i) (ℓ t i) (w (t+1) i)
                    (hnn _ hx i) (hnn _ hv i) (hl t ht i) (hw t ht i) (hvisit t ht i)
                  unfold Δ
                  linarith only [H]
                change (∑ i, v i * ℓ t i) ≤ F (t+1) x - F t v +
                  ∑ i, (v i + c) * (ℓ t i)^2 / (2 * w (t+1) i)
                linarith only [hdir, hexpand, hupp, hsum]
              /- The increments of the minimum telescope. Compare the last minimum to u. -/
              have hs := Finset.sum_le_sum (s := Finset.range T)
                (fun t ht => step t (Finset.mem_range.mp ht))
              rw [Finset.sum_add_distrib,
                  Finset.sum_range_sub (fun t => F t (q t)) T] at hs
              have h0 : F 0 (q 0) = 0 := by simp [F]
              rw [h0, sub_zero] at hs
              have hcomp := hmin T le_rfl _ hu
              dsimp only [F] at hcomp
              rw [show (∑ s ∈ Finset.range T, ∑ i, (u i * ℓ s i + Δ s i * B (u i) (q s i))) =
                  (∑ s ∈ Finset.range T, ∑ i, u i * ℓ s i) +
                  (∑ s ∈ Finset.range T, ∑ i, Δ s i * B (u i) (q s i)) by
                    simp only [Finset.sum_add_distrib]] at hcomp
              unfold F at hs
              simp only [sub_mul, Finset.sum_sub_distrib]
              linarith only [hs,hcomp]
            have charges (T V : ℕ) (hT : 0 < T) (hV : m * V ≤ T)
                (q n P g z : ℕ → Fin V → ℝ) (u : Fin V → ℝ)
                (hit : ℕ → Fin V) (k : ℕ → ℕ)
                (hk : Monotone k) (hkT : k T = V)
                (hrank : ∀ t ≤ T, ∀ i : Fin V, 0 < n t i ↔ i.val < k t)
                (hq : ∀ t < T, ∀ i, 0 ≤ q t i ∧ q t i ≤ 1)
                (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
                (hn0 : ∀ i, n 0 i = 0)
                (hcumul : ∀ t ≤ T, ∀ i, n t i ≤ 2*m+2*P t i ∧ P t i ≤ T)
                (hmass : ∀ t < T, ∑ i, q t i * P t i ≤ T)
                (hmassU : ∑ i, u i * P T i ≤ T)
                (hg : ∀ t < T, ∀ i, m/(m+n t i) ≤ g t i)
                (hz : ∀ t < T, ∀ i, 0 ≤ z t i ∧ z t i ≤ 1) :
                let c : ℝ := m/(3*m+2*(T:ℝ))
                let L := log (4+2*(T:ℝ)/m)
                let d := fun (t : ℕ) (i : Fin V) => if i = hit t then 1/(q t i + g t i) else 0
                let B := fun x v : ℝ => (x+c)*(log (x+c) - log (v+c)) - x+v
                let r := fun t => √((1+(k t:ℝ))/T)
                let w := fun t i => (if 0 < n t i then m else 0) + n t i
                let lam := fun t i => r t * w t i
                (∀ t < T, ∀ i, n (t+1) i = n t i + d t i) →
                (∑ t ∈ range T, ∑ i, (lam (t+1) i - lam t i) * B (u i) (q t i)) ≤
                  (6*L+7)*T*r T ∧
                (∑ t ∈ range T, ∑ i, (q t i+c)*(z t i*d t i)^2 / (2*lam (t+1) i)) ≤
                  L*√((T:ℝ)*V) := by
              intro c L d B r w lam hstep
              have tpos : (0:ℝ) < T := by exact_mod_cast hT
              have vT : m*(V:ℝ) ≤ T := hV
              have cp : 0 < c := by unfold c; positivity
              have lpos : 0 ≤ L := log_nonneg (by linarith [show 0 ≤ 2*(T:ℝ)/m by positivity])
              have rp (t : ℕ) : 0 < r t := by unfold r; positivity
              have rm : Monotone r := by
                intro t s h
                apply sqrt_le_sqrt
                exact div_le_div_of_nonneg_right (by gcongr; exact hk h) tpos.le
              have nn (t : ℕ) (ht : t ≤ T) (i : Fin V) : 0 ≤ n t i := by
                induction t with
                | zero => rw [hn0]
                | succ t ih =>
                  have h : t < T := ht
                  have pn := ih h.le
                  have pg : 0 < g t i := lt_of_lt_of_le (by positivity) (hg t h i)
                  have pq := (hq t h i).1
                  rw [hstep t h i]
                  unfold d
                  split <;> positivity
              have upper (t : ℕ) (ht : t ≤ T) (i : Fin V) : m + n t i ≤ 3*m+2*(T:ℝ) := by
                obtain ⟨p,b⟩ := hcumul t ht i
                linarith only [p,b]
              have gg (t : ℕ) (ht : t < T) (i : Fin V) : c ≤ g t i :=
                (div_le_div_of_nonneg_left mp.le (by linarith [nn t ht.le i]) (upper t ht.le i)).trans (hg t ht i)
              have gp (t : ℕ) (ht : t < T) (i : Fin V) : 0 < q t i + g t i :=
                add_pos_of_nonneg_of_pos (hq t ht i).1 (cp.trans_le (gg t ht i))
              have dn (t : ℕ) (ht : t < T) (i : Fin V) : 0 ≤ d t i := by
                have := gp t ht i
                unfold d
                split <;> positivity
              let a := fun t i => if 0 < n t i then m else 0
              have an (t : ℕ) (i : Fin V) : 0 ≤ a t i ∧ a t i ≤ m := by
                unfold a; split <;> constructor <;> linarith
              have am (t : ℕ) (ht : t < T) (i : Fin V) : a t i ≤ a (t+1) i := by
                by_cases h : 0 < n t i
                · have h' : 0 < n (t+1) i := by rw [hstep t ht]; exact add_pos_of_pos_of_nonneg h (dn t ht i)
                  simp [a,h,h']
                · simpa [a,h] using (an (t+1) i).1
              have wn (t : ℕ) (ht : t ≤ T) (i : Fin V) : 0 ≤ w t i :=
                add_nonneg (an t i).1 (nn t ht i)
              have wm (t : ℕ) (ht : t < T) (i : Fin V) : w t i ≤ w (t+1) i := by
                change a t i + n t i ≤ a (t+1) i + n (t+1) i
                rw [hstep t ht i]
                exact add_le_add (am t ht i) (le_add_of_nonneg_right (dn t ht i))
              have lm (t : ℕ) (ht : t < T) (i : Fin V) : 0 ≤ lam (t+1) i - lam t i :=
                sub_nonneg.mpr (mul_le_mul (rm (Nat.le_succ t)) (wm t ht i) (wn t ht.le i) (rp _).le)
              have wt (t : ℕ) (ht : t ≤ T) (x : Fin V → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
                  (hm : ∑ i, x i * P t i ≤ T) : ∑ i, w t i * x i ≤ 3*m*(V:ℝ) + 2*T := by
                calc
                  _ ≤ ∑ i : Fin V, (3*m + 2*(x i * P t i)) := by
                    apply sum_le_sum
                    intro i _
                    have hh : w t i ≤ 3*m+2*P t i := add_le_add (an t i).2 (hcumul t ht i).1 |>.trans
                      (by linarith)
                    have hs := mul_le_mul_of_nonneg_right hh (hx i).1
                    linarith only [hs,mul_le_mul_of_nonneg_left (hx i).2 mp.le]
                  _ ≤ _ := by
                    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
                    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
                    linarith
              have wc : ∑ i : Fin V, w T i * c ≤ m*V := by
                calc
                  _ ≤ ∑ _ : Fin V, m := by
                    apply sum_le_sum
                    intro i _
                    have hh := upper T le_rfl i
                    have h : w T i ≤ 3*m+2*(T:ℝ) :=
                      (add_le_add_left (an T i).2 (n T i)).trans hh
                    unfold c
                    rw [← mul_div_assoc, mul_comm, div_le_iff₀ (by positivity)]
                    exact mul_le_mul_of_nonneg_left h mp.le
                  _ = _ := by simp [mul_comm]
              have single (t : ℕ) (ht : t < T) : ∑ i, d t i * q t i ≤ 1 := by
                have hgp := gp t ht (hit t)
                have hgg := cp.trans_le (gg t ht (hit t))
                simp [d, ite_mul]
                rw [inv_mul_eq_div]
                exact (div_le_one hgp).mpr (by linarith)
              have old := wt T le_rfl u hu hmassU
              have coord (t : ℕ) (ht : t < T) (i : Fin V) :
                  (lam (t+1) i - lam t i)*q t i ≤
                    r T * ((a (t+1) i - a t i) + d t i * q t i) +
                    (r (t+1) - r t)*(w t i * q t i) := by
                have h1 := mul_le_mul_of_nonneg_right (rm ht)
                  (mul_nonneg (sub_nonneg.mpr (wm t ht i)) (hq t ht i).1)
                have h2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
                  (sub_nonneg.mpr (am t ht i)) (hq t ht i).2) (rp T).le
                have h3 : w (t+1) i - w t i = a (t+1) i - a t i + d t i := by
                  change a (t+1) i + n (t+1) i - (a t i + n t i) = _
                  rw [hstep t ht i]
                  ring
                rw [h3] at h1
                unfold lam
                linarith only [h1,h2,congrArg (fun x => r (t+1) * (x*q t i)) h3]
              have times (t : ℕ) (ht : t < T) :
                  ∑ i, (lam (t+1) i - lam t i)*q t i ≤
                    r T * ((∑ i, (a (t+1) i - a t i)) + 1) +
                    (r (t+1) - r t)*(3*m*V+2*(T:ℝ)) := by
                refine le_trans (sum_le_sum (s := univ) (fun i _ => coord t ht i)) ?_
                rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
                apply add_le_add
                · exact mul_le_mul_of_nonneg_left (add_le_add_right (single t ht) _) (rp T).le
                · exact mul_le_mul_of_nonneg_left (wt t ht.le _ (hq t ht) (hmass t ht))
                    (sub_nonneg.mpr (rm (Nat.le_succ t)))
              have count : (∑ t ∈ range T, ∑ i, (a (t+1) i - a t i)) = m*(V:ℝ) := by
                rw [sum_comm]
                have seen (i : Fin V) : a T i = m := by
                  have hh := (hrank T le_rfl i).mpr (by rw [hkT]; exact i.isLt)
                  simp [a,hh]
                have unseen (i : Fin V) : a 0 i = 0 := by simp [a,hn0]
                have tel (i : Fin V) : (∑ t ∈ range T, (a (t+1) i - a t i)) = m := by
                  rw [sum_range_sub (fun k => a k i) T,seen,unseen,sub_zero]
                simp_rw [tel]
                simp [mul_comm]
              have centers : (∑ t ∈ range T, ∑ i, (lam (t+1) i - lam t i)*q t i) ≤
                  r T * (m*V+T) + (r T-r 0)*(3*m*V+2*(T:ℝ)) := by
                refine le_trans (sum_le_sum (fun t ht => times t (mem_range.mp ht))) ?_
                rw [sum_add_distrib,← mul_sum,← sum_mul,sum_range_sub r,sum_add_distrib,count]
                simp
              have bupper (t : ℕ) (ht : t < T) (i : Fin V) :
                  B (u i) (q t i) ≤ (u i+c)*L + q t i := by
                have hu0 := (hu i).1
                have hq0 := (hq t ht i).1
                have d1 : 0 < u i + c := by positivity
                have d2 : 0 < q t i + c := by positivity
                have h := Real.log_le_log (div_pos d1 d2)
                  (div_le_div₀ (by linarith : 0 ≤ 1+c) (show u i+c ≤ 1+c by linarith [(hu i).2])
                    cp (by linarith : c ≤ q t i+c))
                have cl : (1+c)/c = 4+2*(T:ℝ)/m := by unfold c; field_simp; ring
                rw [cl,Real.log_div d1.ne' d2.ne'] at h
                unfold B L
                linarith only [hu0, mul_le_mul_of_nonneg_left h d1.le]
              have telesc : (∑ t ∈ range T, ∑ i, (lam (t+1) i - lam t i)*(u i+c)) ≤
                  r T * (4*m*V+2*(T:ℝ)) := by
                rw [sum_comm]
                have hel (i : Fin V) : (∑ t ∈ range T, (lam (t+1) i - lam t i)*(u i+c)) =
                    r T*(w T i*u i+w T i*c) := by
                  rw [← sum_mul,sum_range_sub (fun k => lam k i)]
                  have h0 : lam 0 i = 0 := by simp [lam,w,hn0]
                  rw [h0,sub_zero]
                  dsimp [lam]
                  ring
                simp_rw [hel]
                rw [← mul_sum,sum_add_distrib]
                exact mul_le_mul_of_nonneg_left (by linarith only [wc,old]) (rp T).le
              have penalty : (∑ t ∈ range T, ∑ i, (lam (t+1) i - lam t i) * B (u i) (q t i)) ≤
                  (6*L+7)*T*r T := by
                calc
                  _ ≤ ∑ t ∈ range T, ∑ i, ((lam (t+1) i - lam t i)*(u i+c)*L +
                      (lam (t+1) i - lam t i)*q t i) := by
                    apply sum_le_sum
                    intro t ht
                    apply sum_le_sum
                    intro i _
                    rw [mul_assoc, ← mul_add]
                    exact mul_le_mul_of_nonneg_left (bupper t (mem_range.mp ht) i) (lm t (mem_range.mp ht) i)
                  _ ≤ _ := by
                    simp_rw [sum_add_distrib,← sum_mul]
                    have h1 := mul_le_mul_of_nonneg_right telesc lpos
                    have h2 := mul_le_mul_of_nonneg_left vT (rp T).le
                    have h3 := mul_le_mul_of_nonneg_right h2 lpos
                    have h4 : 0 ≤ r 0 * (3*m*V + 2*(T:ℝ)) := mul_nonneg (rp 0).le (by positivity)
                    linarith only [centers,h1,h2,h3,h4]
              have singleCost (t : ℕ) (ht : t < T) (i : Fin V) :
                  (q t i+c)*(z t i*d t i)^2 / (2*lam (t+1) i) ≤
                    (√(T:ℝ)/2) * (1 / √(↑(i.val+1):ℝ)) * (d t i / (m+n (t+1) i)) := by
                rcases (dn t ht i).eq_or_lt with he | hp
                · simp [← he]
                have hn' := nn t ht.le i
                have hg' := gp t ht i
                have hn : 0 < n (t+1) i := by rw [hstep t ht]; exact add_pos_of_nonneg_of_pos hn' hp
                have hl : lam (t+1) i = r (t+1) * (m+n (t+1) i) := by simp [lam,w,hn]
                have rq : q t i + c ≤ q t i + g t i := add_le_add_right (gg t ht i) _
                have hq0 := (hq t ht i).1
                have zv := hz t ht i
                have ds : d t i = 1/(q t i + g t i) := by
                  by_cases hh : i = hit t
                  · simp [d, hh]
                  · simp [d,hh] at hp
                have hnum : (q t i+c)*(z t i*d t i)^2 ≤ d t i := by
                  have zh : (z t i*d t i)^2 ≤ (d t i)^2 :=
                    pow_le_pow_left₀ (mul_nonneg zv.1 hp.le) (mul_le_of_le_one_left hp.le zv.2) _
                  calc
                    _ ≤ (q t i + g t i)*(d t i)^2 := mul_le_mul rq zh (sq_nonneg _) hg'.le
                    _ = d t i := by rw [ds]; field_simp
                have hrank' := (hrank (t+1) ht i).mp hn
                have hr : √(↑(i.val+1):ℝ) ≤ √(T:ℝ) * r (t+1) := by
                  unfold r
                  rw [sqrt_div (by positivity), mul_div_cancel₀ _ (show √(T:ℝ) ≠ 0 by positivity)]
                  apply sqrt_le_sqrt
                  have h : (↑(i.val+1):ℝ) ≤ k (t+1) := by exact_mod_cast hrank'
                  linarith
                have rpos := rp (t+1)
                rw [hl]
                refine le_trans (div_le_div_of_nonneg_right hnum (by positivity)) ?_
                have s : 0 < √(↑(i.val+1):ℝ) := by positivity
                field_simp
                nlinarith only [mul_le_mul_of_nonneg_right hr hp.le, hr]
              have logTel (i : Fin V) :
                  (∑ t ∈ range T, d t i / (m + n (t+1) i)) ≤ L := by
                calc
                  _ ≤ ∑ t ∈ range T, (log (m+n (t+1) i) - log (m+n t i)) := by
                    apply sum_le_sum
                    intro t ht
                    have h := mem_range.mp ht
                    have A : 0 < m+n t i := by linarith [nn t h.le i]
                    have R : 0 < m+n (t+1) i := by linarith [nn (t+1) h i]
                    have h' := Real.log_le_sub_one_of_pos (div_pos A R)
                    rw [Real.log_div A.ne' R.ne'] at h'
                    have e : d t i / (m+n (t+1) i) + (m+n t i)/(m+n (t+1) i) = 1 := by
                      rw [← add_div, div_eq_iff R.ne', hstep t h i]
                      ring
                    linarith
                  _ ≤ L := by
                    rw [sum_range_sub (fun k => log (m+n k i)), hn0,add_zero]
                    have pp : 0 < m+n T i := add_pos_of_pos_of_nonneg mp (nn T le_rfl i)
                    rw [← log_div pp.ne' mp.ne']
                    unfold L
                    apply log_le_log (div_pos pp mp)
                    rw [div_le_iff₀ mp, add_mul, div_mul_cancel₀ _ mp.ne']
                    linarith [upper T le_rfl i]
              have rankTel : (∑ i : Fin V, 1 / √(↑(i.val+1):ℝ)) ≤ 2 * √(V:ℝ) := by
                rw [Fin.sum_univ_eq_sum_range (fun j => 1 / √(↑(j+1):ℝ)) V]
                calc
                  _ ≤ ∑ j ∈ range V, (2 * √(↑(j+1):ℝ) - 2 * √(j:ℝ)) := by
                    apply sum_le_sum
                    intro j _
                    have A := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
                    have R := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (j+1))
                    have K : (↑(j+1) : ℝ) = j + (1:ℝ) := by simp
                    rw [div_le_iff₀ (by positivity : 0 < √(↑(j+1):ℝ))]
                    nlinarith only [A,R,K,sq_nonneg (√(↑(j+1):ℝ) - √(j:ℝ))]
                  _ = _ := by
                    rw [sum_range_sub (fun j => 2 * √(j:ℝ))]
                    simp
              refine ⟨penalty,?_⟩
              rw [sum_comm]
              calc
                _ ≤ ∑ i : Fin V, ((√(T:ℝ)/2) * (1 / √(↑(i.val+1):ℝ)) * L) := by
                  apply sum_le_sum
                  intro i _
                  refine le_trans (sum_le_sum (fun t ht => singleCost t (mem_range.mp ht) i)) ?_
                  rw [← mul_sum]
                  exact mul_le_mul_of_nonneg_left (logTel i) (by positivity)
                _ ≤ L*√((T:ℝ)*V) := by
                  rw [← sum_mul,← mul_sum,sqrt_mul tpos.le]
                  have h := mul_le_mul_of_nonneg_left rankTel (show 0 ≤ √(T:ℝ)/2 by positivity)
                  linarith only [mul_le_mul_of_nonneg_right h lpos]
            intro c L g d ℓ B r w lam F hstep hmin u hu
            have tpos : (0:ℝ) < T := by exact_mod_cast hT
            have rpos (h : Fin H) (t : ℕ) : 0 < r h t := by unfold r; positivity
            have nn (t : ℕ) (ht : t ≤ T) (e : E) : 0 ≤ n t e := by
              induction t with
              | zero => rw [hn0]
              | succ t ih =>
                have h : t < T := ht
                have pn := ih h.le
                have bp : 0 < b (depth e) t := lt_of_lt_of_le mp (hb _ _ h)
                have pg : 0 < g t e := by unfold g; positivity
                have pq := (hbox _ (hqn t h.le) e).1
                rw [hstep t h e]
                unfold d
                split <;> positivity
            have dn (t : ℕ) (ht : t < T) (e : E) : 0 ≤ d t e := by
              have pq := (hbox _ (hqn t ht.le) e).1
              have bp : 0 < b (depth e) t := lt_of_lt_of_le mp (hb _ _ ht)
              have pn := nn t ht.le e
              have pg : 0 < g t e := by unfold g; positivity
              unfold d
              split <;> positivity
            have lnn (t : ℕ) (ht : t < T) (e : E) : 0 ≤ lam (t+1) e := by
              have hn := nn (t+1) ht e
              apply mul_nonneg (rpos _ _).le
              unfold w
              split <;> positivity
            have visit (t : ℕ) (ht : t < T) (e : E) (he : 0 < ℓ t e) : 0 < lam (t+1) e := by
              have dp : 0 < d t e := by
                by_contra! h
                exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (hz t ht e).1 h)) he
              have hn : 0 < n (t+1) e := by rw [hstep t ht]; exact add_pos_of_nonneg_of_pos (nn t ht.le e) dp
              apply mul_pos (rpos _ _)
              unfold w
              split <;> positivity
            have comp := variational T Q hQ (fun x hx e => (hbox x hx e).1) q ℓ lam c
              (by unfold c; positivity) hqn (by intro i; simp [lam,w,hn0]) lnn
              (fun t ht i => mul_nonneg (hz t ht i).1 (dn t ht i)) visit hmin u hu
            let A := fun t e => (lam (t+1) e-lam t e)*B (u e) (q t e)
            let S := fun t e => (q t e+c)*(ℓ t e)^2 / (2*lam (t+1) e)
            have reduce (t : ℕ) (ht : t < T) :
                ∑ e, (A t e + S t e) = ∑ h, ∑ j : Fin (V h), (A t (idx ⟨h,j⟩) + S t (idx ⟨h,j⟩)) := by
              rw [← Fintype.sum_sigma (fun p => A t (idx p) + S t (idx p))]
              symm
              refine Fintype.sum_of_injective idx hi _ _ ?_ (fun _ => rfl)
              intro e he
              have dz (s : ℕ) : d s e = 0 := by
                have H : e ≠ idx ⟨depth e, hit (depth e) s⟩ := fun a => he ⟨_, a.symm⟩
                simp [d,H]
              have nz (s : ℕ) (hs : s ≤ T) : n s e = 0 := by
                induction s with
                | zero => exact hn0 e
                | succ s ih => rw [hstep s hs, dz, ih (by omega), add_zero]
              simp [A,S,ℓ,dz,lam,w,nz t ht.le,nz (t+1) ht]
            have mass (h : Fin H) (t : ℕ) (ht : t ≤ T) (x : E → ℝ) (hx : x ∈ Q) :
                (∑ j : Fin (V h), x (idx ⟨h,j⟩)*P t (idx ⟨h,j⟩)) ≤ T := by
              let v := fun j : Fin (V h) => idx ⟨h,j⟩
              have vinj : Function.Injective v := by
                intro i j e
                simpa using hi (a₁ := ⟨h,i⟩) (a₂ := ⟨h,j⟩) e
              let f := fun e => if depth e = h then x e * P t e else 0
              have fe (j : Fin (V h)) : x (idx ⟨h,j⟩)*P t (idx ⟨h,j⟩) = f (v j) := by
                simp [f,v,hdepth]
              simp_rw [fe]
              rw [← sum_image vinj.injOn]
              refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_) ?_
              · intro e _ _
                unfold f
                split
                · exact mul_nonneg (hbox _ hx e).1 (hcumul t ht e).2.1
                · exact le_rfl
              · change ∑ e, (if depth e = h then x e*P t e else 0) ≤ T
                rw [hm t ht x hx h]
                exact_mod_cast ht
            apply le_trans comp
            change (∑ t ∈ range T, ∑ e, A t e)+(∑ t ∈ range T, ∑ e, S t e) ≤ _
            rw [← sum_add_distrib]
            calc
              _ = ∑ t ∈ range T, ∑ h, ∑ j : Fin (V h), (A t (idx ⟨h,j⟩) + S t (idx ⟨h,j⟩)) := by
                apply sum_congr rfl
                intro t ht
                rw [← sum_add_distrib, reduce t (mem_range.mp ht)]
              _ ≤ _ := by
                rw [sum_comm]
                apply sum_le_sum
                intro h _
                let v := fun j : Fin (V h) => idx ⟨h,j⟩
                have D (t : ℕ) (i : Fin (V h)) :
                    (if i = hit h t then 1/(q t (v i) + g t (v i)) else 0) = d t (v i) := by
                  let pick := fun a => idx ⟨a, hit a t⟩
                  have hdp : pick (depth (v i)) = idx ⟨h,hit h t⟩ := congrArg pick (hdepth h i)
                  change _ = if v i = pick (depth (v i)) then 1/(q t (v i)+g t (v i)) else 0
                  rw [hdp]
                  unfold v
                  simp [hi.eq_iff]
                have J := charges T (V h) hT (hV h) (fun t j => q t (v j)) (fun t j => n t (v j))
                  (fun t j => P t (v j)) (fun t j => g t (v j)) (fun t j => z t (v j)) (fun j => u (v j))
                  (hit h) (k h) (hk h) (hkT h) (hrank h)
                  (fun t ht j => hbox _ (hqn t ht.le) (v j)) (fun j => hbox _ hu (v j))
                  (fun j => hn0 (v j))
                  (fun t ht i => ⟨(hcumul t ht (v i)).1,(hcumul t ht (v i)).2.2.trans (by exact_mod_cast ht)⟩)
                  (fun t ht => mass h t ht.le _ (hqn t ht.le)) (mass h T le_rfl _ hu)
                  (fun t ht i => div_le_div_of_nonneg_right (hb _ _ ht) (by linarith [nn t ht.le (v i)]))
                  (fun t ht i => hz t ht (v i))
                  (fun t ht i => by dsimp only; rw [D,hstep t ht])
                have hJ := add_le_add J.1 J.2
                have hv (j : Fin (V h)) : depth (v j) = h := hdepth h j
                change ∑ t ∈ range T, ∑ j : Fin (V h), (A t (v j) + S t (v j)) ≤ _
                simp only [A,S,ℓ,B,c,lam,r,w,hv,sum_add_distrib,L]
                simp only [D,hkT h] at hJ
                exact hJ
          have rank {E : Type} [DecidableEq E] (T : ℕ) (pick : ℕ → E)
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
          intro E _ _ T H I κ m hm1 hmI hk hT Q hQ hbox q n p pick z hqn hn0 hp hmass hz
            k V c L r b g d ℓ B w lam F hstep hmin hc hV u hu
          have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
          have hi : 0 < I := by linarith only [hm,hmI]
          have hb (h t) (_ : t < T) : m ≤ b h t := by
            refine le_trans hmI (le_add_of_nonneg_right ?_)
            unfold r
            positivity
          have ranked (h : Fin H) :
              Monotone (k h) ∧ 1 ≤ V h ∧
                ∃ f : ℕ → E, ∃ a : ℕ → ℕ,
                  Set.InjOn f (Set.Iio (V h)) ∧
                  (∀ t < T, a t < V h ∧ f (a t) = pick t h) ∧
                  (∀ t ≤ T, ∀ j < V h, 0 < n t (h,f j) ↔ j < k h t) := by
            obtain ⟨mono,one,_,f,a,inj,hit,seen,_⟩ :=
              rank T (fun t => pick t h) (fun t e => q t (h,e)) (fun t e => n t (h,e))
                I κ m hT hi hk hm (fun t ht e => (hbox _ (hqn t ht.le) (h,e)).1)
                (fun e => hn0 (h,e)) (fun t ht e => hstep t ht (h,e))
            exact ⟨mono,one,f,a,inj,fun t ht => ⟨(hit t ht).1,(hit t ht).2.2⟩,seen⟩
          choose f A hs using fun h => (ranked h).2.2
          let idx := fun j : Σ h : Fin H, Fin (V h) => (j.1, f j.1 j.2.val)
          have inj : Function.Injective idx := by
            rintro ⟨h,i⟩ ⟨h',j⟩ e
            change (h,f h i.val) = (h',f h' j.val) at e
            obtain ⟨rfl,eq⟩ := Prod.mk.inj e
            have ij : i = j := Fin.ext ((hs h).1 i.isLt j.isLt eq)
            rw [ij]
          let hit := fun h t => if lt : t < T then
              (⟨A h t, ((hs h).2.1 t lt).1⟩ : Fin (V h)) else ⟨0,(ranked h).2.1⟩
          have seen (h t) (ht : t < T) : idx ⟨h,hit h t⟩ = (h,pick t h) := by
            simp only [idx, hit, dif_pos ht, ((hs h).2.1 t ht).2]
          let P := fun t i => ∑ s ∈ range t, p s i
          have cumul (t : ℕ) (ht : t ≤ T) (e : Fin H × E) :
              n t e ≤ 2*m+2*P t e ∧ 0 ≤ P t e ∧ P t e ≤ t := by
            refine ⟨?_, sum_nonneg (fun s hs => (hp s ((mem_range.mp hs).trans_le ht) e).1),?_⟩
            · cases t with
              | zero => simp [P, hn0, hm.le]
              | succ s => exact hc s ht e
            · simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
                sum_le_sum (s := range t) (fun s hs => (hp s ((mem_range.mp hs).trans_le ht) e).2)
          have mass (t : ℕ) (ht : t ≤ T) (x) (hx : x ∈ Q) (h : Fin H) :
              ∑ e : Fin H × E, (if e.1 = h then x e*P t e else 0) = t := by
            rw [Fintype.sum_prod_type, sum_eq_single h]
            · simp only [P,if_true,mul_sum]
              rw [sum_comm]
              rw [sum_congr rfl (fun s hs => hmass s ((mem_range.mp hs).trans_le ht) x hx h)]
              simp
            · intro a _ ha; simp [ha]
            · simp
          let D := fun t (e : Fin H × E) =>
            if e = idx ⟨e.1,hit e.1 t⟩ then 1/(q t e + g t e) else 0
          have dr (t) (ht : t < T) (e : Fin H × E) : d t e = D t e := by
            rcases e with ⟨a,y⟩
            simp only [d,D,seen a t ht,Prod.mk.injEq,true_and,eq_comm (a := y)]
          have lrel (t) (ht : t < T) (e : Fin H × E) : z t e.1*D t e = ℓ t e := by
            rw [← dr t ht e]
            unfold ℓ d
            by_cases h : pick t e.1 = e.2
            · simp [h,div_eq_mul_inv]
            · simp [h, Ne.symm h]
          let G := fun t (x : Fin H × E → ℝ) =>
            ∑ s ∈ range t, ∑ e, (x e * (z s e.1*D s e) + (lam (s+1) e-lam s e)*B (x e) (q s e))
          have geq (t) (ht : t ≤ T) (x) : G t x = F t x := by
            unfold G F
            apply sum_congr rfl
            intro s hs
            apply sum_congr rfl
            intro e _
            rw [lrel s ((mem_range.mp hs).trans_le ht)]
          have auxmin (t) (ht : t ≤ T) (x) (hx : x ∈ Q) : G t (q t) ≤ G t x := by
            rw [geq t ht,geq t ht]
            exact hmin t ht x hx
          have ans := charge T H m hm1 hT Q hQ hbox q n P (fun t e => z t e.1) b
            Prod.fst V idx inj (fun _ _ => rfl) hit k (fun h => (ranked h).1) (fun _ => rfl) hV
            (fun h t ht j => (hs h).2.2 t ht j.val j.isLt)
            hqn hn0 cumul mass hb (fun t ht e => hz t ht e.1)
            (fun t ht e => by rw [hstep t ht e,dr t ht e]) auxmin u hu
          refine le_trans (le_of_eq ?_) ans
          apply sum_congr rfl
          intro t ht
          change _ = ∑ e, (q t e - u e) * (z t e.1 * D t e)
          rw [Fintype.sum_prod_type]
          apply sum_congr rfl
          intro h _
          apply sum_congr rfl
          intro e _
          rw [lrel t (mem_range.mp ht)]
        have enumerateA {E : Type} [DecidableEq E] (T : ℕ) (pick : ℕ → E)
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
          clear ct rg avgid regEst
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
        have bookkeep {E : Type} [Fintype E] [DecidableEq E] (T K : ℕ)
            (V : Fin K → ℕ) (idx : Fin K → ℕ → E)
            (a : ℕ → Fin K → E) (z : ℕ → Fin K → ℝ)
            (q p l g : ℕ → Fin K → E → ℝ) (u : Fin K → E → ℝ)
            (hu : ∀ h e, u h e ∈ Set.Icc (0:ℝ) 1)
            (hp : ∀ t < T, ∀ h e, 0 ≤ p t h e)
            (hl : ∀ t < T, ∀ h e, 0 ≤ l t h e)
            (mass : ∀ t < T, ∀ h, ∑ e, u h e*p t h e = 1)
            (inj : ∀ h, Set.InjOn (idx h) (Set.Iio (V h)))
            (covers : ∀ t < T, ∀ h, ∃ j < V h, idx h j = a t h) :
            let est := fun t h e => if e = a t h then z t h / (q t h e+g t h e) else 0
            let pred := fun t => ∑ h, ∑ e, q t h e*l t h e
            let obs := fun t => ∑ h, z t h
            let x := fun t => 1 - obs t / K
            let y := fun t => 1 - pred t / K
            let R := fun (c : ℕ → Fin K → E → ℝ) =>
              ∑ t ∈ range T, ∑ h, ∑ e, (q t h e - u h e) * c t h e
            let D := fun h => ∑ t ∈ range T,
              (z t h - q t h (a t h)*(z t h / (q t h (a t h) + g t h (a t h))))
            let P := fun h e => ∑ t ∈ range T, p t h e
            let err := fun h e => ∑ t ∈ range T, (est t h e - l t h e)
            (∀ h, (∀ j < V h, u h (idx h j) ∈ Set.Icc (0:ℝ) 1) ∧
                ∑ j ∈ range (V h), u h (idx h j) * P h (idx h j) ≤ T) ∧
            R l ≤ R est + K * (∑ t ∈ range T, (x t - y t)) +
               ∑ h, (D h + ∑ j ∈ range (V h), u h (idx h j)*err h (idx h j)) := by
          clear ct rg avgid regEst enumerateA
          intro est pred obs x y R D P err
          let seen := fun h => (range (V h)).image (idx h)
          have reindex (h : Fin K) (f : E → ℝ) :
              ∑ e ∈ seen h, f e = ∑ j ∈ range (V h), f (idx h j) :=
            sum_image (by simpa using inj h)
          constructor
          · intro h
            refine ⟨fun _ _ => hu _ _, ?_⟩
            rw [← reindex h (fun e => u h e*P h e)]
            calc
              _ ≤ ∑ e, u h e * P h e := sum_le_univ_sum_of_nonneg fun e =>
                mul_nonneg (hu h e).1 (sum_nonneg fun t ht => hp t (mem_range.mp ht) h e)
              _ = T := by
                simp only [P,mul_sum]
                rw [sum_comm]
                rw [sum_congr rfl (fun t ht => mass t (mem_range.mp ht) h)]
                simp
          have restrictCost (h : Fin K) :
              ∑ e, u h e * err h e ≤ ∑ j ∈ range (V h), u h (idx h j) * err h (idx h j) := by
            rw [← reindex h (fun e => u h e*err h e)]
            rw [← sum_add_sum_compl (seen h) (fun e => u h e * err h e)]
            refine add_le_of_nonpos_right (sum_nonpos fun e he =>
              mul_nonpos_of_nonneg_of_nonpos (hu h e).1 (sum_nonpos fun t ht => ?_))
            have nt : e ≠ a t h := by
              obtain ⟨j,hj,hje⟩ := covers t (mem_range.mp ht) h
              intro eq
              exact mem_compl.mp he (mem_image.mpr ⟨j,mem_range.mpr hj,hje.trans eq.symm⟩)
            simp only [est, if_neg nt,zero_sub]
            exact neg_nonpos.mpr (hl t (mem_range.mp ht) h e)
          have per (t : ℕ) : (K:ℝ)*(x t-y t) = pred t - obs t := by
            by_cases h : K = 0
            · subst K; simp [pred,obs]
            · unfold x y
              have hk : (K:ℝ) ≠ 0 := by exact_mod_cast h
              field_simp
              ring
          have sparse (t : ℕ) (h : Fin K) :
              ∑ e, q t h e * est t h e =
                q t h (a t h) * (z t h / (q t h (a t h) + g t h (a t h))) := by
            simp [est,mul_ite]
          refine le_trans (b := R est + K * (∑ t ∈ range T, (x t - y t)) +
               ∑ h, (D h + ∑ e, u h e*err h e)) ?_
               (add_le_add le_rfl (sum_le_sum fun h _ => add_le_add le_rfl (restrictCost h)))
          apply le_of_eq
          rw [mul_sum]
          simp_rw [per]
          have swap (h : Fin K) :
              ∑ e, u h e * err h e = ∑ t ∈ range T, ∑ e, u h e * (est t h e-l t h e) := by
            simp only [err,mul_sum]
            rw [sum_comm]
          simp_rw [swap]
          unfold D
          simp_rw [← sum_add_distrib]
          rw [sum_comm (s:=univ) (t:=range T)]
          unfold R pred obs
          simp_rw [← sum_sub_distrib,← sum_add_distrib]
          apply sum_congr rfl
          intro t _
          apply sum_congr rfl
          intro h _
          rw [← sparse]
          simp only [sub_mul,mul_sub,sum_sub_distrib]
          ring
        have meanL {Ω S E : Type} [Fintype Ω] [Fintype S] [Fintype E] [DecidableEq E]
            (w : Ω → ℝ) (K T : ℕ) (hist : ℕ → Ω → S)
            (pick : Fin K → ℕ → Ω → E) (Z : Fin K → ℕ → Ω → ℝ)
            (q ℓ : Fin K → E → ℕ → Ω → ℝ)
            (hrecord : ∀ t < T, ∀ ω η, hist t ω = hist t η →
               ∀ r < t, hist r ω = hist r η ∧ ∀ d, Z d r ω = Z d r η)
            (hpred : ∀ t < T, ∀ ω η, hist t ω = hist t η →
               ∀ d e, q d e t ω = q d e t η ∧ ℓ d e t ω = ℓ d e t η)
            (hz : ∀ t < T, ∀ d ω, Z d t ω ∈ Set.Icc (0:ℝ) 1)
            (hl : ∀ t < T, ∀ d ω, (∑ e, q d e t ω * ℓ d e t ω) ∈ Set.Icc (0:ℝ) 1)
            (hcell : ∀ d e t, t < T → ∀ σ,
              ∑ ω with hist t ω = σ, w ω * (if pick d t ω = e then Z d t ω else 0) =
                ∑ ω with hist t ω = σ, w ω * (q d e t ω * ℓ d e t ω)) :
            let x := fun t ω => 1 - (∑ d, Z d t ω)/(K:ℝ)
            let p := fun t ω => 1 - (∑ d, ∑ e, q d e t ω * ℓ d e t ω)/(K:ℝ)
            (∀ t < T, ∀ ω, x t ω ∈ Set.Icc (0:ℝ) 1 ∧ p t ω ∈ Set.Icc (0:ℝ) 1) ∧
            ∀ t < T, ∀ f : Ω → ℝ,
              (∀ ω η, p t ω = p t η → (∀ r < t, x r ω = x r η ∧ p r ω = p r η) → f ω = f η) →
              ∑ ω, w ω * (f ω * (x t ω - p t ω)) = 0 := by
          clear ct rg avgid regEst enumerateA bookkeep
          classical
          intro x p
          have complement (z : Fin K → ℝ) (hz : ∀ d, z d ∈ Set.Icc (0:ℝ) 1) :
              1 - (∑ d, z d)/(K:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
            have low : 0 ≤ ∑ d, z d := sum_nonneg (fun d _ => (hz d).1)
            have high : ∑ d, z d ≤ (K:ℝ) := by
              simpa using sum_le_sum (s := univ) (fun d _ => (hz d).2)
            have hin : (∑ d, z d)/(K:ℝ) ≤ 1 := by
              by_cases h : K = 0
              · simp [h]
              · exact (div_le_one (by positivity)).mpr high
            exact ⟨sub_nonneg.mpr hin, sub_le_self _ (div_nonneg low (by positivity))⟩
          refine ⟨fun t ht ω => ⟨complement _ (fun d => hz t ht d ω),
            complement _ (fun d => hl t ht d ω)⟩,?_⟩
          intro t ht f hf
          have pred (s : ℕ) (hs : s < T) (ω η : Ω) (h : hist s ω = hist s η) : p s ω = p s η := by
            have a : ∀ d, ∑ e, q d e s ω * ℓ d e s ω = ∑ e, q d e s η * ℓ d e s η := by
              intro d
              apply sum_congr rfl
              intro e _
              rw [(hpred s hs ω η h d e).1, (hpred s hs ω η h d e).2]
            simp only [p, a]
          have meas (ω η : Ω) (h : hist t ω = hist t η) : f ω = f η := by
            apply hf _ _ (pred t ht ω η h)
            intro r hr
            obtain ⟨old, ze⟩ := hrecord t ht ω η h r hr
            exact ⟨by simp only [x, ze], pred r (hr.trans ht) ω η old⟩
          have eq (d : Fin K) (σ : S) :
              (∑ ω with hist t ω = σ, w ω * Z d t ω) =
              ∑ ω with hist t ω = σ, w ω * (∑ e, q d e t ω * ℓ d e t ω) := by
            calc
              _ = ∑ ω with hist t ω = σ, ∑ e, w ω * (if pick d t ω = e then Z d t ω else 0) := by simp
              _ = _ := by
                rw [sum_comm]
                simp_rw [hcell d _ t ht, mul_sum]
                rw [sum_comm]
          rw [← sum_fiberwise univ (hist t)]
          apply sum_eq_zero
          intro σ _
          by_cases occ : ∃ η, hist t η = σ
          · obtain ⟨η,rfl⟩ := occ
            calc
              _ = f η / K * ∑ d, ((∑ ω with hist t ω = hist t η, w ω *
                   (∑ e, q d e t ω * ℓ d e t ω)) - ∑ ω with hist t ω = hist t η, w ω * Z d t ω) := by
                simp_rw [← sum_sub_distrib]
                rw [sum_comm (s := univ),mul_sum]
                apply sum_congr rfl
                intro ω hω
                rw [meas ω η (mem_filter.mp hω).2]
                unfold x p
                rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
                ring
              _ = 0 := by simp [eq]
          · apply sum_eq_zero
            exact fun ω hω => (occ ⟨ω,(mem_filter.mp hω).2⟩).elim
        have lastL {E : Type} [DecidableEq E] (T : ℕ) (hT : 0 < T)
            (I κ M : ℝ) (hI : 0 < I) (hk : 0 ≤ κ) (hm : 0 < M)
            (seq : ℕ → E) (p : ℕ → ℝ) (hp : ∀ t < T, p t ∈ Set.Icc (0:ℝ) 1)
            (n err : ℕ → ℝ)
            (ev : ∀ s < T,
              let b := 4*I + κ / √((1 + (((range s).image seq).card:ℝ)) / T)
              n (s+1) ≤ 2*M + 2 * ∑ t ∈ range (s+1), p t ∧
                err (s+1) ≤ 7*I / b * (M + ∑ t ∈ range (s+1), p t)) :
            let V := ((range T).image seq).card
            n T / M ≤ 2+2*(T:ℝ)/M ∧ err T ≤
              7*I / (4*I+κ/√((1+(V:ℝ))/T)) * (M + ∑ t ∈ range T, p t) := by
          clear ct rg avgid regEst enumerateA bookkeep meanL
          intro V
          have Ppos : 0 ≤ ∑ t ∈ range T, p t :=
            sum_nonneg (fun t ht => (hp t (mem_range.mp ht)).1)
          have Pcap : ∑ t ∈ range T, p t ≤ T := by
            simpa using sum_le_sum (s := range T) (fun t ht => (hp t (mem_range.mp ht)).2)
          have h := ev (T-1) (by omega)
          rw [show T-1+1=T by omega] at h
          constructor
          · rw [div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
            linarith [h.1]
          · have hc : ((range (T-1)).image seq).card ≤ V :=
              card_le_card (image_mono seq (range_mono (Nat.sub_le _ _)))
            apply h.2.trans
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            apply add_le_add (le_refl _)
            apply div_le_div_of_nonneg_left hk (by positivity)
            gcongr
        have tune (I L : ℝ) (hL : 1 ≤ L) (hI : L ≤ I) :
            1 ≤ √(I/L) ∧ √(I/L) ≤ I := by
          clear ct rg avgid regEst enumerateA bookkeep meanL lastL
          have lp : 0 < L := by linarith
          have ip : 0 < I := by linarith
          constructor
          · apply (le_sqrt (by norm_num) (by positivity)).mpr
            rw [one_pow,le_div_iff₀ lp,one_mul]
            exact hI
          · apply sqrt_le_iff.mpr
            refine ⟨ip.le, (div_le_iff₀ lp).mpr ?_⟩
            exact le_trans (show I ≤ (I : ℝ)^2 by nlinarith only [lp, hL, hI, sq_nonneg (I-1), mul_nonneg (show 0 ≤ I-1 by linarith only [hL,hI]) ip.le]) (le_mul_of_one_le_right (sq_nonneg I) hL)
        intro Ω S E Z _ _ _ _ _ w hw norm T H ht hh K size δ m κ hd hd' hm Q cv cp box ix chance reward law hist a z q n v feas init obs order mass record pred cell
          I L c k V r b g d est B lam F J loss avg gap R Reg ok C Γ hmI hk hk' update optimal row col
        have mp : 0 < m := by linarith only [hm]
        have tpos : 0 < (T : ℝ) := by exact_mod_cast ht
        have hpos : (1:ℝ) ≤ H := by exact_mod_cast hh
        have hL : 1 ≤ L := by
          unfold L
          exact (le_log_iff_exp_le (by positivity)).mpr (by linarith only [Real.exp_one_lt_d9, show (0:ℝ) ≤ 2*T/m by positivity])
        have hLI : L ≤ I := by
          unfold I L
          apply log_le_log (by positivity)
          have cut : 2*(T:ℝ)/m ≤ 2*T := (div_le_iff₀ mp).mpr (by nlinarith only [hm,tpos])
          apply le_trans (add_le_add (le_refl _) cut)
          apply (le_div_iff₀ hd).mpr
          have hc := mul_le_mul_of_nonneg_left hd'.le (show 0 ≤ 4+2*(T:ℝ) by positivity)
          have hg := mul_le_mul_of_nonneg_right hpos (show 0 ≤ ((T:ℝ)+1)^4 by positivity)
          linarith only [hc,hg,show (4:ℝ)+2*T ≤ 16*((T:ℝ)+1)^4 from by
            nlinarith only [tpos,pow_nonneg tpos.le 3, pow_nonneg tpos.le 4,sq_nonneg (T:ℝ)]]
        have kI : κ ≤ I := hk'.trans (tune I L hL hLI).2
        have hI := hL.trans hLI
        have ip := zero_lt_one.trans_le hI
        have kp := zero_le_one.trans hk
        let U := (i : Fin 2) → ↥(Q i)
        have leaf (ω : Ω) : (∀ i, avg i ω ∈ Q i) ∧ (∃ u : U,
            (∀ i, IsGreatest ((R i ω) '' Q i) (R i ω (u i))) ∧
            (T:ℝ) * gap ω = ∑ i, R i ω (u i)) :=
          avgid T H ht K Q cv cp ix chance reward law (fun i => q i ω)
            (fun i => v false i ω) (fun i t lt => feas i ω t lt.le) (row ω) (col ω)
        have qp (i ω t) (lt : t < T) (e) : 0 ≤ q i ω t e := (box i _ (feas i ω t lt.le) e).1
        have pp (i ω t) (lt : t < T) (e) : 0 ≤ v true i ω t e ∧ v true i ω t e ≤ 1 :=
          ⟨(order i ω t lt e).1.trans (order i ω t lt e).2.1,(order i ω t lt e).2.2⟩
        have vl (i ω t) (lt : t < T) (h) :
            (∑ e, q i ω t (h,e)*v false i ω t (h,e)) ∈ Set.Icc (0:ℝ) 1 :=
          ⟨sum_nonneg (fun e _ => mul_nonneg (qp i ω t lt _) (order i ω t lt _).1),
            (sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (order i ω t lt (h,e)).2.1
              (qp i ω t lt _))).trans_eq (mass i ω t lt _ (feas i ω t lt.le) h)⟩
        let x := fun i t ω => 1 - (∑ h, z i ω t h)/(K i:ℝ)
        let y := fun i t ω => 1 - (∑ h, ∑ e, q i ω t (h,e) * v false i ω t (h,e))/(K i:ℝ)
        have played (i : Fin 2) :=
          meanL w (K i) T hist (fun h t ω => a i ω t h) (fun h t ω => z i ω t h)
            (fun h e t ω => q i ω t (h,e)) (fun h e t ω => v false i ω t (h,e))
            (fun t l ω η eq r' lt => ⟨(record t l ω η eq r' lt).1,
               fun h => ((record t l ω η eq r' lt).2 i h).2⟩)
            (fun t l ω η eq h e => pred t l ω η eq i false (h,e))
            (fun t l h ω => obs i ω t l h) (fun t l h ω => vl i ω t l h)
            (fun h e t l σ => cell i false h e t l σ)
        -- Derive the good event from the sampling law, including enrollment.
        let P := fun i ω h e (s : ℕ) => ∑ t ∈ range s, v true i ω t (h,e)
        let err := fun i ω h e (s : ℕ) => ∑ t ∈ range s, (est i ω t (h,e) - v false i ω t (h,e))
        let G := fun i ω => ∀ h e s, s < T →
            n i ω (s+1) (h,e) ≤ 2*m+2*P i ω h e (s+1) ∧
            err i ω h e (s+1) ≤ 7*I/b i ω h s*(m+P i ω h e (s+1))
        have gprob (i : Fin 2) : (∑ ω, if G i ω then 0 else w ω) ≤
            2 * (H:ℝ) * T * (2*(T:ℝ)+1) * exp (-I) := by
          let obsZ := fun (l : Bool) h e t ω =>
            if a i ω t h = e then (if l then (1:ℝ) else z i ω t h) else 0
          have counts (h e t) (le : t ≤ T) (ω) : n i ω t (h,e) =
              ∑ s ∈ range t, obsZ true h e s ω / (q i ω s (h,e) + g i ω s (h,e)) := by
            induction t with
            | zero => simp [init]
            | succ t ih =>
              rw [sum_range_succ,update i ω t le,ih (by omega)]
              simp only [d,obsZ,if_true]
              split <;> simp
          have res := ct w hw norm (K i) T I κ m mp hI kp kI hist
            (fun h t ω => a i ω t h) (fun h t ω => z i ω t h) obsZ
            (fun l h e t ω => v l i ω t (h,e))
            (fun h e t ω => q i ω t (h,e)) (fun h e t ω => g i ω t (h,e))
            (fun h e t ω => n i ω t (h,e)) (fun h t ω => b i ω h t)
            (fun h t l ω => obs i ω t l h) (fun _ _ _ _ _ _ => rfl)
            (fun _ _ t l ω => qp i ω t l _)
            (fun l h e t lt ω => by cases l; exact (order i ω t lt _).1; exact (pp i ω t lt _).1)
            (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) counts
            (fun t l ω η eq r' lt => ⟨(record t l ω η eq r' lt).1,(record t l ω η eq r' lt).2 i⟩)
            (fun t l ω η eq l' h e => pred t l ω η eq i l' (h,e))
            (fun l h e t lt σ => cell i l h e t lt σ)
          have matchLoss (h e t ω) : obsZ false h e t ω / (q i ω t (h,e)+g i ω t (h,e)) =
              est i ω t (h,e) := by
            by_cases yes : a i ω t h = e
            · simp [obsZ,est,yes]
            · simp [obsZ,est,yes,Ne.symm yes]
          have gt : 1 - 2*(K i:ℝ)*T*((2:ℝ)*T+1)*exp (-I) ≤ ∑ ω, if G i ω then w ω else 0 := by
            simp only [matchLoss] at res
            exact res
          have add : (∑ ω, if G i ω then 0 else w ω) + (∑ ω, if G i ω then w ω else 0) = 1 := by
            rw [← sum_add_distrib,← norm]
            exact sum_congr rfl fun ω _ => by split <;> simp
          apply le_trans (b := 2*(K i:ℝ)*T*((2:ℝ)*T+1)*exp (-I)) (by linarith only [gt,add])
          have := size i
          gcongr
        -- Extract the pathwise count and loss consequences for the final time.
        have ends (i ω) (good : G i ω) (h e) :
            n i ω T (h,e)/m ≤ 2+2*(T:ℝ)/m ∧
            err i ω h e T ≤ 7*I / (4*I + κ / √((1+(V i ω h:ℝ))/T)) * (m + P i ω h e T) :=
          lastL T ht I κ m ip kp mp (fun t => a i ω t h)
            (fun t => v true i ω t (h,e)) (fun t lt => pp i ω t lt _)
            (fun t => n i ω t (h,e)) (err i ω h e) (good h e)
        let Rh := fun i ω (u : Fin (K i) × E → ℝ) =>
          ∑ t ∈ range T, ∑ h, ∑ e, (q i ω t (h,e)-u (h,e))*est i ω t (h,e)
        have estBound (i ω) (good : G i ω) (safe : ok i ω) (u : U) :
            Rh i ω (u i) ≤
              ∑ h, ((6*L+7)*T*√((1+(V i ω h:ℝ))/T) + L*√((T:ℝ)*V i ω h)) :=
          regEst T (K i) I κ m hm hmI kp ht (Q i) (cv i) (box i)
            (q i ω) (n i ω) (v true i ω) (a i ω) (z i ω)
            (feas i ω) (init i ω) (pp i ω) (mass i ω) (obs i ω)
            (update i ω) (optimal i ω) (fun s lt e => (good e.1 e.2 s lt).1) safe (u i) (u i).property
        -- Reindex the very same trajectory. All comparator terms use this order.
        have ranking (i : Fin 2) (ω : Ω) (h : Fin (K i)) :=
          enumerateA T (fun t => a i ω t h) (fun t e => q i ω t (h,e)) (fun t e => n i ω t (h,e))
            I κ m ht ip kp mp (fun t lt e => qp i ω t lt (h,e)) (fun e => init i ω (h,e))
            (fun t lt e => update i ω t lt (h,e))
        have visits (i ω h) : 1 ≤ V i ω h ∧ V i ω h ≤ T :=
          ⟨(ranking i ω h).2.1,(ranking i ω h).2.2.1⟩
        have indexes (i ω h) := (ranking i ω h).2.2.2
        let idx := fun i ω h => (indexes i ω h).choose
        let A := fun i ω h => (indexes i ω h).choose_spec.choose
        have props (i ω h) := (indexes i ω h).choose_spec.choose_spec
        let Qs := fun i ω h t => q i ω t (h, a i ω t h)
        let D := fun i ω h => ∑ t ∈ range T, (z i ω t h - Qs i ω h t *
          (z i ω t h / (Qs i ω h t + g i ω t (h, a i ω t h))))
        let ns := fun i ω h j t => n i ω t (h, idx i ω h j)/m
        let Ps := fun i ω h j => P i ω h (idx i ω h j) T
        let es := fun i ω h j => err i ω h (idx i ω h j) T
        let uMass := fun i ω (u : U) h j => (u i).val (h,idx i ω h j)
        have bookkeeping (i : Fin 2) (ω : Ω) (u : U) :=
          bookkeep T (K i) (V i ω) (idx i ω) (a i ω) (z i ω)
            (fun t h e => q i ω t (h,e)) (fun t h e => v true i ω t (h,e))
            (fun t h e => v false i ω t (h,e)) (fun t h e => g i ω t (h,e))
            (fun h e => (u i).val (h,e)) (fun h e => box i _ (u i).property (h,e))
            (fun t l h e => (pp i ω t l (h,e)).1)
            (fun t l h e => (order i ω t l (h,e)).1)
            (fun t l => mass i ω t l _ (u i).property)
            (fun h => (props i ω h).1)
            (fun t l h => ⟨A i ω h t, ((props i ω h).2.1 t l).1, ((props i ω h).2.1 t l).2.2⟩)
        have Dlaw (i ω h) : D i ω h =
             ∑ t ∈ range T, (z i ω t h - Qs i ω h t * (z i ω t h / (Qs i ω h t +
               (4*I+κ*√(T:ℝ)/√((k i ω h t:ℝ)+1))/(m*(1+ns i ω h (A i ω h t) t))))) := by
          refine sum_congr rfl fun t lt => ?_
          have eq : g i ω t (h, a i ω t h) =
              (4*I+κ*√(T:ℝ)/√((k i ω h t:ℝ)+1))/(m*(1+ns i ω h (A i ω h t) t)) :=
            (props i ω h).2.2.2.2.1 t (mem_range.mp lt)
          rw [eq]
        let RC := fun i ω (u : U) => R i ω (u i).val
        have decomp (ω) : ∃ u : Fin 2 → U, (T:ℝ) * gap ω = ∑ i, RC i ω (u i) := by
          obtain ⟨u,_,eq⟩ := (leaf ω).2
          exact ⟨fun _ => u,eq⟩
        -- Apply the two-player probability calculation to the derived inputs.
        have result := rg w (fun ω => (hw ω).le) norm T H ht hh K I L δ κ m hm hd hd' rfl rfl hk
          x y (fun i t lt ω => ((played i).1 t lt ω).1) (fun i t lt ω => ((played i).1 t lt ω).2)
          (fun i => (played i).2) V visits RC (fun i ω u => Rh i ω (u i).val) gap decomp
          D uMass Ps es ns Qs (fun i ω h t => z i ω t h) A k
          (fun i ω h t l => ⟨((props i ω h).2.1 t l).1,((props i ω h).2.1 t l).2.1,
            qp i ω t l _,obs i ω t l h⟩)
          (fun i ω h j _ => by simp [ns,init])
          (fun i ω h => (props i ω h).2.2.2.2.2)
          Dlaw (fun i ω u => (bookkeeping i ω u).1) (fun i ω u => (bookkeeping i ω u).2)
          G gprob
          (fun i ω good h j _ => (ends i ω good h (idx i ω h j)).1)
          (fun i ω good h j _ => (ends i ω good h (idx i ω h j)).2)
          estBound
        obtain ⟨base,adjust,allOK,bad,indiv,regret,joint,exploit⟩ := result
        have attained (ω) : ∃ u : U, (∀ i, Reg i ω = R i ω (u i)) ∧ (T:ℝ) * gap ω = ∑ i, Reg i ω := by
          obtain ⟨u,best,eq⟩ := (leaf ω).2
          have same : ∀ i, Reg i ω = R i ω (u i) := fun i => (best i).csSup_eq
          refine ⟨u,same,eq.trans ?_⟩
          exact sum_congr rfl (fun i _ => (same i).symm)
        have bound (i ω) (hbad : bad i ω = false) (safe : ok i ω) :
            Reg i ω ≤ C * ∑ h, √((T:ℝ)*V i ω h) := by
          obtain ⟨u,eq,_⟩ := attained ω
          rw [eq]
          exact regret i ω hbad safe u
        refine ⟨fun i ω => (leaf ω).1 i, fun ω => (attained ω).choose_spec.2, allOK,
          base, adjust, bad, indiv, joint, bound, ?_⟩
        intro mode ω x0 x1
        have gbound : C ≤ Γ := by
          unfold Γ
          split
          · exact base (by assumption)
          · exact adjust (mode.resolve_left (by assumption))
        have good : ∀ i, bad i ω = false := by
          intro i
          fin_cases i
          · exact x0
          · exact x1
        constructor
        · intro i safe
          exact (bound i ω (good i) safe).trans (mul_le_mul_of_nonneg_right gbound (sum_nonneg fun _ _ => Real.sqrt_nonneg _))
        · intro safe0 safe1
          exact (exploit ω x0 x1 safe0 safe1).trans
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right gbound (Real.sqrt_nonneg _))
              (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _))
      have transfer : ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (_hw : ∀ ω, 0 ≤ w ω)
          (T H : ℕ) (_t : 0 < T) (_h : 0 < H)
          (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H) (_inj : ∀ i, Function.Injective (active i))
          (V : (i : Fin 2) → Ω → Fin (K i) → ℕ) (gap : Ω → ℝ)
          (Γ δ : ℝ) (_gg : 0 ≤ Γ) (bad : Fin 2 → Ω → Bool)
          (_bad : (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ)
          (_good : ∀ ω, bad 0 ω = false → bad 1 ω = false →
            gap ω ≤ Γ / √(T:ℝ) * ∑ i, ∑ h, √(V i ω h:ℝ)),
          let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
          (∑ ω, if Γ / √(T:ℝ) * (∑ i, ∑ h, √(V i ω h:ℝ)) < gap ω then w ω else 0) ≤ δ ∧
          ∀ A : (i : Fin 2) → Fin (K i) → ℕ,
          (∀ i h, 2 ≤ A i h) → (∀ i ω h, V i ω h ≤ A i h) →
          ∀ ε : ℝ, 0 < ε →
          ((∀ Φ : ℝ, 0 ≤ Φ →
              (∀ i h, ((A i h:ℝ)-1) * ((H-(active i h).val : ℕ):ℝ)^2 ≤ Φ) →
              8 * Γ^2 * har^2 * Φ / ε^2 ≤ T →
              (∑ ω, if ε < gap ω then w ω else 0) ≤ δ) ∧
           (∀ E : Fin 2 → ℕ, (∀ i, ∑ h, (A i h - 1) ≤ E i) →
              4 * Γ^2 * (∑ i, (E i:ℝ) * (min (E i) H : ℕ)) / ε^2 ≤ T →
              (∑ ω, if ε < gap ω then w ω else 0) ≤ δ)) := by
        clear model joint
        intro Ω _ w hw T H ht _hh K active inj V gap Γ δ hg bad hbad good har
        have event (f : Ω → ℝ)
            (ok : ∀ ω, bad 0 ω = false → bad 1 ω = false → gap ω ≤ f ω) :
            (∑ ω, if f ω < gap ω then w ω else 0) ≤ δ := by
          refine le_trans (sum_le_sum ?_) hbad
          intro ω _
          by_cases h : (bad 0 ω || bad 1 ω) = true
          · rw [if_pos h]
            split
            · exact le_rfl
            · exact hw _
          · rw [if_neg h]
            have both : bad 0 ω = false ∧ bad 1 ω = false := by simpa using h
            rw [if_neg (not_lt.mpr (ok ω both.1 both.2))]
        refine ⟨event (fun ω => Γ / √(T:ℝ) * ∑ i, ∑ h, √(V i ω h:ℝ)) good,?_⟩
        intro A ha hv ε he
        let S := fun i ω => ∑ h, √(V i ω h:ℝ)
        have sufficient (R : ℝ) (hR : ∀ ω, (S 0 ω + S 1 ω)^2 ≤ R)
            (hb : Γ^2 * R / ε^2 ≤ T) : (∑ ω, if ε < gap ω then w ω else 0) ≤ δ := by
          refine event (fun _ => ε) (fun ω h0 h1 => le_trans (good ω h0 h1) ?_)
          rw [Fin.sum_univ_two,div_mul_eq_mul_div]
          refine (div_le_iff₀ (by positivity : 0 < √(T:ℝ))).mpr ?_
          apply (sq_le_sq₀ (by positivity) (by positivity)).mp
          rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (T:ℝ)),mul_comm (ε^2)]
          exact (mul_le_mul_of_nonneg_left (hR ω) (sq_nonneg Γ)).trans
            ((div_le_iff₀ (by positivity : 0 < ε^2)).mp hb)
        constructor
        · intro Φ hp hprof budget
          let j := fun i h => H-1-(active i h).val
          have side (i ω) : S i ω ≤ har * √(2*Φ) := by
            have ij : Function.Injective (j i) := by
              intro a b e
              apply inj i
              apply Fin.ext
              unfold j at e
              have := (active i a).isLt
              have := (active i b).isLt
              omega
            have sub : univ.image (j i) ⊆ range H := by
              intro k hk
              obtain ⟨h,_,rfl⟩ := mem_image.mp hk
              rw [mem_range]
              unfold j
              have := (active i h).isLt
              omega
            let g := fun n : ℕ => 1 / ((n:ℝ)+1) * √(2*Φ)
            have bound (h) : √(V i ω h : ℝ) ≤ g (j i h) := by
              have d : 0 < (j i h:ℝ) + 1 := by positivity
              have eq : H - (active i h).val = j i h + 1 := by
                unfold j
                have := (active i h).isLt
                omega
              have maxh := hprof i h
              rw [eq, Nat.cast_add, Nat.cast_one] at maxh
              have au : (2:ℝ) ≤ A i h := by exact_mod_cast ha i h
              have vu : (V i ω h:ℝ) ≤ A i h := by exact_mod_cast hv i ω h
              unfold g
              rw [one_div, inv_mul_eq_div]
              apply (le_div_iff₀ d).mpr
              apply (sq_le_sq₀ (by positivity) (by positivity)).mp
              rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
              calc
                _ ≤ 2*((A i h:ℝ)-1)*((j i h:ℝ)+1)^2 :=
                  mul_le_mul_of_nonneg_right (by linarith only [au,vu]) (sq_nonneg _)
                _ ≤ _ := by linarith only [maxh]
            unfold har
            rw [sum_mul]
            calc
              S i ω ≤ ∑ h, g (j i h) := sum_le_sum (fun h _ => bound h)
              _ = ∑ n ∈ univ.image (j i), g n := (sum_image ij.injOn).symm
              _ ≤ ∑ n ∈ range H, g n :=
                sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => by unfold g; positivity)
          refine sufficient (8 * har^2 * Φ) ?_ ?_
          · intro ω
            calc
              _ ≤ (har * √(2*Φ) + har * √(2*Φ))^2 :=
                pow_le_pow_left₀ (by unfold S; positivity) (add_le_add (side 0 ω) (side 1 ω)) _
              _ = _ := by
                rw [← two_mul, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
                ring
          · rw [← mul_assoc, ← mul_assoc, mul_comm (Γ^2)]
            exact budget
        · intro E eh budget
          let D := fun i => (E i : ℝ) * (min (E i) H : ℕ)
          have one (i ω) : S i ω ^ 2 ≤ 2*D i := by
            have hsize : K i ≤ min (E i) H := by
              refine le_min ?_ (by simpa using Fintype.card_le_of_injective (active i) (inj i))
              have aux : ∑ _j : Fin (K i), (1:ℕ) ≤ ∑ j, (A i j - 1) := by
                apply sum_le_sum
                intro h _
                have := ha i h
                omega
              simpa using aux.trans (eh i)
            have htotal : (∑ h, V i ω h) ≤ 2 * E i := by
              apply le_trans _ (Nat.mul_le_mul_left 2 (eh i))
              rw [mul_sum]
              apply sum_le_sum
              intro h _
              have := ha i h
              have := hv i ω h
              omega
            have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (K i) => (1:ℝ))
              (fun h => √(V i ω h : ℝ))
            simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_sqrt (Nat.cast_nonneg _),
              card_univ,Fintype.card_fin] at cs
            refine le_trans cs ?_
            have hsize' : (K i : ℝ) ≤ (min (E i) H : ℕ) := by exact_mod_cast hsize
            have htotal' : (∑ h, (V i ω h : ℝ)) ≤ 2 * E i := by exact_mod_cast htotal
            refine (mul_le_mul hsize' htotal' (by positivity) (by positivity)).trans_eq ?_
            unfold D
            ring
          refine sufficient (4 * ∑ i, D i) ?_ ?_
          · intro ω
            rw [Fin.sum_univ_two]
            nlinarith only [one 0 ω,one 1 ω,sq_nonneg (S 0 ω - S 1 ω)]
          · rw [← mul_assoc, mul_comm (Γ^2)]
            exact budget

      intro N E _ _ T H hH hT δ m κ hd hd1 hm nodes up X D _ own obs act par dep hmenu hdep hpar
        hprev hlegal hrec c hc init kernel cost hloss K active complement inj project label ix leaf₀ plans
        menu base U policyA χ law ownmass Z S Q chance d path pick loss mapping rep terminal inactive feasible
        q₀ r v₀ P Tape past draw wt Ω w hist a z q v reward J lossTot n initN
        I L shift k V scale b g inc est B lam F avg gap R Reg ok C Γ hmI hk hk' update optimal
      have space : ∀ i, Convex ℝ (Q i) ∧ IsCompact (Q i) ∧
            (∀ u ∈ U (i==1), ∀ e, project i u e ∈ Set.Icc (0:ℝ) 1) := by
        have convexU (b : Bool) : Convex ℝ (U b) := by
          intro u hu v hv a c' ha hc' hac
          refine ⟨fun e => add_nonneg (mul_nonneg ha (hu.1 e)) (mul_nonneg hc' (hv.1 e)),?_⟩
          intro x
          simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
            hu.2 x,hv.2 x]
          unfold base
          cases par b x with
          | none => simpa using hac
          | some e => rfl
        have boundedU (b : Bool) (u) (hu : u ∈ U b) (e) : u e ≤ 1 := by
          induction e using WellFounded.induction (measure (fun a => dep b (own b a))).wf with
          | h e ih =>
            have mem : e ∈ menu b (own b e) := by simp [menu]
            have le : u e ≤ ∑ j ∈ menu b (own b e), u j :=
              single_le_sum (fun a _ => hu.1 a) mem
            rw [hu.2] at le
            refine le.trans ?_
            unfold base
            cases h : par b (own b e) with
            | none => exact le_rfl
            | some a => exact ih a (hpar b _ _ h)
        have compactU (b : Bool) : IsCompact (U b) := by
          have cont (x) : Continuous (fun u => base b u x) := by
            unfold base
            cases par b x with
            | none => exact continuous_const
            | some a => exact continuous_apply a
          have closed : IsClosed (U b) := by
            unfold U
            simp only [Set.ofPred_and,Set.ofPred_forall]
            exact (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
              (isClosed_iInter fun x => isClosed_eq
                (continuous_finsetSum _ (fun e _ => continuous_apply e)) (cont x))
          exact (isCompact_Icc (a := (0 : D b → ℝ)) (b := (1 : D b → ℝ))).of_isClosed_subset
            closed (fun u hu => ⟨hu.1,boundedU b u hu⟩)
        intro i
        refine ⟨?_,?_,?_⟩
        · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb hab
          have comb := convexU (i==1) hu hv ha hb hab
          refine ⟨_,comb,?_⟩
          funext e
          simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
          rcases mapping i e with ⟨d,hd⟩|⟨k,_,hk⟩
          · rw [hd _ comb,hd u hu,hd v hv]
            rfl
          · rw [hk _ comb,hk u hu,hk v hv,← add_mul,hab,one_mul]
        · apply (compactU (i==1)).image_of_continuousOn
          apply continuousOn_pi.mpr
          intro e
          rcases mapping i e with ⟨d,hd⟩|⟨k,_,hk⟩
          · exact (continuous_apply d).continuousOn.congr (fun u hu => hd u hu)
          · exact continuousOn_const.congr (fun u hu => hk u hu)
        · intro u hu e
          rcases mapping i e with ⟨d,hd⟩|⟨k,hk,h⟩
          · rw [hd _ hu]
            exact ⟨hu.1 d,boundedU _ _ hu d⟩
          · rwa [h _ hu]
      have size (i) : K i ≤ H := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (active i) (inj i)
      have process := model T H hH nodes up X D own obs act par dep hmenu hdep hpar hprev hlegal hrec
        c hc init kernel cost hloss K active complement inj project label ix leaf₀ plans
        (fun i => (space i).2.2) rep terminal inactive feasible
      obtain ⟨prob,box,feas,observed,ordered,mass,positive,norm,record,pred,_,cell,row,col⟩ := process
      have run := joint w positive norm T H hT hH K size δ m κ hd hd1 hm Q (fun i => (space i).1)
        (fun i => (space i).2.1) box ix chance reward prob hist a z q n v feas initN observed ordered
        mass record pred (by
          intro i l h e t lt σ
          convert cell i l h e t lt σ using 2
          all_goals congr 1) hmI hk hk' update optimal row col
      refine ⟨norm,run,?_⟩
      intro unit mode
      have gp : 0 ≤ Γ := by
        unfold Γ
        split
        · exact mul_nonneg (by norm_num) (by linarith only [hm,hmI])
        · exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      have every := run.2.2.1 unit
      obtain ⟨bad,_,failure,_,risk⟩ := run.2.2.2.2.2
      exact transfer w (fun ω => (positive ω).le) T H hT hH K active inj V gap Γ δ gp bad failure
        (fun ω h0 h1 => (risk mode ω h0 h1).2 (every 0 ω) (every 1 ω))
    have learner {A : Type} :
        let P := A → ℝ
        let visible := fun (B : Set (Option A × Finset A)) =>
          {x : P | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2, x e) = b.1.elim (1:ℝ) x}
        ∃ pick : Set (Option A × Finset A) → (P → ℝ) → P,
        ∀ {D X : Type} [Fintype D] (name : D → A) (hn : Function.Injective name)
          (H : ℕ) (own : D → X) (par : X → Option D) (dep : X → ℕ)
          (hmenu : ∀ x, ∃ e, own e = x) (hdep : ∀ x, dep x < H)
          (hpar : ∀ x e, par x = some e → dep (own e) < dep x)
          {E Ω : Type} [Fintype E] [DecidableEq E] (K T : ℕ) (I m κ : ℝ)
          (hT : 0 < T) (hm : 0 < m)
          (M : Ω → ℕ → Set X) (cl : ∀ ω s x, x ∈ M ω s → ∀ e, par x = some e → own e ∈ M ω s)
          (a : Ω → ℕ → Fin K → E) (z : Ω → ℕ → Fin K → ℝ)
          (readKey : E → Option D)
          (seen : ∀ ω s h e, readKey (a ω s h) = some e → own e ∈ M ω s),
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
        let shift : ℝ := m / (3*m+2*T)
        let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
        ∃ (plans : Ω → ℕ → D → ℝ) (n : Ω → ℕ → W),
          let q := fun ω t => project (plans ω t)
          let g := fun ω t (e : Fin K × E) =>
            (4*I + κ / scale ω t e.1) / (m + n ω t e)
          let inc := fun ω t (e : Fin K × E) =>
            if a ω t e.1 = e.2 then 1/(q ω t e + g ω t e) else 0
          let est := fun ω t (e : Fin K × E) =>
            if e.2 = a ω t e.1 then z ω t e.1/(q ω t e + g ω t e) else 0
          let weight := fun ω t (e : Fin K × E) =>
            scale ω t e.1 * ((if 0 < n ω t e then m else 0) + n ω t e)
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
            IsMinOn (sparse ω t) (visible (info ω t)) (pick (info ω t) (sparse ω t))) ∧
          ∀ ω τ t, (∀ s < t, M ω s = M τ s ∧ a ω s = a τ s ∧ z ω s = z τ s) →
            plans ω t = plans τ t ∧ n ω t = n τ t := by
      clear bound
      have menuChoice {A : Type} :
          let P := A → ℝ
          let visible := fun (B : Set (Option A × Finset A)) =>
            {x : P | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2, x e) = b.1.elim (1:ℝ) x}
          ∃ pick : Set (Option A × Finset A) → (P → ℝ) → P,
          ∀ {D X : Type} [Fintype D] (name : D → A) (hn : Function.Injective name)
            (H : ℕ) (own : D → X) (par : X → Option D) (dep : X → ℕ)
            (hmenu : ∀ x, ∃ e, own e = x) (hdep : ∀ x, dep x < H)
            (hpar : ∀ x e, par x = some e → dep (own e) < dep x)
            (R : Set X) (closed : ∀ x ∈ R, ∀ e, par x = some e → own e ∈ R),
          let menu := fun x => univ.filter (fun e => own e = x)
          let base := fun (q : D → ℝ) x => (par x).elim (1:ℝ) q
          let U : Set (D → ℝ) := {q | (∀ e, 0 ≤ q e) ∧ ∀ x, ∑ e ∈ menu x, q e = base q x}
          let B := (fun x => ((par x).map name,(menu x).image name)) '' R
          ∀ f : (D → ℝ) → ℝ, ContinuousOn f U →
            (∀ u v : D → ℝ, (∀ e, own e ∈ R → u e = v e) → f u = f v) →
            let obj := fun x : P => f (fun d => x (name d))
            let v := pick B obj
            (v ∈ visible B ∧ IsMinOn obj (visible B) v) ∧
            ∃ u ∈ U, IsMinOn f U u ∧
              (∀ e, own e ∈ R → u e = v (name e)) ∧
              ∀ e, own e ∉ R → u e = base u (own e) / (menu (own e)).card := by
        intro P visible
        have choice (S : Set P) (f : P → ℝ) :
            ∃ x : P, (∃ u ∈ S, IsMinOn f S u) → x ∈ S ∧ IsMinOn f S x := by
          by_cases h : ∃ u ∈ S, IsMinOn f S u
          · obtain ⟨u,hu,ho⟩ := h
            exact ⟨u,fun _ => ⟨hu,ho⟩⟩
          · exact ⟨0,fun h' => (h h').elim⟩
        choose select works using choice
        let pick := fun B => select (visible B)
        refine ⟨pick,?_⟩
        intro D X _ name hn H own par dep hmenu hdep hpar R closed menu base U B f cont support obj v
        let L := D → ℝ
        have mem (x e) : e ∈ menu x ↔ own e = x := by simp [menu]
        have size (x) : 0 < ((menu x).card:ℝ) := by
          obtain ⟨e,he⟩ := hmenu x
          exact_mod_cast card_pos.mpr (show (menu x).Nonempty from ⟨e,(mem x e).mpr he⟩)
        have lift (S : Set X) (cl : ∀ x ∈ S, ∀ e, par x = some e → own e ∈ S)
            (v : L) (nv : ∀ e, 0 ≤ v e) (hv : ∀ x ∈ S, ∑ e ∈ menu x, v e = base v x) :
            ∃ u ∈ U, (∀ e, own e ∈ S → u e = v e) ∧
               ∀ e, own e ∉ S → u e = base u (own e) / (menu (own e)).card := by
          have build (n : ℕ) : ∃ u : L, (∀ e, 0 ≤ u e) ∧ (∀ e, own e ∈ S → u e = v e) ∧
              ∀ x, dep x < n → (∑ e ∈ menu x, u e) = base u x ∧
                (x ∉ S → ∀ e ∈ menu x, u e = base u x / (menu x).card) := by
            induction n with
            | zero => exact ⟨v,nv,fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
            | succ n ih =>
              obtain ⟨u,nu,agree,old⟩ := ih
              let w := fun e => if dep (own e) = n ∧ own e ∉ S then
                base u (own e) / (menu (own e)).card else u e
              have prior (x) (hx : dep x ≤ n) : base w x = base u x := by
                unfold base
                cases h : par x with
                | none => rfl
                | some e => exact if_neg (fun eq => ((hpar x e h).trans_le hx).ne eq.1)
              have keep (e) (he : own e ∈ S) : w e = v e := by simp only [w,he,not_true_eq_false,
                and_false,if_false,agree e he]
              refine ⟨w,?_,keep,?_⟩
              · intro e
                unfold w
                split
                · apply div_nonneg _ (size _).le
                  unfold base
                  cases par (own e) with
                  | none => exact zero_le_one
                  | some a => exact nu a
                · exact nu e
              intro x hx
              have le := Nat.le_of_lt_succ hx
              by_cases xs : x ∈ S
              · have eq : base w x = base v x := by
                  unfold base
                  cases h : par x with
                  | none => rfl
                  | some e => exact keep e (cl x xs e h)
                refine ⟨?_,fun no => (no xs).elim⟩
                rw [eq,← hv x xs]
                exact sum_congr rfl fun e he => keep e (by rwa [(mem x e).mp he])
              rw [prior x le]
              have eq (e) (he : e ∈ menu x) : w e = base u x / (menu x).card := by
                rcases le.eq_or_lt with hn | lt
                · simp only [w,(mem x e).mp he,hn,xs,not_false_eq_true,and_self,if_true]
                · have pr : w e = u e := if_neg fun h => lt.ne ((mem x e).mp he ▸ h.1)
                  rw [pr]
                  exact (old x lt).2 xs e he
              refine ⟨?_,fun _ => eq⟩
              rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size x).ne']
          obtain ⟨u,nu,agree,flow⟩ := build H
          exact ⟨u,⟨nu,fun x => (flow x (hdep x)).1⟩,agree,fun e he =>
            (flow (own e) (hdep _)).2 he e ((mem _ _).mpr rfl)⟩
        have compact : IsCompact U := by
          have bounded (e : D) : ∀ u ∈ U, u e ≤ 1 := by
            induction e using WellFounded.induction (measure (fun a => dep (own a))).wf with
            | h e ih =>
              intro u hu
              have le : u e ≤ ∑ j ∈ menu (own e), u j :=
                single_le_sum (fun a _ => hu.1 a) ((mem _ _).mpr rfl)
              rw [hu.2] at le
              refine le.trans ?_
              unfold base
              cases h : par (own e) with
              | none => exact le_rfl
              | some a => exact ih a (hpar _ _ h) u hu
          have cb (x) : Continuous (fun u => base u x) := by
            unfold base
            cases par x with
            | none => exact continuous_const
            | some e => exact continuous_apply e
          have cu : IsClosed U := by
            unfold U
            simp only [Set.ofPred_and,Set.ofPred_forall]
            exact (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
              (isClosed_iInter fun x => isClosed_eq
                (continuous_finsetSum _ (fun e _ => continuous_apply e)) (cb x))
          exact (isCompact_Icc (a := (0 : D → ℝ)) (b := (1 : D → ℝ))).of_isClosed_subset
            cu (fun u hu => ⟨hu.1,fun e => bounded e u hu⟩)
        obtain ⟨u,hu,_⟩ := lift ∅ (by simp) 0 (fun _ => le_rfl) (by simp)
        obtain ⟨y,hy,minY⟩ := compact.exists_isMinOn ⟨u,hu⟩ cont
        let pack := fun (q : L) (a : A) => ∑ e ∈ univ.filter (fun d => name d = a), q e
        have point (q e) : pack q (name e) = q e := by
          have eq : univ.filter (fun d => name d = name e) = {e} := by
            ext d
            simp only [mem_filter,mem_univ,true_and,mem_singleton,hn.eq_iff]
          simp only [pack,eq,sum_singleton]
        have sub (q : L) : (fun d => pack q (name d)) = q := funext (point q)
        have reduce (x : X) (w : P) :
            ((∑ e ∈ (menu x).image name, w e) = ((par x).map name).elim (1:ℝ) w) ↔
            (∑ e ∈ menu x, w (name e)) = base (fun d => w (name d)) x := by
          rw [sum_image hn.injOn]
          unfold base
          cases par x <;> rfl
        have projects (q) (hq : q ∈ U) : pack q ∈ visible B := by
          refine ⟨fun _ => sum_nonneg (fun e _ => hq.1 e),?_⟩
          rintro _ ⟨x,_,rfl⟩
          apply (reduce x (pack q)).mpr
          simp only [point, hq.2]
        have extend (w) (hw : w ∈ visible B) :
            ∃ u ∈ U, (∀ e, own e ∈ R → u e = w (name e)) ∧
              ∀ e, own e ∉ R → u e = base u (own e) / (menu (own e)).card :=
          lift R closed (fun d => w (name d)) (fun e => hw.1 _) (fun x hx =>
            (reduce x w).mp (hw.2 _ ⟨x,hx,rfl⟩))
        have packeq (q) : obj (pack q) = f q := by unfold obj; rw [sub]
        have best : IsMinOn obj (visible B) (pack y) := by
          intro w hw
          obtain ⟨u,hu,eq,_⟩ := extend w hw
          change obj (pack y) ≤ obj w
          rw [packeq]
          exact (show f y ≤ f u from minY hu).trans_eq (support _ _ eq)
        have good : v ∈ visible B ∧ IsMinOn obj (visible B) v :=
          works _ obj ⟨_,projects y hy,best⟩
        obtain ⟨z,hz,agree,rest⟩ := extend v good.1
        refine ⟨good,z,hz,?_,agree,rest⟩
        intro b hb
        have eq : f z = obj v := support _ _ agree
        change f z ≤ f b
        rw [eq,← packeq b]
        exact good.2 (projects b hb)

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
        clear menuChoice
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

      intro P visible
      obtain ⟨pick,valid⟩ := menuChoice (A := A)
      refine ⟨pick,?_⟩
      intro D X _ name hn H own par dep hmenu hdep hpar E Ω _ _ K T I m κ hT hm M cl a z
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
            IsMinOn ob (visible b) v := by
        by_cases ok : (∀ x ∈ S, ∀ e, par x = some e → own e ∈ S) ∧
            ContinuousOn (fun u => f (project u)) U ∧
            (∀ u v : D → ℝ, (∀ e, own e ∈ S → u e = v e) → f (project u) = f (project v))
        · obtain ⟨⟨_,best⟩,u,hu,opt,hv,rest⟩ := valid name hn H own par dep hmenu hdep hpar
            S ok.1 (fun u => f (project u)) ok.2.1 ok.2.2
          exact ⟨u,fun _ _ _ => ⟨hu,opt,hv,rest,best⟩⟩
        · exact ⟨0,fun h1 h2 h3 => (ok ⟨h1,h2,h3⟩).elim⟩
      choose select works using realize
      have shiftpos : 0 < shift := by unfold shift; positivity
      let G := fun (d : Fin K → ℝ) (v : W) (e : Fin K × E) =>
        (4*I + κ / d e.1) / (m + v e)
      let wt := fun (d : Fin K → ℝ) (v : W) (e : Fin K × E) =>
        d e.1 * ((if 0 < v e then m else 0) + v e)
      let State := W × (W → ℝ)
      let step := fun (ω : Ω) (t : ℕ) (d d' : Fin K → ℝ) (s : State) =>
        let u := project (select (R ω t) s.2)
        let v : W := fun e => s.1 e +
          if a ω t e.1 = e.2 then 1/(u e + G d s.1 e) else 0
        let r : W := fun e =>
          if e.2 = a ω t e.1 then z ω t e.1/(u e + G d s.1 e) else 0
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
        support K T I m κ Set.univ a z q n init (fun ω s _ => update ω s) t ht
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
        refine ⟨hu,?_,known,other,fun _ => rfl,best⟩
        rintro _ ⟨u,h,rfl⟩
        exact ho h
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
    have paths {N : Type} (H : ℕ) (hH : 0 < H)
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
        (L : ∀ i, D i → Option (D i)) (pool : Bool)
        (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H) :
        let menu := fun i x => univ.filter (fun e => own i e = x)
        let key := fun i e => if pool then L i e else some e
        let Z := ↥(nodes H)
        let seen := fun i (y : Z) => {x | ∃ j : Fin H,
          x = own i (act i ((up^[H-(j.val+1)]) y.val))}
        (∀ i e, L i e = if 2 ≤ (menu i (own i e)).card then some e
                         else (par i (own i e)).bind (L i)) →
        (∀ i (y : Z) x, x ∈ seen i y → ∀ e, par i x = some e → own i e ∈ seen i y) ∧
        (∀ (i : Fin 2) (y : Z) (h : Fin (K i)) e,
          key (i==1) (act (i==1) ((up^[H-((active i h).val+1)]) y.val)) = some e →
          own (i==1) e ∈ seen (i==1) y) := by
      clear bound learner
      intro menu key Z seen rules
      have ancestor (t : ℕ) (k : ℕ) (hk : t ≤ k) (le : k ≤ H) (w) (hw : w ∈ nodes k) :
          (up^[k-t]) w ∈ nodes t := by
        induction k, hk using Nat.le_induction generalizing w with
        | base => simpa using hw
        | succ k hk ih =>
          rw [show k+1-t=(k-t)+1 by omega,Function.iterate_succ_apply]
          exact ih (by omega) _ (hprev k le w hw)
      have closed (i : Bool) (y : Z) (x) (hx : x ∈ seen i y) (e) (he : par i x = some e) :
          own i e ∈ seen i y := by
        obtain ⟨j,rfl⟩ := hx
        have hz := ancestor (j.val+1) H j.isLt le_rfl _ y.property
        rw [hlegal _ j.isLt _ hz i,hrec _ j.isLt _ (hprev _ j.isLt _ hz) i] at he
        split at he
        · contradiction
        · rename_i hne
          refine ⟨⟨j.val-1, by omega⟩,?_⟩
          change own i e = own i (act i ((up^[H-(j.val-1+1)]) y.val))
          rw [show H-(j.val-1+1) = H-(j.val+1)+1 by omega, Function.iterate_succ_apply',
              Option.some.inj he]
      refine ⟨closed,?_⟩
      have stored (i : Bool) (y : Z) (e : D i) (k : ℕ) (a : D i)
          (hk : dep i (own i a) < k) (ha : own i a ∈ seen i y) (he : L i a = some e) :
          own i e ∈ seen i y := by
        induction k generalizing a with
        | zero => omega
        | succ k ih =>
          rw [rules i a] at he
          split at he
          · rwa [← Option.some.inj he]
          · cases hp : par i (own i a) with
            | none => rw [hp] at he; contradiction
            | some b =>
              rw [hp] at he
              exact ih b (lt_of_lt_of_le (hpar i _ _ hp) (Nat.le_of_lt_succ hk))
                (closed i y _ ha _ hp) he
      intro i y h e he
      unfold key at he
      split at he
      · exact stored (i==1) y e H _ (hdep _ _) ⟨active i h,rfl⟩ he
      · exact ⟨active i h, congrArg (own (i==1)) (Option.some.inj he).symm⟩
    have tags {N : Type} (H : ℕ) (hH : 0 < H)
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
          let project := fun (i : Fin 2) (u : D (i==1) → ℝ) (e : Fin (K i) × E) =>
            (e.2 (i==1)).elim (1:ℝ) u
          ∃ (ix : (i : Fin 2) → ↥(nodes H) → Option (Fin (K i) × E)),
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
      clear bound learner paths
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
        project
      let ix := fun (i : Fin 2) (y : ↥(nodes H)) =>
        if h : ∃ a, (active i a).val + 1 = H then
          some (h.choose,code (i==1) (act (i==1) y.val)) else none
      refine ⟨ix,?_⟩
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
    intro Xplan visible
    obtain ⟨select,rule⟩ := learner (A := Names)
    refine ⟨select,?_⟩
    intro N T H hH hT δ m κ hd hd1 hm nodes up X D _ own obs act par dep hmenu hdep hpar
      hprev hlegal hrec c hc init kernel cost hloss K active complement inj name hn leaf₀
      menu base U A E tag
    obtain ⟨L0,rules,mass,depth,raw⟩ :=
      tags H hH nodes up X D own obs act par dep hmenu hdep hpar hprev hlegal hrec c kernel
    refine ⟨L0,rules,mass,depth,?_⟩
    intro pool key code width skip
    obtain ⟨mono,samples,count,identity,omitted,reps⟩ := raw pool
    refine ⟨mono,samples,count,identity,omitted,?_⟩
    intro last unused
    obtain ⟨ix,mapping,rep,terminal,inactive⟩ := reps K active cost last unused
    intro project
    refine ⟨ix,terminal,?_⟩
    intro label χ Z S Q chance d path pick loss menus readLeaf M form I L hmI hk hk'
    obtain ⟨closed,found⟩ := paths H hH nodes up X D own obs act par dep hmenu hdep hpar
      hprev hlegal hrec L0 pool K active rules
    let obsA := fun i σ s h => pick i h (readLeaf σ s)
    let obsZ := fun i σ s h => loss i h (readLeaf σ s)
    let readKey := fun (i : Fin 2) (e : E) => e (i==1)
    have visited (i σ s h e) (hkey : readKey i (obsA i σ s h) = some e) :
        own (i==1) e ∈ M (i==1) σ s := by
      apply found i (readLeaf σ s) h
      simpa only [readKey,obsA,pick,path,d,label,code,tag,Function.update_self] using hkey
    have ex (i : Fin 2) := rule (name (i==1)) (hn _) H (own _) (par (i==1)) (dep (i==1))
      (hmenu (i==1)) (hdep (i==1)) (hpar (i==1)) (K i) T I m κ hT (by linarith only [hm])
      (M (i==1)) (fun σ s => closed (i==1) (readLeaf σ s)) (obsA i) (obsZ i) (readKey i) (visited i)
    choose full nums props using ex
    let plans : (i : Bool) → ℕ → S → D i → ℝ := fun i => match i with
      | false => fun t σ => full 0 σ t
      | true => fun t σ => full 1 σ t
    have same (i : Fin 2) (t σ) : plans (i==1) t σ = full i σ t := by fin_cases i <;> rfl
    have feasible (i t) (ht : t ≤ T) (σ) : plans i t σ ∈ U i := by
      cases i
      · exact ((props 0).2.2.1 σ t ht).1
      · exact ((props 1).2.2.1 σ t ht).1
    refine ⟨plans,feasible,?_,?_⟩
    · intro i t σ τ ht prior
      rw [same,same]
      exact ((props i).2.2.2 σ τ t
        (fun s hs => ⟨(prior s hs).1,funext (prior s hs).2.1,funext (prior s hs).2.2⟩)).1
    intro q₀ r v₀ P Tape past draw wt Ω w hist a z q v reward J lossTot
    let tape := fun (ω : Ω) (j : Fin T) => some (ω.val j)
    let n := fun i (ω : Ω) => nums i (tape ω)
    have initN (i ω e) : n i ω 0 e = 0 := (props i).1 (tape ω) e
    refine ⟨n,initN,?_⟩
    intro shift k V scale b g inc est B lam F recSet info sparse
    have playeq (i : Fin 2) (t) (ω : Ω) :
        plans (i==1) t (hist t ω) = full i (tape ω) t := by
      rw [same]
      refine ((props i).2.2.2 _ _ t ?_).1
      intro s hs
      have eq : readLeaf (hist t ω) s = readLeaf (tape ω) s := by
        unfold readLeaf
        split
        · simp only [hist,past,hs,if_true,tape]
        · rfl
      unfold M obsA obsZ
      rw [eq]
      exact ⟨rfl,rfl,rfl⟩
    have qeq (i ω) : q i ω = fun t => project i (full i (tape ω) t) := by
      funext t
      unfold q q₀
      rw [playeq]
    have leafEq (ω : Ω) : readLeaf (tape ω) = fun t => draw t ω.val := by
      funext t
      unfold readLeaf draw
      split <;> rfl
    have aEq (i ω) : a i ω = obsA i (tape ω) := by unfold obsA a; rw [leafEq]
    have zEq (i ω) : z i ω = obsZ i (tape ω) := by unfold obsZ z; rw [leafEq]
    have mEq (i ω t) : recSet i ω t = {x | ∃ s < t, x ∈ M i (tape ω) s} := by
      unfold M recSet
      rw [leafEq]
    constructor
    · intro i ω t ht
      dsimp only
      unfold info sparse F est g b lam scale k
      simp only [playeq,mEq,aEq,zEq,qeq]
      exact ((props i).2.2.1 (tape ω) t ht).2.2
    intro avg gap R Reg ok C Γ
    have update (i ω t) (_ : t < T) (e) : n i ω (t+1) e = n i ω t e + inc i ω t e := by
      unfold inc g b scale k
      simp only [aEq,qeq]
      exact (props i).2.1 (tape ω) t e
    have optimal (i ω t) (ht : t ≤ T) : ∀ x ∈ Q i, F i ω t (q i ω t) ≤ F i ω t x := by
      unfold F est g b lam scale k
      simp only [aEq,zEq,qeq]
      exact ((props i).2.2.1 (tape ω) t ht).2.1
    refine ⟨⟨update,optimal⟩,?_,?_⟩
    · intro i ω h
      apply Finset.card_le_card
      intro e he
      obtain ⟨s,_,rfl⟩ := mem_image.mp he
      have anc (t : ℕ) (k : ℕ) (hk : t ≤ k) (le : k ≤ H) (w') (hw : w' ∈ nodes k) :
          (up^[k-t]) w' ∈ nodes t := by
        clear bound tags paths rule
        induction k, hk using Nat.le_induction generalizing w' with
        | base => simpa using hw
        | succ k hk ih =>
          rw [show k+1-t=(k-t)+1 by omega,Function.iterate_succ_apply]
          exact ih (by omega) _ (hprev k le w' hw)
      exact mem_image_of_mem _ (mem_image_of_mem _
        (anc _ H (active i h).isLt le_rfl _ (draw s ω.val).property))
    exact bound (E := E) T H hH hT δ m κ hd hd1 hm nodes up X D own obs act par dep hmenu hdep hpar
      hprev hlegal hrec c hc init kernel cost hloss K active complement inj project label ix leaf₀ plans
      mapping rep terminal inactive feasible n initN hmI hk hk' update optimal
  intro Xplan visible
  obtain ⟨select,rule⟩ := run (Names := Names)
  refine ⟨select,rule,?_,?_,?_⟩
  · intro T H hH hT δ κ hd hd1 total u E₀ m I L Γ score Φ D₀ har factor mode
    have tpos : 0 < (T : ℝ) := by exact_mod_cast hT
    have hpos : (1:ℝ) ≤ H := by exact_mod_cast hH
    have hL : 1 ≤ L := by
      unfold L m
      exact (le_log_iff_exp_le (by positivity)).mpr
        (by linarith only [Real.exp_one_lt_d9,tpos])
    have hLI : L ≤ I := by
      unfold I L m
      rw [div_one]
      apply log_le_log (by positivity)
      apply (le_div_iff₀ hd).mpr
      have hc := mul_le_mul_of_nonneg_left hd1.le (show 0 ≤ 4+2*(T:ℝ) by positivity)
      have hg := mul_le_mul_of_nonneg_right hpos (show 0 ≤ ((T:ℝ)+1)^4 by positivity)
      linarith only [hc,hg,show (4:ℝ)+2*T ≤ 16*((T:ℝ)+1)^4 from by
        nlinarith only [tpos,pow_nonneg tpos.le 3, pow_nonneg tpos.le 4,sq_nonneg (T:ℝ)]]
    have hmI : m ≤ 4*I := by unfold m; linarith only [hL,hLI]
    have lp : 0 < L := by linarith only [hL]
    have ip := lp.trans_le hLI
    have tune : 1 ≤ √(I/L) := by
      apply (le_sqrt (by norm_num) (by positivity)).mpr
      rw [one_pow,le_div_iff₀ lp,one_mul]
      exact hLI
    have hh : 1 ≤ κ ∧ κ ≤ √(I/L) := by
      rcases mode with eq|eq
      · exact ⟨eq.ge,eq.le.trans tune⟩
      · exact ⟨tune.trans eq.ge,eq.le⟩
    have gp : 0 ≤ Γ := by unfold Γ; split <;> positivity
    obtain ⟨K,active,inj,schedule,guarantee⟩ := stages H hH total u E₀
    refine ⟨K,active,inj,schedule,?_⟩
    intro N nodes up X D _ own obs act par dep hmenu hdep hpar hprev hlegal hrec
      c hc init kernel cost hloss complement name hn leaf₀ menu base U A E tag
    obtain ⟨L0,rules,mass,depth,raw⟩ := rule T H hH hT δ m κ hd hd1 le_rfl nodes up X D own obs act par dep
      hmenu hdep hpar hprev hlegal hrec c hc init kernel cost hloss K active complement inj name hn leaf₀
    refine ⟨L0,rules,mass,depth,?_⟩
    intro pool key code width W cap
    obtain ⟨mono,samples,count,identity,omitted,reps⟩ := raw pool
    have oneW (i : Fin 2) (j : Fin H) : 1 ≤ W i j := by
      have anc (k : ℕ) (hk : j.val+1 ≤ k) (hle : k ≤ H) (w') (hw : w' ∈ nodes k) :
          (up^[k-(j.val+1)]) w' ∈ nodes (j.val+1) := by
        induction k, hk using Nat.le_induction generalizing w' with
        | base => simpa using hw
        | succ k hk ih =>
          rw [show k+1-(j.val+1)=(k-(j.val+1))+1 by omega,Function.iterate_succ_apply]
          exact ih (by omega) _ (hprev k hle w' hw)
      apply Finset.card_pos.mpr
      exact ⟨_,mem_image_of_mem _ (mem_image_of_mem _ (anc H j.isLt le_rfl _ leaf₀.property))⟩
    have growth (i : Fin 2) : Monotone (W i) := by
      intro x y le
      have aux (k : ℕ) (hk : x.val ≤ k) (lt : k < H) :
          width (i==1) x.val ≤ width (i==1) k := by
        induction k, hk using Nat.le_induction with
        | base => exact le_rfl
        | succ k hk ih => exact (ih (Nat.lt_of_succ_lt lt)).trans (mono _ k lt)
      exact aux y.val le y.isLt
    obtain ⟨unused,sizing⟩ := guarantee W oneW growth cap
    intro project
    have terminalDepth (i : Fin 2) :
        (∃ h, (active i h).val+1 = H) ∨ width (i==1) (H-1) ≤ 1 := by
      let j : Fin H := ⟨H-1,by omega⟩
      by_cases h : ∃ h, active i h = j
      · obtain ⟨k,hk⟩ := h
        left
        refine ⟨k,?_⟩
        rw [hk]
        exact Nat.sub_add_cancel hH
      · exact Or.inr (unused i j (fun k he => h ⟨k,he⟩))
    obtain ⟨ix,terminal,play⟩ := reps
      (fun i => (terminalDepth i).imp_right Or.inl)
      (fun i j miss => Or.inr (Or.inl (unused i j miss)))
    refine ⟨ix,terminal,?_⟩
    intro label χ Z S Q chance d path pick loss menus readLeaf M form
    obtain ⟨plans,feasible,privateResponses,data⟩ := play hmI hh.1 hh.2
    refine ⟨plans,feasible,privateResponses,?_⟩
    intro q₀ r v₀ P Tape past draw wt Ω w hist a z q v reward J lossTot
    obtain ⟨n,initN,record,details⟩ := data
    refine ⟨n,initN,?_⟩
    intro shift k V scale b g inc est B lam F recSet info sparse
    refine ⟨record,?_⟩
    intro full pay riskGap
    obtain ⟨_,vis,norm,_,risk⟩ := details
    refine ⟨norm,?_,vis,?_⟩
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
    · intro ε he budget
      let avg := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • q i ω t.val
      let gap := fun ω => sSup ((fun x => J x (avg 1 ω)) '' Q 0) - sInf (J (avg 0 ω) '' Q 1)
      have eq (ω : Ω) : gap ω = riskGap ω :=
        transfer T hT K D U project ix (fun i (z : Z) => act i z.val) terminal chance reward
          (fun i (t : Fin T) => plans i t.val (hist t.val ω))
          (fun i t => feasible i t.val t.isLt.le (hist t.val ω))
      refine le_trans (Finset.sum_le_sum ?_) (risk rfl mode).1
      intro ω _
      have nonneg : 0 ≤ w ω := ω.property.le
      have bd : Γ / √(T:ℝ) * (∑ i, ∑ h, √(V i ω h:ℝ)) ≤ ε := by
        have squared := sizing (fun i => V i ω) (fun i => vis i ω)
        have ineq := (div_le_iff₀ (by positivity : 0 < ε^2)).mp budget
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : 0 < √(T:ℝ))).mpr
        apply (sq_le_sq₀ (by positivity) (by positivity)).mp
        rw [mul_pow,mul_pow,Real.sq_sqrt tpos.le,mul_comm (ε^2)]
        exact (mul_le_mul_of_nonneg_left squared (sq_nonneg Γ)).trans ineq
      by_cases h : ε < riskGap ω
      · have h' := bd.trans_lt (h.trans_eq (eq ω).symm)
        exact le_of_eq (if_pos h |>.trans (if_pos h').symm)
      · rw [if_neg h]
        have nn (p : Prop) [Decidable p] : (0:ℝ) ≤ if p then w ω else 0 := by
          split
          · exact nonneg
          · exact le_rfl
        exact nn _
  · intro H ε δ E₀ hH hE he hed hd hd1 D₀ ρ u k₀ T I m L κ
    obtain ⟨K,active,inj,schedule,guarantee⟩ :=
      stages H hH true (fun _ _ => 1) E₀
    have sch : ∀ i (j : Fin H), (∃ h, active i h = j) ↔ H-j.val ≤ E₀ i := by
      simpa using schedule
    have tune := confidence H ε δ E₀ hH hE he hed hd hd1 K active inj sch
    have baseCap (i : Fin 2) : (∑ _j : Fin H, (1:ℕ)) ≤ H + E₀ i := by simp
    obtain ⟨hT,hm,hmI,hk,hk'⟩ :=
      (tune (fun _ _ => 1) (fun _ _ => le_rfl) baseCap).1
    have tpos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    refine ⟨K,active,inj,sch,⟨hT,hm,hmI,hk⟩,?_⟩
    intro N nodes up X D _ own obs act par dep hmenu hdep hpar hprev hlegal hrec
      c hc init kernel cost hloss complement name hn leaf₀ menu base U A E tag
    obtain ⟨L0,rules,mass,depth,raw⟩ := rule T H hH hT δ m κ hd hd1 hm nodes up X D own obs act par dep
      hmenu hdep hpar hprev hlegal hrec c hc init kernel cost hloss K active complement inj name hn leaf₀
    refine ⟨L0,rules,mass,depth,?_⟩
    intro pool key code width W cap
    obtain ⟨mono,samples,count,identity,omitted,reps⟩ := raw pool
    have oneW (i : Fin 2) (j : Fin H) : 1 ≤ W i j := by
      have anc (k : ℕ) (hk : j.val+1 ≤ k) (hle : k ≤ H) (w') (hw : w' ∈ nodes k) :
          (up^[k-(j.val+1)]) w' ∈ nodes (j.val+1) := by
        induction k, hk using Nat.le_induction generalizing w' with
        | base => simpa using hw
        | succ k hk ih =>
          rw [show k+1-(j.val+1)=(k-(j.val+1))+1 by omega,Function.iterate_succ_apply]
          exact ih (by omega) _ (hprev k hle w' hw)
      apply Finset.card_pos.mpr
      exact ⟨_,mem_image_of_mem _ (mem_image_of_mem _ (anc H j.isLt le_rfl _ leaf₀.property))⟩
    have growth (i : Fin 2) : Monotone (W i) := by
      intro x y le
      have aux (k : ℕ) (hk : x.val ≤ k) (lt : k < H) :
          width (i==1) x.val ≤ width (i==1) k := by
        induction k, hk using Nat.le_induction with
        | base => exact le_rfl
        | succ k hk ih => exact (ih (Nat.lt_of_succ_lt lt)).trans (mono _ k lt)
      exact aux y.val le y.isLt
    obtain ⟨unused,sizing⟩ := guarantee W oneW growth (by rw [if_pos rfl]; exact cap)
    intro project
    have terminalDepth (i : Fin 2) :
        (∃ h, (active i h).val+1 = H) ∨ width (i==1) (H-1) ≤ 1 := by
      let j : Fin H := ⟨H-1,by omega⟩
      by_cases h : ∃ h, active i h = j
      · obtain ⟨k,hk⟩ := h
        left
        refine ⟨k,?_⟩
        rw [hk]
        exact Nat.sub_add_cancel hH
      · exact Or.inr (unused i j (fun k he => h ⟨k,he⟩))
    obtain ⟨ix,terminal,play⟩ := reps
      (fun i => (terminalDepth i).imp_right Or.inl)
      (fun i j miss => Or.inr (Or.inl (unused i j miss)))
    refine ⟨ix,terminal,?_⟩
    intro label χ Z S Q chance d path pick loss menus readLeaf M form
    obtain ⟨plans,feasible,privateResponses,data⟩ := play hmI hk hk'
    refine ⟨plans,feasible,privateResponses,?_⟩
    intro q₀ r v₀ P Tape past draw wt Ω w hist a z q v reward J lossTot
    obtain ⟨n,initN,record,details⟩ := data
    refine ⟨n,initN,?_⟩
    intro shift k V scale b g inc est B lam F recSet info sparse
    refine ⟨record,?_⟩
    intro full pay riskGap
    obtain ⟨_,vis,norm,events,_⟩ := details
    refine ⟨norm,?_,vis,?_⟩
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
    · obtain ⟨_,ident,_,_,coeff,bad,_,joint,raw,_⟩ := events
      let avg := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • q i ω t.val
      let gap := fun ω => sSup ((fun x => J x (avg 1 ω)) '' Q 0) - sInf (J (avg 0 ω) '' Q 1)
      let R := fun i ω (u : Fin (K i) × E → ℝ) =>
        ∑ t ∈ range T, ∑ h, ∑ e, (q i ω t (h,e) - u (h,e))*v false i ω t (h,e)
      let Reg := fun i ω => sSup ((R i ω) '' Q i)
      have eq : gap = riskGap := by
        funext ω
        exact transfer T hT K D U project ix (fun i (z : Z) => act i z.val) terminal chance reward
          (fun i (t : Fin T) => plans i t.val (hist t.val ω))
          (fun i t => feasible i t.val t.isLt.le (hist t.val ω))
      obtain ⟨eligible,_,failure,success⟩ := (tune W oneW cap).2 w
        (fun ω => ω.property.le) norm a Reg gap bad vis ident coeff joint raw
      rw [eq] at failure success
      exact ⟨eligible,failure,success⟩
  · intro T H hH hT δ κ hd hd1 a₀ ha₀ m I L Γ u eligible score maxReg har mode
    have tpos : 0 < (T : ℝ) := by exact_mod_cast hT
    have hpos : (1:ℝ) ≤ H := by exact_mod_cast hH
    have hL : 1 ≤ L := by
      unfold L m
      exact (le_log_iff_exp_le (by positivity)).mpr
        (by linarith only [Real.exp_one_lt_d9,tpos])
    have hLI : L ≤ I := by
      unfold I L m
      rw [div_one]
      apply log_le_log (by positivity)
      apply (le_div_iff₀ hd).mpr
      have hc := mul_le_mul_of_nonneg_left hd1.le (show 0 ≤ 4+2*(T:ℝ) by positivity)
      have hg := mul_le_mul_of_nonneg_right hpos (show 0 ≤ ((T:ℝ)+1)^4 by positivity)
      linarith only [hc,hg,show (4:ℝ)+2*T ≤ 16*((T:ℝ)+1)^4 from by
        nlinarith only [tpos,pow_nonneg tpos.le 3, pow_nonneg tpos.le 4,sq_nonneg (T:ℝ)]]
    have hmI : m ≤ 4*I := by unfold m; linarith only [hL,hLI]
    have lp : 0 < L := by linarith only [hL]
    have ip := lp.trans_le hLI
    have tune : 1 ≤ √(I/L) := by
      apply (le_sqrt (by norm_num) (by positivity)).mpr
      rw [one_pow,le_div_iff₀ lp,one_mul]
      exact hLI
    have hh : 1 ≤ κ ∧ κ ≤ √(I/L) := by
      rcases mode with eq|eq
      · exact ⟨eq.ge,eq.le.trans tune⟩
      · exact ⟨tune.trans eq.ge,eq.le⟩
    have gp : 0 ≤ Γ := by unfold Γ; split <;> positivity
    obtain ⟨umono,caps,maximal,profile⟩ := regret H T hT a₀ ha₀
    obtain ⟨K,active,inj,schedule,_⟩ := stages H hH false u (fun _ => 0)
    have sch : ∀ i (j : Fin H), (∃ h, active i h = j) ↔ 2 ≤ u i j := by
      simpa using schedule
    refine ⟨umono,caps,maximal,K,active,inj,sch,?_⟩
    intro N nodes up X D _ own obs act par dep hmenu hdep hpar hprev hlegal hrec
      c hc init kernel cost hloss complement name hn leaf₀ menu base U A E tag
    obtain ⟨L0,rules,mass,depth,raw⟩ := rule T H hH hT δ m κ hd hd1 le_rfl nodes up X D own obs act par dep
      hmenu hdep hpar hprev hlegal hrec c hc init kernel cost hloss K active complement inj name hn leaf₀
    refine ⟨L0,rules,mass,depth,?_⟩
    intro pool key code width W cap
    obtain ⟨mono,samples,count,identity,omitted,reps⟩ := raw pool
    have growth (i : Fin 2) : Monotone (W i) := by
      intro x y le
      have aux (k : ℕ) (hk : x.val ≤ k) (lt : k < H) :
          width (i==1) x.val ≤ width (i==1) k := by
        induction k, hk using Nat.le_induction with
        | base => exact le_rfl
        | succ k hk ih => exact (ih (Nat.lt_of_succ_lt lt)).trans (mono _ k lt)
      exact aux y.val le y.isLt
    obtain ⟨effective,unused,conclude⟩ := profile K active inj sch W growth cap
    intro project
    have terminalDepth (i : Fin 2) :
        (∃ h, (active i h).val+1 = H) ∨ width (i==1) (H-1) ≤ 1 := by
      let j : Fin H := ⟨H-1,by omega⟩
      by_cases h : ∃ h, active i h = j
      · obtain ⟨k,hk⟩ := h
        left
        refine ⟨k,?_⟩
        rw [hk]
        exact Nat.sub_add_cancel hH
      · exact Or.inr (unused i j (fun k he => h ⟨k,he⟩))
    obtain ⟨ix,terminal,play⟩ := reps
      (fun i => (terminalDepth i).imp_right Or.inl)
      (fun i j miss => Or.inr (Or.inl (unused i j miss)))
    refine ⟨ix,terminal,?_⟩
    intro label χ Z S Q chance d path pick loss menus readLeaf M form
    obtain ⟨plans,feasible,privateResponses,data⟩ := play hmI hh.1 hh.2
    refine ⟨plans,feasible,privateResponses,?_⟩
    intro q₀ r v₀ P Tape past draw wt Ω w hist a z q v reward J lossTot
    obtain ⟨n,initN,record,details⟩ := data
    refine ⟨n,initN,?_⟩
    intro shift k V scale b g inc est B lam F recSet info sparse
    refine ⟨record,?_⟩
    intro full R fullReg
    obtain ⟨_,vis,norm,events,_⟩ := details
    refine ⟨norm,?_,effective,vis,?_⟩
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
    · obtain ⟨_,_,_,_,_,bad,_,joint,_,both⟩ := events
      let Reg := fun i ω => sSup ((R i ω) '' Q i)
      have eq : Reg = fullReg := by
        funext i ω
        unfold Reg fullReg Q
        rw [Set.image_image]
      have estimate := conclude a w bad Reg Γ δ (fun ω => ω.property.le) norm gp vis joint
        (fun ω h0 h1 => (both mode ω h0 h1).1)
      rw [eq] at estimate
      exact estimate

end AdaptiveFTRL.Foundations.UniformPlay
