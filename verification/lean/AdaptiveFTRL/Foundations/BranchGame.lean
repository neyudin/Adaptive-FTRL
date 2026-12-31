import Mathlib

namespace AdaptiveFTRL.Foundations.BranchGame
set_option autoImplicit false
set_option maxHeartbeats 140000000
set_option maxRecDepth 44000
open Finset Real Filter Topology
open scoped Classical

/- Corollary 19. The antecedent is the statement of UniformPlay.lean,
   reproduced verbatim. From that statement and the game assumptions
   we derive doubling directly from the chance kernel and perfect recall,
   and prove a gap bound for both choices of exploration. No size is
   needed by the rule. The explicit budget uses the total action count. -/
theorem result {Names : Type}
    (uniform : let Xplan := Names → ℝ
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
    1-δ ≤ ∑ ω, if ∀ i, fullReg i ω ≤ Γ * har * maxReg i then w ω else 0)) : let Xplan := Names → ℝ
    let visible := fun (B : Set (Option Names × Finset Names)) =>
      {x : Xplan | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2,x e) = b.1.elim (1:ℝ) x}
    ∃ select : Set (Option Names × Finset Names) → (Xplan → ℝ) → Xplan,
    ∀ (H : ℕ) (_hH : 0 < H) (ε δ₀ : ℝ) (_hε : 0 < ε) (_hd₀ : 0 < δ₀) (_hd₁ : δ₀ < 1)
      {N : Type} (nodes : ℕ → Finset N) (up : N → N)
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
    let _A := fun (i : Fin 2) (h : Fin H) => ((nodes (h.val+1)).image (act (i==1))).card
    let K := fun _ : Fin 2 => H
    let active := fun (_ : Fin 2) (h : Fin H) => h
    let E := ∀ i, Option (D i)
    let tag := fun i (e : Option (D i)) => Function.update (fun j => (none : Option (D j))) i e
    let code := fun i e => tag i (some e)
    let epoch := fun (T : ℕ) (δ : ℝ) (tuned : Bool) (O : Type) (p₁ : O → ℝ)
        (vis : O → Fin 2 → Fin H → ℕ) (lossR : O → Fin 2 → ℝ) (gap₁ : O → ℝ) =>
        let m : ℝ := 1
      let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
      let L := log (4+2*(T:ℝ)/m)
      let κ := if tuned then √(I/L) else 1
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
      ∃ e : O ≃ Ω, (∀ o, p₁ o = w (e o)) ∧ (∀ o i h, vis o i h = V i (e o) h) ∧
        (∀ o i, lossR o i = Reg i (e o)) ∧ ∀ o, gap₁ o = gap (e o)
    let size := fun (i : Fin 2) (j : ℕ) => ((nodes (j+1)).image (act (i==1))).card
    let C := ∑ i, ∑ j ∈ range H, (size i j : ℝ)
    let B := max 1 (C/ε^2)
    let r := 1 + log (16 * H * B / δ₀)
    let budget := ⌈2^32 * B * r^2⌉₊
    (∀ i t, t < H → ∀ y ∈ nodes t, 2 ≤ (menu i (obs i y)).card) →
    (∀ i j, j+1 < H → 2 * size i j ≤ size i (j+1)) ∧
    1 ≤ budget ∧ (budget:ℝ) ≤ 2^33 * B * r^2 ∧
    ∀ (T : ℕ) (tuned : Bool), 0 < T →
      let I := log (16 * H * ((T:ℝ)+1)^4 / δ₀)
      let L := log (4+2*(T:ℝ)/1)
      let Γ := if tuned then 48 * √(I*L) else 48 * I
      (T = budget ∨ 32 * Γ^2 * C / ε^2 ≤ T) →
      ∃ (O : Type) (p : O → ℝ) (vis : O → Fin 2 → Fin H → ℕ)
        (lossR : O → Fin 2 → ℝ) (gap₁ : O → ℝ) (ft : Fintype O),
      letI := ft
      (epoch T δ₀ tuned O p vis lossR gap₁) ∧
      (∀ o, 0 ≤ p o) ∧ (∑ o, p o = 1) ∧
      (∀ o, (∑ i, ∑ h, √(vis o i h : ℝ)) ≤ 4 * √(2 * C)) ∧
      (∑ o, if ε < gap₁ o then p o else 0) ≤ δ₀ := by
  have trial (H : ℕ) (B δ : ℝ) (hH : 1 ≤ H) (hB : 1 ≤ B)
      (hd : 0 < δ) (hd1 : δ ≤ 1) :
      let L := 1 + log (16 * H * B / δ)
      let T := ⌈2^32 * B * L^2⌉₊
      let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
      1 ≤ T ∧ (T:ℝ) ≤ 2^33 * B * L^2 ∧
        32 * (48*I)^2 * B ≤ T := by
    clear uniform
    intro L T I
    have one : (1:ℝ) ≤ H := by exact_mod_cast hH
    have bp : 0 < B := by linarith
    have hp : (0:ℝ) < H := by linarith
    have z : 1 ≤ 16 * (H:ℝ) / δ := (le_div_iff₀ hd).mpr (by linarith)
    have lh : log H ≤ log (16*H*B/δ) :=
      log_le_log hp ((le_div_iff₀ hd).mpr (by nlinarith [mul_le_mul_of_nonneg_left hd1 hp.le]))
    have l1 : 1 ≤ L := by
      unfold L
      linarith [log_nonneg one]
    have lp : 0 < L := by linarith
    have t1 : 1 ≤ B * L^2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ l1)
    have lo : 2^32 * B * L^2 ≤ (T:ℝ) := Nat.le_ceil _
    have hi : (T:ℝ) < 2^32 * B * L^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have ub : (T:ℝ) + 1 ≤ 2^33 * B * L^2 := by linarith only [hi,t1]
    have tp : (1:ℝ) ≤ T := by linarith only [lo,t1]
    have lb : log B ≤ L := by
      have le : B ≤ 16 * H * B / δ := by
        rw [mul_div_right_comm]
        exact le_mul_of_one_le_left bp.le z
      unfold L
      linarith [log_le_log bp le]
    have ls : log (16 * H / δ) ≤ L := by
      have le : 16 * H / δ ≤ 16 * H * B / δ :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hB) hd.le
      unfold L
      linarith [log_le_log (by positivity) le]
    have lt : log ((T:ℝ)+1) ≤ 38*L := by
      apply (log_le_log (by positivity) ub).trans
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) bp.ne',log_pow,log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos lp,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have iz : 0 ≤ I := by
      apply log_nonneg
      rw [mul_div_right_comm]
      exact one_le_mul_of_one_le_of_one_le z (one_le_pow₀ (by linarith))
    have iu : I ≤ 153*L := by
      unfold I
      rw [mul_div_right_comm,log_mul (by positivity) (by positivity),log_pow]
      push_cast
      linarith
    refine ⟨by exact_mod_cast tp, by linarith only [ub], ?_⟩
    apply le_trans _ lo
    calc
      _ ≤ 32*(48*(153*L))^2*B := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ B * L^2 by positivity]
  have aggregate (n : ℕ) (A V : Fin 2 → ℕ → ℕ)
      (grow : ∀ i j, j < n → 2 * (A i j : ℝ) ≤ A i (j+1))
      (hvis : ∀ i j, j ≤ n → V i j ≤ A i j) :
      let C := ∑ i, ∑ j ∈ range (n+1), (A i j : ℝ)
      (∑ i, ∑ j ∈ range (n+1), √(V i j : ℝ)) ≤ 4 * √(2 * C) := by
    clear uniform
    intro C
    have step (i : Fin 2) (j : ℕ) (hj : j < n) :
        4 * √(A i j : ℝ) ≤ 3 * √(A i (j+1) : ℝ) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith [grow i j hj, Nat.cast_nonneg (α := ℝ) (A i j)]
    have geometric (i : Fin 2) (k : ℕ) (hk : k ≤ n) :
        (∑ j ∈ range (k+1), √(V i j : ℝ)) ≤ 4 * √(A i k : ℝ) := by
      induction k with
      | zero =>
        rw [sum_range_succ, sum_range_zero, zero_add]
        have hv : (V i 0 : ℝ) ≤ A i 0 := by exact_mod_cast hvis i 0 hk
        linarith [Real.sqrt_le_sqrt hv, Real.sqrt_nonneg (A i 0 : ℝ)]
      | succ k ih =>
        rw [sum_range_succ]
        have hv : (V i (k+1) : ℝ) ≤ A i (k+1) := by exact_mod_cast hvis i (k+1) hk
        linarith [ih (by omega), step i k hk, Real.sqrt_le_sqrt hv]
    have hpos : 0 ≤ C := by unfold C; positivity
    have hlast : (A 0 n : ℝ) + A 1 n ≤ C := by
      unfold C
      rw [Fin.sum_univ_two, sum_range_succ, sum_range_succ]
      have h0 : 0 ≤ ∑ j ∈ range n, (A 0 j : ℝ) := by positivity
      have h1 : 0 ≤ ∑ j ∈ range n, (A 1 j : ℝ) := by positivity
      linarith
    have hroot : √(A 0 n : ℝ) + √(A 1 n : ℝ) ≤ √(2 * C) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * C)]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (A 0 n)),
        Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (A 1 n)),
        sq_nonneg (√(A 0 n : ℝ) - √(A 1 n : ℝ))]
    have bound : (∑ i, ∑ j ∈ range (n+1), √(V i j : ℝ)) ≤ 4 * √(2 * C) := by
      rw [Fin.sum_univ_two]
      linarith [geometric 0 n le_rfl, geometric 1 n le_rfl]
    exact bound
  intro Xplan visible
  obtain ⟨select,rule,_⟩ := uniform
  refine ⟨select,?_⟩
  intro H hH ε δ₀ hε hd₀ hd₁ N nodes up X D _ own obs act par dep hmenu hdep hpar
    hprev hlegal hrec c hc init kernel cost hloss complement name hn leaf₀
    menu base U A K active E tag code epoch size C B r budget branch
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
  have grow (i j) (hj : j+1 < H) : 2 * size i j ≤ size i (j+1) := by
    let l := i == (1:Fin 2)
    let P := ((nodes (j+1)).image (act l)).image (@some (D l))
    let g := fun a => par l (own l a)
    let R := (nodes (j+1+1)).image (act l)
    have two (e) (he : e ∈ P) : 2 ≤ (R.filter (fun a => g a = e)).card := by
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
      refine le_trans (branch l _ hj z hz) (card_le_card ?_)
      intro a ha
      have m := (mem_filter.mp ha).2
      obtain ⟨x,hx,_,eq⟩ := moves _ hj z hz l a m
      refine mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,eq⟩,?_⟩
      unfold g
      rw [m,hrec _ hj _ hz,if_neg (by omega)]
    have pc : P.card = size i j := card_image_of_injective _ (fun _ _ h => Option.some.inj h)
    calc
      _ = ∑ _e ∈ P, (2:ℕ) := by rw [sum_const,smul_eq_mul,pc,mul_comm]
      _ ≤ ∑ e ∈ P, (R.filter fun a => g a = e).card := sum_le_sum two
      _ = (R.filter fun a => g a ∈ P).card := sum_card_fiberwise_eq_card_filter R P g
      _ ≤ _ := card_le_card (filter_subset _ R)
  obtain ⟨t1,te,need⟩ := trial H B δ₀ hH (le_max_left _ _) hd₀ hd₁.le
  refine ⟨grow,t1,te,?_⟩
  intro T tuned hT I L Γ given
  let δ := δ₀
  have hd : 0 < δ := hd₀
  have hd1 : δ < 1 := hd₁
  let m : ℝ := 1
  let κ := if tuned then √(I/L) else 1
  have tpos : 0 < (T : ℝ) := by exact_mod_cast hT
  have hpos : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hL : 1 ≤ L := by
    unfold L
    rw [div_one]
    exact (le_log_iff_exp_le (by positivity)).mpr
      (by linarith only [Real.exp_one_lt_d9,tpos])
  have hLI : L ≤ I := by
    unfold I L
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
  have low : 1 ≤ κ := by unfold κ; split; exact tune; exact le_rfl
  have high : κ ≤ √(I/L) := by unfold κ; split; exact le_rfl; exact tune
  have cp : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have gp : 0 ≤ Γ := by unfold Γ; split <;> positivity
  have gs : Γ ≤ 48 * I := by
    unfold Γ
    split
    · exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨ip.le, by rw [sq]; exact mul_le_mul_of_nonneg_left hLI ip.le⟩) (by norm_num)
    · exact le_rfl
  have hb : 32 * Γ^2 * C / ε^2 ≤ T := by
    rcases given with eq|le
    · have hneed : 32 * (48*I)^2 * B ≤ T := by unfold I; rw [eq]; exact need
      rw [mul_div_assoc]
      refine le_trans ?_ hneed
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ gp gs 2) (by norm_num))
        (le_max_right _ _) (by positivity) (by positivity)
    · exact le
  have inj : ∀ i, Function.Injective (active i) := fun _ _ _ e => e
  obtain ⟨L0,_,_,_,raw⟩ := rule T H hH hT δ m κ hd hd1 le_rfl nodes up X D own obs act par dep
    hmenu hdep hpar hprev hlegal hrec c hc init kernel cost hloss K active complement inj name hn leaf₀
  obtain ⟨_,_,count,_,_,reps⟩ := raw false
  obtain ⟨ix,terminal,play⟩ := reps (fun i => Or.inl ⟨⟨H-1,by change H-1 < H; omega⟩, Nat.sub_add_cancel hH⟩)
    (fun i j miss => (miss j rfl).elim)
  obtain ⟨plans,feasible,privateResponses,data⟩ := play hmI low high
  obtain ⟨n,initN,record,details⟩ := data
  obtain ⟨update,visits,norm,⟨_,gapEq,ok,coef₁,coef,bad,_,joint,reg,_⟩,_⟩ := details
  let project := fun (i : Fin 2) (u : D (i==1) → ℝ) (e : Fin (K i) × E) =>
      (e.2 (i==1)).elim (1:ℝ) u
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
  let k := fun i ω h t => ((range t).image fun s => a i ω s h).card
  let V := fun i ω h => k i ω h T
  let avg := fun i ω => ∑ t : Fin T, (T:ℝ)⁻¹ • q i ω t.val
  let gap := fun ω => sSup ((fun u => J u (avg 1 ω)) '' Q 0) - sInf (J (avg 0 ω) '' Q 1)
  let R := fun i ω (u : Fin (K i) × E → ℝ) =>
    ∑ t ∈ range T, ∑ h, ∑ e, (q i ω t (h,e) - u (h,e))*v false i ω t (h,e)
  let Reg := fun i ω => sSup ((R i ω) '' Q i)
  refine ⟨Ω,w,(fun ω i => V i ω),(fun ω i => Reg i ω),gap,inferInstance,?_⟩
  refine ⟨⟨ix,terminal,plans,feasible,privateResponses,n,initN,record,update,
    Equiv.refl _,fun _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩,
    (fun ω => ω.property.le),norm,?_,?_⟩
  all_goals
    have path (ω : Ω) : (∑ i, ∑ h, √(V i ω h : ℝ)) ≤ 4 * √(2 * C) := by
      let vv := fun i j => if hj : j < H then V i ω ⟨j,hj⟩ else 0
      have g (i j) (hj : j < H-1) : 2 * (size i j : ℝ) ≤ size i (j+1) := by
        exact_mod_cast grow i j (by omega)
      have cap (i j) (hj : j ≤ H-1) : vv i j ≤ size i j := by
        have lt : j < H := by omega
        rw [show vv i j = V i ω ⟨j,lt⟩ from dif_pos lt]
        exact (visits i ω ⟨j,lt⟩).trans (count _ _)
      have agg := aggregate (H-1) size vv g cap
      rw [Nat.sub_add_cancel hH] at agg
      refine le_trans (le_of_eq ?_) agg
      apply sum_congr rfl
      intro i _
      rw [← Fin.sum_univ_eq_sum_range (fun j => √(vv i j : ℝ))]
      apply sum_congr rfl
      intro j _
      have vvj : vv i j.val = V i ω j := dif_pos (show j.val < H from j.isLt)
      rw [vvj]
  · exact path
  · have cΓ : √2*(6*L+7)+L+√(8*I*L)+4*κ*L+14*√2*I/κ+√(I/2) ≤ Γ := by
      have c₁ := coef₁
      have c₂ := coef
      unfold Γ
      split
      · rename_i h
        exact c₂ (if_pos h)
      · rename_i h
        exact c₁ (if_neg h)
    refine le_trans (Finset.sum_le_sum (fun ω _ => ?_)) joint
    by_cases fail : (bad 0 ω || bad 1 ω) = true
    · rw [if_pos fail]
      split
      · exact le_rfl
      · exact ω.property.le
    · rw [if_neg fail]
      refine le_of_eq (if_neg (not_lt.mpr ?_))
      have safe (i : Fin 2) : bad i ω = false := by
        simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at fail
        fin_cases i
        · exact fail.1
        · exact fail.2
      have rate (i) : Reg i ω ≤ Γ * √(T:ℝ) * (∑ h, √(V i ω h:ℝ)) := by
        have coeff := cΓ
        have rate' := reg i ω (safe i) (ok rfl i ω)
        refine rate'.trans ?_
        simp only [Real.sqrt_mul tpos.le,← Finset.mul_sum]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (by positivity)) (by positivity)
      apply le_of_mul_le_mul_left _ tpos
      rw [show (T:ℝ) * gap ω = _ from gapEq ω]
      refine le_trans (sum_le_sum fun i _ => rate i) ?_
      rw [← Finset.mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left (path ω) (by positivity)) ?_
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      have e := (div_le_iff₀ (by positivity : 0 < ε^2)).mp hb
      simp only [mul_pow,Real.sq_sqrt tpos.le, Real.sq_sqrt (by positivity : 0 ≤ 2*C)]
      linarith only [mul_le_mul_of_nonneg_left e tpos.le]

end AdaptiveFTRL.Foundations.BranchGame
