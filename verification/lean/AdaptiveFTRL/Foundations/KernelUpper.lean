import Mathlib

namespace AdaptiveFTRL.Foundations.KernelUpper
set_option autoImplicit false
set_option maxHeartbeats 96000000
set_option maxRecDepth 44000
open Finset MeasureTheory Real Filter Topology
open scoped Classical Real

/- The depth and total-budget upper bounds for the same learner class
   used in the lower experiment. The only premise is the full statement of
   UniformPlay.lean. We derive the recurrence in each public application.
   Feasibility places the policy and recommendation before the choice of
   the chance kernel. This order of quantifiers follows from the sparse
   response equations on every supported private history. -/
theorem result (uniform : ∀ {Names : Type}, let Xplan := Names → ℝ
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
    1-δ ≤ ∑ ω, if ∀ i, fullReg i ω ≤ Γ * har * maxReg i then w ω else 0))
    (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ < 1) (hH : 0 < H) :
    let feasible := fun T : ℕ =>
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
      ∃ (S : Type) (_ms : MeasurableSpace S) (μ : Measure S)
        (q : ∀ i, S → ℕ → Past → D i → ℝ) (out : ∀ i, S → Tape → D i → ℝ),
        IsProbabilityMeasure μ ∧
        (∀ i s t, t < T → ∀ σ, q i s t σ ∈ U i) ∧
        (∀ i s x, out i s x ∈ U i) ∧
        ∀ c, valid c →
          let wt := fun s (x : Tape) => ∏ t : Fin T,
            prob c (q false s t.val (past t.val x)) (q true s t.val (past t.val x)) (x t)
          let risk := fun s => ∑ x, if ε < gap c (out false s x) (out true s x) then wt s x else 0
          Integrable risk μ ∧ (∫ s, risk s ∂μ) ≤ δ
    ∀ (T : ℕ) (_hT : 0 < T) (κ : ℝ)
      (total : Bool) (u : Bool → Fin H → ℕ) (E₀ : Bool → ℕ),
    let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
    let L := log (4+2*(T:ℝ))
    let Γ := if κ = 1 then 48 * I else 48 * √(I * L)
    let score := fun x : Bool × Fin H => (u x.1 x.2 - 1) * (H - x.2.val)^2
    let Φ : ℝ := ↑(univ.sup score : ℕ)
    let D₀ := ∑ i, (E₀ i:ℝ) * (min (E₀ i) H : ℕ)
    let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
    let factor := if total then 4 * D₀ else 8 * har^2 * Φ
    (κ = 1 ∨ κ = √(I/L)) →
    (∀ W, allowed W →
      (if total then ∀ i, (∑ j, W i j) ≤ H + E₀ i else ∀ i j, W i j ≤ u i j)) →
    Γ^2 * factor / ε^2 ≤ T → feasible T := by
  have strengthen {Names : Type}
      (uniform : let Xplan := Names → ℝ
      let visible := fun (B : Set (Option Names × Finset Names)) =>
        {x : Xplan | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2,x e) = b.1.elim (1:ℝ) x}
      ∃ select : Set (Option Names × Finset Names) → (Xplan → ℝ) → Xplan,
      (∀ {N : Type} (T H : ℕ) (hH : 0 < H) (hT : 0 < T) (δ m κ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (hm : 1 ≤ m) (nodes : ℕ → Finset N) (up : N → N)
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
          (∑ ω, if ε < gap ω then w ω else 0) ≤ δ))))) ∧
      (∀ (T H : ℕ) (hH : 0 < H) (hT : 0 < T)
        (δ κ : ℝ) (hd : 0 < δ) (hd1 : δ < 1)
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
        (hH : 1 ≤ H) (hE : 1 ≤ max (E₀ 0) (E₀ 1)) (he : 0 < ε)
        (hed : ε < min (max (E₀ 0:ℝ) (E₀ 1:ℝ)) H / 2)
        (hd : 0 < δ) (hd1 : δ < 1),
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
      (∀ (T H : ℕ) (hH : 0 < H) (hT : 0 < T)
        (δ κ : ℝ) (hd : 0 < δ) (hd1 : δ < 1)
        (a₀ : Fin 2 → Fin H → ℕ) (ha₀ : ∀ i j, 1 ≤ a₀ i j),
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
      (∀ {N : Type} (T H : ℕ) (hH : 0 < H) (hT : 0 < T) (δ m κ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (hm : 1 ≤ m) (nodes : ℕ → Finset N) (up : N → N)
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
          (∑ ω, if ε < gap ω then w ω else 0) ≤ δ))))) ∧
      (∀ (T H : ℕ) (hH : 0 < H) (hT : 0 < T)
        (δ κ : ℝ) (hd : 0 < δ) (hd1 : δ < 1)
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
      (∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + inc i ω t e) ∧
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
        (hH : 1 ≤ H) (hE : 1 ≤ max (E₀ 0) (E₀ 1)) (he : 0 < ε)
        (hed : ε < min (max (E₀ 0:ℝ) (E₀ 1:ℝ)) H / 2)
        (hd : 0 < δ) (hd1 : δ < 1),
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
      (∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + inc i ω t e) ∧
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
      (∀ (T H : ℕ) (hH : 0 < H) (hT : 0 < T)
        (δ κ : ℝ) (hd : 0 < δ) (hd1 : δ < 1)
        (a₀ : Fin 2 → Fin H → ℕ) (ha₀ : ∀ i j, 1 ≤ a₀ i j),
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
      (∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + inc i ω t e) ∧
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
    intro Xplan visible
    obtain ⟨select,rule,_⟩ := uniform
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
      refine ⟨record,details.1.1,?_⟩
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
      refine ⟨record,details.1.1,?_⟩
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
      refine ⟨record,details.1.1,?_⟩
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
  have law (H : ℕ) (hH : 0 < H) {N : Type} (nodes : ℕ → Finset N) (up : N → N)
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
          (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1) :
      let menu := fun i x => univ.filter (fun e => own i e = x)
      let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
      let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                             ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
      let χ : ℕ → N → ℝ := Nat.rec (motive := fun _ => N → ℝ) c
        (fun _ prev z => prev (up z) * c z)
      (∀ z, 0 ≤ χ H z) ∧ ∀ x ∈ U false, ∀ y ∈ U true,
        ∑ z : ↥(nodes H), χ H z.val * x (act false z.val) * y (act true z.val) = 1 := by
    intro menu base U χ
    clear hmenu hdep hpar
    have cn (t z) : 0 ≤ χ t z := by
      induction t generalizing z with
      | zero => exact hc z
      | succ t ih => exact mul_nonneg (ih (up z)) (hc z)
    refine ⟨cn H,?_⟩
    intro x hx y hy
    let mass := fun (t : ℕ) (z : N) =>
      if t = 0 then χ t z else χ t z * x (act false z) * y (act true z)
    have mem (i u e) : e ∈ menu i u ↔ own i e = u := by simp [menu]
    have next (t : ℕ) (ht : t < H) (u) (hu : u ∈ nodes t) :
        ∑ z ∈ nodes (t+1) with up z = u, mass (t+1) z = mass t u := by
      let B := (nodes (t+1)).filter fun z => up z = u
      have memA (i) (z) (hz : z ∈ B) : act i z ∈ menu i (obs i u) := by
        obtain ⟨hz',eq⟩ := mem_filter.mp hz
        exact (mem i _ _).mpr ((hlegal t ht _ hz' i).trans (congrArg (obs i) eq))
      let S := (menu false (obs false u)) ×ˢ (menu true (obs true u))
      let pair := fun z => (act false z,act true z)
      have projects (z) (hz : z ∈ B) : pair z ∈ S :=
        mem_product.mpr ⟨memA false z hz,memA true z hz⟩
      let f := fun p : D false × D true => χ t u * x p.1 * y p.2
      have group (p) (hp : p ∈ S) : (∑ z ∈ B with pair z = p, mass (t+1) z) = f p := by
        obtain ⟨a,b⟩ := p
        obtain ⟨ha,hb⟩ := mem_product.mp hp
        have cp : (∑ z ∈ B with pair z = (a,b), c z) = 1 := by
          simpa only [B,pair,filter_filter,Prod.mk.injEq] using
            kernel t ht u hu a b ((mem false _ _).mp ha) ((mem true _ _).mp hb)
        calc
          _ = f (a,b) * ∑ z ∈ B with pair z = (a,b), c z := by
            rw [mul_sum]
            apply sum_congr rfl
            intro z hz
            have uz := (mem_filter.mp (mem_filter.mp hz).1).2
            obtain ⟨az,bz⟩ := Prod.mk.inj (mem_filter.mp hz).2
            change χ t (up z) * c z * x (act false z) * y (act true z) = χ t u * x a * y b * c z
            rw [uz,az,bz]
            ring
          _ = f (a,b) := by rw [cp,mul_one]
      rw [← sum_fiberwise_of_maps_to projects]
      refine (sum_congr rfl group).trans ?_
      unfold S
      rw [sum_product]
      simp only [← mul_sum,hy.2,← sum_mul,hx.2]
      unfold base
      rw [hrec t ht u hu false,hrec t ht u hu true]
      by_cases h : t = 0 <;> simp [h,mass]
    have norm (t : ℕ) (ht : t ≤ H) : ∑ z ∈ nodes t, mass t z = 1 := by
      induction t with
      | zero => exact init
      | succ t ih =>
        rw [← sum_fiberwise_of_maps_to (hprev t ht)]
        exact (sum_congr rfl (next t ht)).trans (ih (by omega))
    have asLeaves (f : N → ℝ) :
        ∑ y : ↥(nodes H), f y.val = ∑ n ∈ nodes H, f n :=
      (sum_subtype (nodes H) (fun _ => Iff.rfl) f).symm
    simpa only [mass, if_neg hH.ne'] using (asLeaves (mass H)).trans (norm H le_rfl)
  have bridge {C Z Names : Type} [Nonempty C] [Fintype Z] (leaf₀ : Z)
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
  intro feasible T hT κ total u E₀ I L Γ score Φ D₀ har factor mode cap budget
  obtain ⟨sel,_,upper,_⟩ := strengthen (Names := ℕ × ℕ) (uniform (Names := ℕ × ℕ))
  let u' := fun i : Fin 2 => u (i==1)
  let E' := fun i : Fin 2 => E₀ (i==1)
  let sc := fun x : Fin 2 × Fin H => (u' x.1 x.2 - 1) * (H - x.2.val)^2
  let Φ' : ℝ := ↑(univ.sup sc : ℕ)
  let D' := ∑ i, (E' i : ℝ) * (min (E' i) H : ℕ)
  have esc : Φ' ≤ Φ := by
    apply Nat.cast_le.mpr
    apply Finset.sup_le
    intro x _
    exact Finset.le_sup (f:=score) (mem_univ ((x.1==1),x.2))
  have ed : D' = D₀ := by
    unfold D' D₀
    rw [Fin.sum_univ_two,Fintype.sum_bool]
    exact add_comm _ _
  have md : κ = 1 ∨ κ = √(I / log (4+2*(T:ℝ)/(1:ℝ))) := by simpa [L] using mode
  have bound : (if κ = 1 then 48 * I else 48 * √(I * log (4+2*(T:ℝ)/(1:ℝ))))^2 *
      (if total then 4 * D' else 8 * har^2 * Φ') / ε^2 ≤ T := by
    rw [div_one,ed]
    apply le_trans _ budget
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold factor
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left esc (by positivity)
  obtain ⟨K,active,_,_,branch⟩ := upper T H hH hT δ κ hδ hd1 total u' E' md
  intro N nodes up X D ft own obs act par dep hmenu hdep hpar hprev hlegal hrec cost hloss
    complement name hinj leaf₀ _ menu base U A mark sizes valid hasKernel Z Tape Past past
    χ prob reward pay gap
  let C := {c : N → ℝ // valid c}
  let c₀ : C := ⟨hasKernel.choose,hasKernel.choose_spec⟩
  let _ : Nonempty C := ⟨c₀⟩
  have supplied (c : C) := branch nodes up X D own obs act par dep hmenu hdep hpar hprev
    hlegal hrec c.val c.property.1 c.property.2.1 c.property.2.2 cost hloss complement name hinj leaf₀
  obtain ⟨lab,labDef,labMass,_,_⟩ := supplied c₀
  let key := fun i e => if pool then lab i e else some e
  let code := fun i e => mark i (key i e)
  let W := fun (i : Bool) (t : Fin H) => ((A i t.val).image (code i)).card
  have ok := cap W (sizes lab labDef labMass)
  have ok' : (if total then ∀ i : Fin 2, (∑ j, W (i==1) j) ≤ H + E' i
        else ∀ i : Fin 2, ∀ j, W (i==1) j ≤ u' i j) := by
    by_cases h : total = true
    · rw [if_pos h] at ok ⊢
      exact fun i => ok (i==1)
    · rw [if_neg h] at ok ⊢
      exact fun i => ok (i==1)
  let path := fun i h (y : Z) => (up^[H-((active i h).val+1)]) y.val
  let pick := fun i h y => code (i==1) (act (i==1) (path i h y))
  let loss := fun i h y => cost (i==1) (path i h y)
  let menus := fun i (y : Z) => {x | ∃ j : Fin H,
    x = own i (act i ((up^[H-(j.val+1)]) y.val))}
  have mass (c : C) := law H hH nodes up X D own obs act par dep hmenu hdep hpar hprev hlegal
    hrec c.val c.property.1 c.property.2.1 c.property.2.2
  have nn (c : C) (x) (hx : x ∈ U false) (y) (hy : y ∈ U true) (z : Z) : 0 ≤ prob c.val x y z :=
    mul_nonneg (mul_nonneg ((mass c).1 z.val) (hx.1 _)) (hy.1 _)
  let assemble := bridge (C:=C) leaf₀ T D X own par dep hpar name sel K I 1 κ menus pick loss U
    (fun c => prob c.val) (fun c => gap c.val) ε δ nn (fun c => (mass c).2)
  let outerwt := fun (c : C) (q : ∀ i, ℕ → Past → D i → ℝ) (x : Tape) => ∏ t : Fin T,
    prob c.val (q false t.val (past t.val x)) (q true t.val (past t.val x)) (x t)
  have policy : ∃ (q : ∀ i, ℕ → Past → D i → ℝ) (out : ∀ i, Tape → D i → ℝ),
      (∀ i t, t < T → ∀ σ, q i t σ ∈ U i) ∧ (∀ i x, out i x ∈ U i) ∧
      ∀ c : C, (∑ x : Tape, if ε < gap c.val (out false x) (out true x) then outerwt c q x else 0) ≤ δ := by
    apply assemble
    intro c
    obtain ⟨other,otherDef,_,_,runs⟩ := supplied c
    have same : other = lab := by
      funext i e
      have ind (n) : ∀ d, dep i (own i d) < n → other i d = lab i d := by
        induction n with
        | zero => intro d hd; exact False.elim (Nat.not_lt_zero _ hd)
        | succ n ih =>
          intro d hd
          rw [otherDef i d, labDef i d]
          split
          · rfl
          · cases h : par i (own i d) with
            | none => rfl
            | some p => exact ih p ((hpar i _ _ h).trans_le (Nat.le_of_lt_succ hd))
      exact ind _ _ (Nat.lt_succ_self _)
    subst other
    obtain ⟨ix,terminalMass,plans,feas,_,n,start,update,step,_,avg,_,guarantee⟩ := runs pool ok'
    refine ⟨plans,fun i t ht => feas i t ht.le,?_⟩
    let proj := fun (i : Fin 2) (u : D (i==1) → ℝ) (e : Fin (K i) × (∀ b, Option (D b))) =>
      (e.2 (i==1)).elim (1:ℝ) u
    let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else leaf₀
    let P := fun t (σ : Past) (y : Z) =>
      χ c.val H y.val * (ix 0 y).elim (1:ℝ) (proj 0 (plans false t σ)) *
        (ix 1 y).elim (1:ℝ) (proj 1 (plans true t σ))
    let wt := fun x : Tape => ∏ t ∈ range T, P t (past t x) (draw t x)
    have weights : wt = outerwt c plans := by
      funext x
      unfold wt outerwt
      rw [Finset.prod_range]
      apply prod_congr rfl
      intro t _
      have d : draw t.val x = x t := dif_pos t.isLt
      rw [d]
      unfold P
      have row : (ix 0 (x t)).elim (1:ℝ) (proj 0 (plans false t.val (past t.val x))) =
          plans false t.val (past t.val x) (act false (x t).val) :=
        terminalMass 0 _ (feas false _ t.isLt.le _) _
      have col : (ix 1 (x t)).elim (1:ℝ) (proj 1 (plans true t.val (past t.val x))) =
          plans true t.val (past t.val x) (act true (x t).val) :=
        terminalMass 1 _ (feas true _ t.isLt.le _) _
      rw [row,col]
    change (∀ x, 0 < outerwt c plans x → _) ∧ (∀ i x, 0 < outerwt c plans x → _) ∧
      (∑ ω : {x : Tape // 0 < outerwt c plans x},
        if ε < gap c.val (∑ t : Fin T, (T:ℝ)⁻¹ • plans false t.val (past t.val ω.val))
                      (∑ t : Fin T, (T:ℝ)⁻¹ • plans true t.val (past t.val ω.val))
        then outerwt c plans ω.val else 0) ≤ δ
    rw [← weights]
    refine ⟨?_,fun i x hx => avg i ⟨x,hx⟩,guarantee ε he bound⟩
    intro x hx i
    let ω : {x : Tape // 0 < wt x} := ⟨x,hx⟩
    exact ⟨n i ω,start i ω,step i ω,fun t ht =>
      ⟨(update i ω t ht).1,(update i ω t ht).2.1⟩⟩
  obtain ⟨q,out,feas,okOut,success⟩ := policy
  refine ⟨Unit,inferInstance,Measure.dirac (),fun i _ => q i,fun i _ => out i,
    inferInstance,fun i _ => feas i,fun i _ => okOut i,?_⟩
  intro c hc wt risk
  have eq : risk = fun _ => ∑ x : Tape, if ε < gap c (out false x) (out true x)
      then outerwt ⟨c,hc⟩ q x else 0 := rfl
  rw [eq]
  refine ⟨integrable_const _,?_⟩
  rw [integral_const,probReal_univ,one_smul]
  exact success ⟨c,hc⟩

end AdaptiveFTRL.Foundations.KernelUpper
