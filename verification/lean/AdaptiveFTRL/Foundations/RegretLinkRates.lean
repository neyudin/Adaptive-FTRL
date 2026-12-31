import Mathlib

namespace AdaptiveFTRL.Foundations.RegretLinkRates
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 28000
open Finset Real Filter Topology MeasureTheory
open scoped Classical

/- Corollary 17 for one common pair of public depth profiles.
   A single selection rule gives simultaneous upper guarantees for all
   horizons and episode budgets. For each player attaining a positive
   value of maxReg, the same suffix minima determine a lower game with
   exactly these ordinary and pooled counts. Its strict tail threshold
   is the maximum in the paper. We show that this threshold is at least
   maxReg / 32 throughout the stated confidence range.

   The upper and lower experiments retain their respective tree and seed
   representations. The premises are the complete statements of UniformPlay
   and RegretLink, with explicit universal binding for the second. -/
theorem result {Names : Type} (uniform : let Xplan := Names → ℝ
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
    (hard : ∀ (H T : ℕ) (_hT : 0 < T)
    (a : Fin 2 → ℕ → ℕ) (_root : ∀ i, a i 0 = 1)
    (_mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (i : Fin 2) (δ : ℝ) (_hδ : 0 < δ) (_hδ' : δ ≤ 1/8),
    let eligible := (Icc 1 H).filter (fun h => 2 ≤ a i h)
    let score := fun h => (1/32:ℝ) * ((H-h+1 : ℕ):ℝ) *
      min (T:ℝ) (√(((a i h:ℝ)-1)*T*log (1/δ)))
    eligible.Nonempty →
    ∃ h : ℕ, ∃ hk : 2 ≤ a i h, h ∈ eligible ∧ (∀ r ∈ eligible, score r ≤ score h) ∧
    let parent := fun (i : Fin 2) (t j : ℕ) => if j < a i t then j else 0
    let menu := fun i t u => (range (a i (t+1))).filter fun j => parent i t j = u
    let legal := fun i (z : ℕ → ℕ) => z 0 = 0 ∧ ∀ t < H, z (t+1) ∈ menu i t (z t)
    let tape := fun i j t => if j < a i t then j else 0
    let last := fun i (z : ℕ → ℕ) (h : ℕ) =>
      Nat.rec (motive := fun _ => Option (ℕ × ℕ)) none
        (fun t prev => if 2 ≤ (menu i t (z t)).card then some (t+1, z (t+1)) else prev) h
    let prefixOf := fun (z : ℕ → ℕ) (h : ℕ) => fun j : Fin (h+1) => z j.val
    let k : ℕ := a i h
    let d : ℝ := ↑(H-h+1:ℕ)
    let ε := d/32 * min 1 (√(((k:ℝ)-1)*log (1/δ)/T))
    let mean := fun (j : Fin k) (r : ℕ) => if r = j.val then 1/2 + 4*ε/d else 1/2
    let U := fun (g : ℕ → ℝ) r => ∑ _s ∈ Icc h H, if i = 0 then g r else 1-g r
    let gain := fun j (p : ℕ → ℝ) r =>
      let avg := ∑ b ∈ range k, p b * U j b
      if i = 0 then U j r - avg else avg - U j r
    let pay := fun (b : Bool) (s : ℕ) =>
      if h ≤ s ∧ s ≤ H then (if i = 0 then b else !b) else false
    let reward := fun b => ∑ s ∈ Icc 1 H, if pay b s then (1:ℝ) else 0
    let Path := Fin 2 → ℕ → ℕ
    let Record := List (Path × (ℕ → Bool))
    let Q := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
      (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
      ∀ t < H, ∀ r < a l t, ∑ u ∈ menu l t r, x (t+1) u = x t r}

    let J := fun (g : ℕ → ℝ) (x y : ℕ → ℕ → ℝ) =>
      ∑ r ∈ range (a 0 H), ∑ s ∈ range (a 1 H),
        let w := g (parent i h (if i = 0 then r else s))
        x H r * y H s * (w * reward true + (1-w) * reward false)
    let avg := fun (X : Fin T → ℕ → ℕ → ℝ) (t r : ℕ) => (∑ j, X j t r) / (T:ℝ)
    let gap := fun g x y => sSup ((fun v => J g v y) '' Q 0) - sInf (J g x '' Q 1)
    let change := fun g x y z =>
      if i = 0 then J g z y - J g x y else J g x y - J g x z
    let regret := fun g (X Y : Fin T → ℕ → ℕ → ℝ) =>
      sSup ((fun z => ∑ t, change g (X t) (Y t) z) '' Q i)
    let view := fun b (t : ℕ) (u : ℕ) => if u ≤ t then pay b u else false
    let rule := fun (Seed : Type) => Seed → Record → Fin 2 → ℕ → ℕ → Finset ℕ → (ℕ → Bool) → ℕ
    let rollout := fun (Seed : Type) (pick : rule Seed) (s : Seed) (R : Record) b l (t : ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun j r => pick s R l j r (menu l j r) (view b j)) t
    let Trace := List (Finset ℕ × ℕ × Bool)
    let visible := fun (l : Fin 2) (t : ℕ) (r : ℕ) (v : ℕ → Bool) =>
      (List.range t).map fun j => (menu l j (parent l j r), parent l (j+1) r,
        if l = 0 then v (j+1) else !(v (j+1)))
    let past := fun (l : Fin 2) (R : Record) =>
      R.map (fun e => visible l H (e.1 l H) e.2)
    let own := fun (l : Fin 2) (t r : ℕ) =>
      (List.range t).map fun j => (menu l j (parent l j r), parent l (j+1) r)
    let action := fun (Seed : Type) =>
      Seed → Fin 2 → List Trace → Trace → Finset ℕ → (ℕ → ℝ) → ℕ
    let response := fun (Seed : Type) =>
      Seed → Fin 2 → List Trace → List (Finset ℕ × ℕ) → Finset ℕ → ℕ → ℝ
    let restrict := fun (Seed : Type) (f : action Seed) (q : response Seed) =>
      fun (s : Seed) (R : Record) (l : Fin 2) (t r : ℕ) (m : Finset ℕ) (v : ℕ → Bool) =>
        f s l (past l R) (visible l t r v) m (q s l (past l R) (own l t r) m)
    let localProb := fun (Seed : Type) (q : response Seed) (s : Seed) (R : Record)
        (l : Fin 2) (t r : ℕ) => q s l (past l R) (own l t r) (menu l t r)
    let realize := fun (Seed : Type) (q : response Seed) (s : Seed) (R : Record) (l : Fin 2) =>
      Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 1)
        (fun t w j => w (parent l t j) * localProb Seed q s R l t (parent l t j) j)
    (∀ i t, t < H → ∀ u < a i t,
       (menu i t u).card = if u = 0 then 1 + (a i (t+1) - a i t) else 1) ∧
    (∀ i j, legal i (tape i j)) ∧
    (∀ i h, h ≤ H → ∀ j < a i h, tape i j h = j) ∧
    (∀ i h, h ≤ H → ∀ z, legal i z →
        z h < a i h ∧ prefixOf z h = prefixOf (tape i (z h)) h ∧
          last i z h = last i (tape i (z h)) h) ∧
    (∀ i h, h ≤ H →
       ((range (a i h)).image (fun j => prefixOf (tape i j) h)).card = a i h ∧
       ((range (a i h)).image (fun j => last i (tape i j) h)).card = a i h) ∧
    (∀ g r, U g r = g r * reward true + (1 - g r) * reward false) ∧
    (∀ j r, mean j r ∈ Set.Icc (0:ℝ) (3/4)) ∧
    (∀ l z, legal l z → ∀ t ≤ H, ∀ v, visible l t (z t) v =
      (List.range t).map (fun j => (menu l j (z j), z (j+1),
        if l = 0 then v (j+1) else !(v (j+1))))) ∧
    (∀ (g : ℕ → ℝ) (X Y : Fin T → ℕ → ℕ → ℝ),
      (∀ t, X t ∈ Q 0) → (∀ t, Y t ∈ Q 1) →
      let prefixGain := fun r => ∑ t, gain g ((if i = 0 then X t else Y t) h) r
      IsGreatest ((fun z => ∑ t, change g (X t) (Y t) z) '' Q i) (regret g X Y) ∧
      IsGreatest (prefixGain '' (range k : Set ℕ)) (regret g X Y) ∧
      avg X ∈ Q 0 ∧ avg Y ∈ Q 1 ∧ regret g X Y = (T:ℝ) * gap g (avg X) (avg Y)) ∧
    let Ω := Fin T → Bool
    let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
    let cyl := fun (t : ℕ) (ω : Ω) => {v : Ω | ∀ q < t, bit q v = bit q ω}
    ∀ (Seed : Type) [sm : MeasurableSpace Seed] (ν : Measure Seed)
      (f : action Seed) (q : response Seed),
      let move := rollout Seed (restrict Seed f q)
      let out := realize Seed q
      IsProbabilityMeasure ν →
      (∀ s l D C (m : Finset ℕ) v, m.Nonempty → f s l D C m v ∈ m) →
      (∀ s l D C (m : Finset ℕ), m.Nonempty →
        (∀ j ∈ m, 0 ≤ q s l D C m j) ∧ (∑ j ∈ m, q s l D C m j) = 1) →
      let hist := fun s ω t => Nat.rec (motive := fun _ => Record) []
        (fun n R => R ++ [(move s R (bit n ω), pay (bit n ω))]) t
      let arm := fun s t ω =>
        let r := move s (hist s ω t) false i h
        if hr : r < k then (⟨r, hr⟩ : Fin k) else ⟨0,lt_of_lt_of_le (by decide : 0 < 2) hk⟩
      let played := fun s ω l (t : Fin T) => out s (hist s ω t.val) l
      (∀ t ω, Measurable (fun s => arm s t ω)) →
      (∀ (t : Fin T) ω r, Measurable (fun s => played s ω i t h r)) →
      ∀ μ : Fin k → Measure (Seed × Ω),
        (∀ j, IsProbabilityMeasure (μ j)) →
        (∀ j (A : Set Seed), MeasurableSet A → (μ j).real (A ×ˢ Set.univ) = ν.real A) →
        (∀ j t, t < T → ∀ (ω : Ω) (A : Set Seed), MeasurableSet A → ∀ r,
          (∀ s ∈ A, ∀ v ∈ cyl t ω, move s (hist s v t) (bit t v) i h = r) →
          (μ j).real (A ×ˢ cyl (t+1) ω) =
            (μ j).real (A ×ˢ cyl t ω) * (if bit t ω then mean j r else 1-mean j r)) →
        ∃ j, δ < (μ j).real {x : Seed × Ω |
          score h < regret (mean j) (played x.1 x.2 0) (played x.1 x.2 1)}) : let Xplan := Names → ℝ
    let visible := fun (B : Set (Option Names × Finset Names)) =>
      {x : Xplan | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2,x e) = b.1.elim (1:ℝ) x}
    ∃ select : Set (Option Names × Finset Names) → (Xplan → ℝ) → Xplan,
    ∀ (T H : ℕ) (hH : 0 < H) (hT : 0 < T)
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
    (∃ (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H),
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
    1-δ ≤ ∑ ω, if ∀ i, fullReg i ω ≤ Γ * har * maxReg i then w ω else 0) ∧
    let a := fun i (t : ℕ) =>
      if ht : 1 ≤ t ∧ t ≤ H then u i ⟨t-1,by omega⟩ else 1
    (∀ i, a i 0 = 1) ∧
    (∀ i t, t < H → a i t ≤ a i (t+1)) ∧
    (∀ i (j : Fin H), a i (j.val+1) = u i j) ∧
    (δ ≤ 1/8 → ∀ i, 0 < maxReg i →
    let cuts := (Icc 1 H).filter (fun h => 2 ≤ a i h)
    let tail := fun h => (1/32:ℝ) * ((H-h+1 : ℕ):ℝ) *
      min (T:ℝ) (√(((a i h:ℝ)-1)*T*log (1/δ)))
    cuts.Nonempty ∧
    ∃ h : ℕ, ∃ hk : 2 ≤ a i h, h ∈ cuts ∧ (∀ r ∈ cuts, tail r ≤ tail h) ∧
    maxReg i / 32 ≤ tail h ∧
    let parent := fun (i : Fin 2) (t j : ℕ) => if j < a i t then j else 0
    let menu := fun i t u => (range (a i (t+1))).filter fun j => parent i t j = u
    let legal := fun i (z : ℕ → ℕ) => z 0 = 0 ∧ ∀ t < H, z (t+1) ∈ menu i t (z t)
    let tape := fun i j t => if j < a i t then j else 0
    let last := fun i (z : ℕ → ℕ) (h : ℕ) =>
      Nat.rec (motive := fun _ => Option (ℕ × ℕ)) none
        (fun t prev => if 2 ≤ (menu i t (z t)).card then some (t+1, z (t+1)) else prev) h
    let prefixOf := fun (z : ℕ → ℕ) (h : ℕ) => fun j : Fin (h+1) => z j.val
    let k : ℕ := a i h
    let d : ℝ := ↑(H-h+1:ℕ)
    let ε := d/32 * min 1 (√(((k:ℝ)-1)*log (1/δ)/T))
    let mean := fun (j : Fin k) (r : ℕ) => if r = j.val then 1/2 + 4*ε/d else 1/2
    let U := fun (g : ℕ → ℝ) r => ∑ _s ∈ Icc h H, if i = 0 then g r else 1-g r
    let gain := fun j (p : ℕ → ℝ) r =>
      let avg := ∑ b ∈ range k, p b * U j b
      if i = 0 then U j r - avg else avg - U j r
    let pay := fun (b : Bool) (s : ℕ) =>
      if h ≤ s ∧ s ≤ H then (if i = 0 then b else !b) else false
    let reward := fun b => ∑ s ∈ Icc 1 H, if pay b s then (1:ℝ) else 0
    let Path := Fin 2 → ℕ → ℕ
    let Record := List (Path × (ℕ → Bool))
    let Q := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
      (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
      ∀ t < H, ∀ r < a l t, ∑ u ∈ menu l t r, x (t+1) u = x t r}

    let J := fun (g : ℕ → ℝ) (x y : ℕ → ℕ → ℝ) =>
      ∑ r ∈ range (a 0 H), ∑ s ∈ range (a 1 H),
        let w := g (parent i h (if i = 0 then r else s))
        x H r * y H s * (w * reward true + (1-w) * reward false)
    let avg := fun (X : Fin T → ℕ → ℕ → ℝ) (t r : ℕ) => (∑ j, X j t r) / (T:ℝ)
    let gap := fun g x y => sSup ((fun v => J g v y) '' Q 0) - sInf (J g x '' Q 1)
    let change := fun g x y z =>
      if i = 0 then J g z y - J g x y else J g x y - J g x z
    let regret := fun g (X Y : Fin T → ℕ → ℕ → ℝ) =>
      sSup ((fun z => ∑ t, change g (X t) (Y t) z) '' Q i)
    let view := fun b (t : ℕ) (u : ℕ) => if u ≤ t then pay b u else false
    let rule := fun (Seed : Type) => Seed → Record → Fin 2 → ℕ → ℕ → Finset ℕ → (ℕ → Bool) → ℕ
    let rollout := fun (Seed : Type) (pick : rule Seed) (s : Seed) (R : Record) b l (t : ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun j r => pick s R l j r (menu l j r) (view b j)) t
    let Trace := List (Finset ℕ × ℕ × Bool)
    let visible := fun (l : Fin 2) (t : ℕ) (r : ℕ) (v : ℕ → Bool) =>
      (List.range t).map fun j => (menu l j (parent l j r), parent l (j+1) r,
        if l = 0 then v (j+1) else !(v (j+1)))
    let past := fun (l : Fin 2) (R : Record) =>
      R.map (fun e => visible l H (e.1 l H) e.2)
    let own := fun (l : Fin 2) (t r : ℕ) =>
      (List.range t).map fun j => (menu l j (parent l j r), parent l (j+1) r)
    let action := fun (Seed : Type) =>
      Seed → Fin 2 → List Trace → Trace → Finset ℕ → (ℕ → ℝ) → ℕ
    let response := fun (Seed : Type) =>
      Seed → Fin 2 → List Trace → List (Finset ℕ × ℕ) → Finset ℕ → ℕ → ℝ
    let restrict := fun (Seed : Type) (f : action Seed) (q : response Seed) =>
      fun (s : Seed) (R : Record) (l : Fin 2) (t r : ℕ) (m : Finset ℕ) (v : ℕ → Bool) =>
        f s l (past l R) (visible l t r v) m (q s l (past l R) (own l t r) m)
    let localProb := fun (Seed : Type) (q : response Seed) (s : Seed) (R : Record)
        (l : Fin 2) (t r : ℕ) => q s l (past l R) (own l t r) (menu l t r)
    let realize := fun (Seed : Type) (q : response Seed) (s : Seed) (R : Record) (l : Fin 2) =>
      Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 1)
        (fun t w j => w (parent l t j) * localProb Seed q s R l t (parent l t j) j)
    (∀ i t, t < H → ∀ u < a i t,
       (menu i t u).card = if u = 0 then 1 + (a i (t+1) - a i t) else 1) ∧
    (∀ i j, legal i (tape i j)) ∧
    (∀ i h, h ≤ H → ∀ j < a i h, tape i j h = j) ∧
    (∀ i h, h ≤ H → ∀ z, legal i z →
        z h < a i h ∧ prefixOf z h = prefixOf (tape i (z h)) h ∧
          last i z h = last i (tape i (z h)) h) ∧
    (∀ i h, h ≤ H →
       ((range (a i h)).image (fun j => prefixOf (tape i j) h)).card = a i h ∧
       ((range (a i h)).image (fun j => last i (tape i j) h)).card = a i h) ∧
    (∀ g r, U g r = g r * reward true + (1 - g r) * reward false) ∧
    (∀ j r, mean j r ∈ Set.Icc (0:ℝ) (3/4)) ∧
    (∀ l z, legal l z → ∀ t ≤ H, ∀ v, visible l t (z t) v =
      (List.range t).map (fun j => (menu l j (z j), z (j+1),
        if l = 0 then v (j+1) else !(v (j+1))))) ∧
    (∀ (g : ℕ → ℝ) (X Y : Fin T → ℕ → ℕ → ℝ),
      (∀ t, X t ∈ Q 0) → (∀ t, Y t ∈ Q 1) →
      let prefixGain := fun r => ∑ t, gain g ((if i = 0 then X t else Y t) h) r
      IsGreatest ((fun z => ∑ t, change g (X t) (Y t) z) '' Q i) (regret g X Y) ∧
      IsGreatest (prefixGain '' (range k : Set ℕ)) (regret g X Y) ∧
      avg X ∈ Q 0 ∧ avg Y ∈ Q 1 ∧ regret g X Y = (T:ℝ) * gap g (avg X) (avg Y)) ∧
    let Ω := Fin T → Bool
    let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
    let cyl := fun (t : ℕ) (ω : Ω) => {v : Ω | ∀ q < t, bit q v = bit q ω}
    ∀ (Seed : Type) [sm : MeasurableSpace Seed] (ν : Measure Seed)
      (f : action Seed) (q : response Seed),
      let move := rollout Seed (restrict Seed f q)
      let out := realize Seed q
      IsProbabilityMeasure ν →
      (∀ s l D C (m : Finset ℕ) v, m.Nonempty → f s l D C m v ∈ m) →
      (∀ s l D C (m : Finset ℕ), m.Nonempty →
        (∀ j ∈ m, 0 ≤ q s l D C m j) ∧ (∑ j ∈ m, q s l D C m j) = 1) →
      let hist := fun s ω t => Nat.rec (motive := fun _ => Record) []
        (fun n R => R ++ [(move s R (bit n ω), pay (bit n ω))]) t
      let arm := fun s t ω =>
        let r := move s (hist s ω t) false i h
        if hr : r < k then (⟨r, hr⟩ : Fin k) else ⟨0,lt_of_lt_of_le (by decide : 0 < 2) hk⟩
      let played := fun s ω l (t : Fin T) => out s (hist s ω t.val) l
      (∀ t ω, Measurable (fun s => arm s t ω)) →
      (∀ (t : Fin T) ω r, Measurable (fun s => played s ω i t h r)) →
      ∀ μ : Fin k → Measure (Seed × Ω),
        (∀ j, IsProbabilityMeasure (μ j)) →
        (∀ j (A : Set Seed), MeasurableSet A → (μ j).real (A ×ˢ Set.univ) = ν.real A) →
        (∀ j t, t < T → ∀ (ω : Ω) (A : Set Seed), MeasurableSet A → ∀ r,
          (∀ s ∈ A, ∀ v ∈ cyl t ω, move s (hist s v t) (bit t v) i h = r) →
          (μ j).real (A ×ˢ cyl (t+1) ω) =
            (μ j).real (A ×ˢ cyl t ω) * (if bit t ω then mean j r else 1-mean j r)) →
        ∃ j, δ < (μ j).real {x : Seed × Ω |
          tail h < regret (mean j) (played x.1 x.2 0) (played x.1 x.2 1)}) := by
  intro Xplan visible
  obtain ⟨select,_,_,_,upper⟩ := uniform
  refine ⟨select,?_⟩
  intro T H hH hT δ κ hd hd1 a₀ ha₀ m I L Γ u eligible score maxReg har mode
  obtain ⟨mon,valid,peak,engine⟩ := upper T H hH hT δ κ hd hd1 a₀ ha₀ mode
  refine ⟨mon,valid,peak,engine,?_⟩
  intro a
  have root (i) : a i 0 = 1 := by simp [a]
  have atDepth (i) (j : Fin H) : a i (j.val+1) = u i j := by
    unfold a
    rw [dif_pos ⟨by omega,j.isLt⟩]
    congr 1
  have mono (i t) (ht : t < H) : a i t ≤ a i (t+1) := by
    rw [atDepth i ⟨t,ht⟩]
    cases t with
    | zero => rw [root]; exact (valid _ _).1
    | succ t =>
      rw [atDepth i ⟨t,by omega⟩]
      exact mon i (show (⟨t,by omega⟩ : Fin H) ≤ ⟨t+1,ht⟩ from Nat.le_succ t)
  refine ⟨root,mono,atDepth,?_⟩
  intro hδ i active cuts tail
  have existsDepth : (eligible i).Nonempty := by
    by_contra no
    have e := (peak i).1 (Finset.not_nonempty_iff_eq_empty.mp no)
    exact (ne_of_gt active) e
  obtain ⟨j,hj,hscore⟩ := ((peak i).2 existsDepth).1
  have width : 2 ≤ u i j := (mem_filter.mp hj).2
  have good : j.val+1 ∈ cuts := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,j.isLt⟩,?_⟩
    rw [atDepth]
    exact width
  have log_two : 2 ≤ log (1/δ) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have ex : exp 2 ≤ 8 := by
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
      nlinarith only [Real.exp_one_lt_d9,Real.exp_pos 1]
    exact ex.trans ((le_div_iff₀ hd).mpr (by linarith only [hδ]))
  have w : (2:ℝ) ≤ (u i j:ℝ) := by exact_mod_cast width
  have compare : (u i j:ℝ)*T ≤ ((u i j:ℝ)-1)*T*log (1/δ) := by
    have w0 : 0 ≤ (u i j:ℝ)-1 := by linarith
    have h := mul_le_mul_of_nonneg_left log_two w0
    rw [mul_right_comm _ (T:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [w,h]) (Nat.cast_nonneg T)
  have lowerM : maxReg i / 32 ≤ tail (j.val+1) := by
    have hscore : score i j = maxReg i := hscore
    rw [← hscore]
    unfold tail score
    rw [atDepth,show H-(j.val+1)+1 = H-j.val by omega]

    have r := min_le_min (le_rfl : (T:ℝ) ≤ T) (Real.sqrt_le_sqrt compare)
    have zz := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) (H-j.val))
    linarith only [zz]
  have ne : cuts.Nonempty := ⟨_,good⟩
  obtain ⟨h,hk,hin,best,rest⟩ := hard H T hT a root mono i δ hd hδ ne
  exact ⟨ne,h,hk,hin,best,lowerM.trans (best _ good),rest⟩

end AdaptiveFTRL.Foundations.RegretLinkRates
