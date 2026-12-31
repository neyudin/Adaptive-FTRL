import Mathlib

namespace AdaptiveFTRL.Foundations.RegretExact
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 28000
open Finset Real Filter Topology MeasureTheory
open scoped Classical

/- Corollary 17. For the very same depth profile, the upper guarantee
   holds for both players simultaneously and the lower guarantee applies
   to any private behavioral learner for either designated player.
   The lower game has exactly the suffix-minimum profile. -/
theorem result {Names : Type} (rates : let Xplan := Names → ℝ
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
          tail h < regret (mean j) (played x.1 x.2 0) (played x.1 x.2 1)}))
    (lower : ∀ (H T : ℕ) (hH : 0 < H) (hT : 0 < T) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
    (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (ok : allowed (fun i j => a i (j.val+1)))
    (player : Bool) (δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1/8),
    let cuts := (Icc 1 H).filter (fun h => 2 ≤ a player h ∧ (terminal = true → h = H))
    let score := fun h => ((H-h+1:ℕ):ℝ) *
      min (T:ℝ) (sqrt (((a player h:ℝ)-1)*T*log (1/δ)))
    let M := if ne : cuts.Nonempty then (cuts.image score).max' (ne.image score) else 0
    let Name := ℕ × ℕ
    let Path := ℕ → Option (Finset Name × Name)
    let Obs := Fin H → Finset Name × Name × ℝ
    let localOK := fun T : ℕ =>
      ∃ (S : Type) (_ms : MeasurableSpace S) (μ : Measure S)
        (move : Bool → S → ℕ → (Fin T → Option Obs) → Path → ℝ),
      IsProbabilityMeasure μ ∧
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
      (cost : Bool → N → ℝ) (hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
      (complement : ∀ x, cost false x = 1 - cost true x)
      (name : ∀ i, D i → ℕ × ℕ) (hinj : ∀ i, Function.Injective (name i))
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
      let gain := fun c (x : D false → ℝ) (y : D true → ℝ)
          (b : (D false → ℝ) × (D true → ℝ)) =>
        if player then pay c x y - pay c x b.2 else pay c b.1 y - pay c x y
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
      let mass := fun s t σ i => Nat.rec (motive := fun _ => D i → ℝ)
        (fun _ => 1) (fun _ prev e => base i prev (own i e) * strategy s t σ i e)
      let played := fun i s t σ => mass s t σ i H
      (∀ s t σ i e, 0 ≤ strategy s t σ i e) ∧
      (∀ s t σ i a, ∑ e ∈ menu i a, strategy s t σ i e = 1) ∧
      ∀ c, valid c →
        let pathProb := fun (β : ∀ i, D i → ℝ) (z : Z) =>
          c ((up^[H]) z.val) * ∏ j ∈ range H,
            let y := (up^[H-(j+1)]) z.val
            β false (act false y) * β true (act true y) * c y
        let wt := fun s (x : Tape) => ∏ t : Fin T, pathProb (strategy s t.val (past t.val x)) (x t)
        let regret := fun s (x : Tape) => sSup ((fun b => ∑ t : Fin T,
          gain c (played false s t.val (past t.val x)) (played true s t.val (past t.val x)) b)
          '' (U false ×ˢ U true))
        let risk := fun s => ∑ x, if M/32 < regret s x then wt s x else 0
        Integrable risk μ ∧ (∫ s, risk s ∂μ) ≤ δ
    (0 < M ↔ cuts.Nonempty) ∧
    (0 < M → (∃ h ∈ cuts, score h = M) ∧ ¬ localOK T)) : let Xplan := Names → ℝ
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
    (δ ≤ 1/8 → ∀ (pool player : Bool),
    let idx := fun i : Bool => if i then (1:Fin 2) else 0
    0 < maxReg (idx player) →
    let depth := fun i => a (idx i)
    let allowed := fun w : Bool → Fin H → ℕ => w = fun i => u (idx i)
    let terminal := false
    let cuts := (Icc 1 H).filter (fun h => 2 ≤ depth player h ∧ (terminal = true → h = H))
    let lowerScore := fun h => ((H-h+1:ℕ):ℝ) *
      min (T:ℝ) (sqrt (((depth player h:ℝ)-1)*T*log (1/δ)))
    let M := if ne : cuts.Nonempty then (cuts.image lowerScore).max' (ne.image lowerScore) else 0
    let Name := ℕ × ℕ
    let Path := ℕ → Option (Finset Name × Name)
    let Obs := Fin H → Finset Name × Name × ℝ
    let localOK := fun T : ℕ =>
      ∃ (S : Type) (_ms : MeasurableSpace S) (μ : Measure S)
        (move : Bool → S → ℕ → (Fin T → Option Obs) → Path → ℝ),
      IsProbabilityMeasure μ ∧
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
      (cost : Bool → N → ℝ) (hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
      (complement : ∀ x, cost false x = 1 - cost true x)
      (name : ∀ i, D i → ℕ × ℕ) (hinj : ∀ i, Function.Injective (name i))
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
      let gain := fun c (x : D false → ℝ) (y : D true → ℝ)
          (b : (D false → ℝ) × (D true → ℝ)) =>
        if player then pay c x y - pay c x b.2 else pay c b.1 y - pay c x y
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
      let mass := fun s t σ i => Nat.rec (motive := fun _ => D i → ℝ)
        (fun _ => 1) (fun _ prev e => base i prev (own i e) * strategy s t σ i e)
      let played := fun i s t σ => mass s t σ i H
      (∀ s t σ i e, 0 ≤ strategy s t σ i e) ∧
      (∀ s t σ i a, ∑ e ∈ menu i a, strategy s t σ i e = 1) ∧
      ∀ c, valid c →
        let pathProb := fun (β : ∀ i, D i → ℝ) (z : Z) =>
          c ((up^[H]) z.val) * ∏ j ∈ range H,
            let y := (up^[H-(j+1)]) z.val
            β false (act false y) * β true (act true y) * c y
        let wt := fun s (x : Tape) => ∏ t : Fin T, pathProb (strategy s t.val (past t.val x)) (x t)
        let regret := fun s (x : Tape) => sSup ((fun b => ∑ t : Fin T,
          gain c (played false s t.val (past t.val x)) (played true s t.val (past t.val x)) b)
          '' (U false ×ˢ U true))
        let risk := fun s => ∑ x, if M/32 < regret s x then wt s x else 0
        Integrable risk μ ∧ (∫ s, risk s ∂μ) ≤ δ
    0 < M ∧ maxReg (idx player) ≤ M ∧ (∃ h ∈ cuts, lowerScore h = M) ∧ ¬ localOK T) := by
  intro Xplan visible
  obtain ⟨sel,hsel⟩ := rates
  refine ⟨sel,?_⟩
  intro T H hH hT δ κ hd hd1 a₀ ha₀ m I L Γ u eligible score maxReg har mode
  obtain ⟨mono,ok,existsMax,upper,root,step,exactProfile,tail⟩ :=
    hsel T H hH hT δ κ hd hd1 a₀ ha₀ mode
  refine ⟨mono,ok,existsMax,upper,?_⟩
  intro a
  refine ⟨root,step,exactProfile,?_⟩
  intro hδ pool player idx pos depth allowed terminal cuts lowerScore M Name Path Obs localOK
  have allowedDepth : allowed (fun i j => depth i (j.val+1)) := by
    funext i j
    exact exactProfile (idx i) j
  obtain ⟨positive,witness⟩ := lower H T hH hT terminal pool allowed depth
    (fun i => root (idx i)) (fun i => step (idx i)) allowedDepth player δ hd hδ
  obtain ⟨_,h,hk,hin,_,large,_⟩ := tail hδ (idx player) pos
  have hh : h ∈ cuts := mem_filter.mpr ⟨(mem_filter.mp hin).1,hk,by simp [terminal]⟩
  have ne : cuts.Nonempty := ⟨h,hh⟩
  have hp : 0 < M := positive.mpr ne
  refine ⟨hp,?_,witness hp⟩
  have hm : lowerScore h ≤ M := by
    unfold M
    rw [dif_pos ne]
    exact le_max' _ _ (mem_image_of_mem _ hh)
  have lh : maxReg (idx player) ≤ lowerScore h := by
    change maxReg (idx player) / 32 ≤ (1/32:ℝ) * ((H-h+1 : ℕ):ℝ) *
      min (T:ℝ) (√(((depth player h:ℝ)-1)*T*log (1/δ))) at large
    unfold lowerScore
    linarith only [large]
  exact lh.trans hm

end AdaptiveFTRL.Foundations.RegretExact
