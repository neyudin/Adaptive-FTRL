import Mathlib

namespace AdaptiveFTRL.Foundations.Minimax
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 29000
open Finset Real MeasureTheory
open scoped Classical Real

/- Episode complexity on one class of learners. The seven premises are
   the complete conclusions of KernelUpper, KernelTerminal, KernelLower,
   KernelSearch, KernelConfidence, KernelTerminalZero and KernelNoExcess. The composed
   audit instantiates all seven in Lean. The common law uses the full
   leaf, a prior random seed, joint histories, and a single policy and
   output function fixed before all normalized chance kernels.

   An allowed class containing u and dominated by u includes the exact
   profile case and the upper profile case. The score for terminal costs
   uses only the last coordinate. Total budgets use excess over H. -/
theorem result (profile : ∀ (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ < 1) (hH : 0 < H),
    let feasible := fun T : ℕ =>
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
    ∀ (T : ℕ) (hT : 0 < T) (κ : ℝ)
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
    Γ^2 * factor / ε^2 ≤ T → feasible T)
    (terminalWin : ∀ (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ < 1) (hH : 0 < H),
    let feasible := fun T : ℕ =>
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
    terminal = true → pool = false → ∀ (T Kterm : ℕ), 0 < T → 0 < Kterm →
    (∀ w, allowed w → ∀ i, w i ⟨H-1,by omega⟩ ≤ Kterm+1) →
    8*(48*log (16 * ((T:ℝ)+1)^4 / δ))^2 * Kterm / ε^2 ≤ T → feasible T)
    (small : ∀ (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ ≤ 1/8),
    let feasible := fun T : ℕ =>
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
    ∀ (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
      (mono : ∀ i t, t < H → a i t ≤ a i (t+1)),
    allowed (fun i j => a i (j.val+1)) →
    ∀ (player : Bool) (h : ℕ), 1 ≤ h → h ≤ H → (terminal = true → h = H) →
      2 ≤ a player h → ε ≤ ((H-h+1:ℕ):ℝ)/16 →
    ∀ T, feasible T →
      ((a player h:ℝ)-1)*((H-h+1:ℕ):ℝ)^2 / (128*ε^2)*log (1/δ) ≤ (T:ℝ))
    (large : ∀ (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ ≤ 1/8),
    let feasible := fun T : ℕ =>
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
    ∀ (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
      (mono : ∀ i t, t < H → a i t ≤ a i (t+1)),
    allowed (fun i j => a i (j.val+1)) →
    ∀ (player : Bool) (h : ℕ), 1 ≤ h → h ≤ H → (terminal = true → h = H) →
      2 ≤ a player h → ε < ((H-h+1:ℕ):ℝ)/2 →
    ∀ T, feasible T →
      3*((a player h:ℝ)-1)/4 ≤ (T:ℝ))
    (conf : ∀ (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ < 1) (hH : 0 < H),
    let feasible := fun T : ℕ =>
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
    ∀ E : Bool → ℕ,
    1 ≤ max (E false) (E true) →
    ε < min (max (E false:ℝ) (E true:ℝ)) H / 2 →
    (∀ W, allowed W → ∀ i, (∑ j, W i j) ≤ H + E i) →
    let D₀ := (E false:ℝ) * min (E false:ℝ) H + (E true:ℝ) * min (E true:ℝ) H
    let ρ := if ε ≤ 1 then 1 else (H:ℝ)
    let u := max 2 (D₀/ε^2)
    let k₀ := 2^28 * u * log (8*ρ*u)
    let T := ⌈k₀ * log (32*H*k₀/δ)⌉₊
    feasible T)
    (zero : ∀ (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (_he : 0 < ε) (_hδ : 0 < δ) (_hd1 : δ < 1) (hH : 0 < H),
    let feasible := fun T : ℕ =>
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
    (∀ w, allowed w → ∀ i, w i ⟨H-1,by omega⟩ ≤ 1) →
    feasible 0 ∧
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
      let χ := fun c : N → ℝ => Nat.rec (motive := fun _ => N → ℝ) c
        (fun _ prev z => prev (up z) * c z)
      let prob := fun c (x : D false → ℝ) (y : D true → ℝ) (z : Z) =>
        χ c H z.val * x (act false z.val) * y (act true z.val)
      let reward := fun y : Z => ∑ j : Fin H, cost true ((up^[H-(j.val+1)]) y.val)
      let pay := fun c x y => ∑ z : Z, prob c x y z * reward z
      let gap := fun c x y =>
        sSup ((fun v => pay c v y) '' U false) - sInf (pay c x '' U true)
      ∀ c, valid c → ∀ x ∈ U false, ∀ y ∈ U true, gap c x y = 0)
    (noExcess : ∀ (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ < 1) (hH : 0 < H),
    let feasible := fun T : ℕ =>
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
    (∀ w, allowed w → ∀ i, ∑ j, w i j ≤ H) → feasible 0)
    (H : ℕ) (hH : 0 < H) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ ≤ 1/8) :
    let feasible := fun T : ℕ =>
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
    let good := {T : ℕ | feasible T}
    let n := sInf good
    let periods := if terminal then 1 else H
    (∀ u : Bool → Fin H → ℕ, (∀ i j, 1 ≤ u i j) → (∀ i, Monotone (u i)) →
      allowed u → (∀ w, allowed w → ∀ i j, w i j ≤ u i j) →
      (terminal = true → pool = false) →
      let score := fun p : Bool × Fin H =>
        if terminal && p.2.val+1 ≠ H then 0 else (u p.1 p.2 - 1)*(H-p.2.val)^2
      let Φ : ℕ := univ.sup score
      let B := max 1 ((Φ:ℝ) / ε^2)
      let L := 1 + log (16 * periods * B / δ)
      let T := ⌈2^32 * B * L^4⌉₊
      (Φ = 0 → feasible 0 ∧ n = 0) ∧
      (0 < Φ → ∃ h : ℕ, 1 ≤ h ∧ h ≤ H ∧
        (∀ p : Bool × Fin H, score p = Φ → h ≤ p.2.val+1) ∧
        IsLeast good n ∧ n ≤ T ∧ (T:ℝ) ≤ 2^33*B*L^4 ∧
        (ε ≤ ((H-h+1:ℕ):ℝ)/16 → (Φ:ℝ)/(128*ε^2)*log (1/δ) ≤ (n:ℝ)))) ∧
    (terminal = false → ∀ E : Bool → ℕ,
      (∀ w, allowed w ↔ ∀ i, ∑ j, w i j ≤ H+E i) →
      let m := max (E false) (E true)
      let d := min H m
      let D : ℕ := ∑ i, E i * min (E i) H
      let ρ := if ε ≤ 1 then 1 else (H:ℝ)
      let u := max 2 ((D:ℝ)/ε^2)
      let k := 2^28 * u * log (8*ρ*u)
      let T := ⌈k * log (32*H*k/δ)⌉₊
      (m = 0 → feasible 0 ∧ n = 0) ∧
      (0 < m → ε < (d:ℝ)/2 →
        IsLeast good n ∧ n ≤ T ∧
        (ε ≤ (d:ℝ)/16 → (D:ℝ)/(512*ε^2)*log (1/(4*δ)) ≤ (n:ℝ)) ∧
        ((d:ℝ)/16 ≤ ε → 3*(D:ℝ)/(4096*ε^2) ≤ (n:ℝ)))) := by
  have cut (H : ℕ) (hH : 0 < H) (u : Bool → Fin H → ℕ)
      (pos : ∀ i j, 1 ≤ u i j) (inc : ∀ i, Monotone (u i)) (terminal : Bool) :
      let score := fun p : Bool × Fin H =>
        if terminal && p.2.val+1 ≠ H then 0 else (u p.1 p.2 - 1)*(H-p.2.val)^2
      let Φ : ℕ := univ.sup score
      (terminal = true → Φ = max (u false ⟨H-1, by omega⟩ - 1) (u true ⟨H-1, by omega⟩ - 1)) ∧
      (Φ = 0 ↔ ∀ i j, u i j = 1) ∧
      (0 < Φ → ∃ (a : Bool → ℕ → ℕ) (i : Bool) (h : ℕ),
        (∀ l, a l 0 = 1) ∧ (∀ l t, t < H → a l t ≤ a l (t+1)) ∧
        (∀ l (t : Fin H), a l (t.val+1) = u l t) ∧
        1 ≤ h ∧ h ≤ H ∧ 2 ≤ a i h ∧
        (terminal = true → h = H) ∧
        (a i h - 1)*(H-h+1)^2 = Φ ∧
        (∀ p : Bool × Fin H, score p = Φ → h ≤ p.2.val+1)) := by
    intro score Φ
    let j : Fin H := ⟨H-1, by omega⟩
    have final : j.val + 1 = H := by unfold j; simp; omega
    have top (i : Bool) : score (i,j) = u i j - 1 := by
      have d : H - j.val = 1 := by omega
      simp [score,final,d]
    have below (i : Bool) : u i j - 1 ≤ Φ := by
      rw [← top]
      exact Finset.le_sup (f := score) (mem_univ _)
    constructor
    · intro ht
      change Φ = max (u false j - 1) (u true j - 1)
      refine le_antisymm ?_ (max_le (below false) (below true))
      apply Finset.sup_le
      rintro ⟨i,t⟩ _
      by_cases last : t.val+1 = H
      · have eq : t = j := Fin.ext (by omega)
        rw [eq,top]
        cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      · simp [score,ht,last]
    constructor
    · constructor
      · intro hz i t
        have up := inc i (show t ≤ j by change t.val ≤ j.val; omega)
        have := below i
        have := pos i t
        omega
      · intro hz
        simp [Φ,score,hz]
    intro high
    let a := fun l (t : ℕ) => if b : 0 < t ∧ t ≤ H then u l ⟨t-1,by omega⟩ else 1
    have root (l) : a l 0 = 1 := by simp [a]
    have width (l) (t : Fin H) : a l (t.val+1) = u l t := by
      unfold a
      rw [dif_pos (show 0 < t.val+1 ∧ t.val+1 ≤ H by omega)]
      rfl
    have mono (l t) (ht : t < H) : a l t ≤ a l (t+1) := by
      have r := width l ⟨t,ht⟩
      change a l (t+1) = _ at r
      rw [r]
      cases t with
      | zero => rw [root]; exact pos l _
      | succ t =>
        have q := width l ⟨t,by omega⟩
        change a l (t+1) = _ at q
        rw [q]
        exact inc l (by exact Nat.le_succ t)
    let opt := univ.filter (fun p => score p = Φ)
    have attained : opt.Nonempty := by
      obtain ⟨p,hp,e⟩ := exists_mem_eq_sup univ ⟨(false,j),mem_univ _⟩ score
      exact ⟨p,mem_filter.mpr ⟨hp,e.symm⟩⟩
    obtain ⟨⟨i,t⟩,ht,least⟩ := exists_min_image opt (fun p => p.2.val + 1) attained
    have best : score (i,t) = Φ := (mem_filter.mp ht).2
    have last : terminal = true → t.val+1 = H := by
      intro ht'
      by_contra hn
      simp [score,ht',hn] at best
      omega
    have nn : (terminal && decide (t.val+1 ≠ H)) = false := by
      cases b : terminal with
      | false => rfl
      | true => simp [last b]
    have eq : (u i t - 1) * (H-t.val)^2 = Φ := by
      simpa only [score,nn,Bool.false_eq_true,if_false] using best
    have hk : 2 ≤ u i t := by
      by_contra! h
      rw [show u i t - 1 = 0 by omega, zero_mul] at eq
      omega
    refine ⟨a,i,t.val+1,root,mono,width,by omega,t.isLt,by rwa [width],last,?_,?_⟩
    · rw [width,show H - (t.val+1) + 1 = H-t.val by omega,eq]
    · exact fun p hp => least p (mem_filter.mpr ⟨mem_univ _,hp⟩)
  have caps (H : ℕ) (hH : 0 < H) (E : Bool → ℕ) (hE : 0 < max (E false) (E true)) :
      let m := max (E false) (E true)
      let d := min H m
      let D : ℕ := ∑ l, E l * min (E l) H
      ∃ (a : Bool → ℕ → ℕ) (i : Bool) (h : ℕ),
        (∀ l, a l 0 = 1) ∧ (∀ l t, t < H → a l t ≤ a l (t+1)) ∧
        (∀ l, (∑ t : Fin H, a l (t.val+1)) ≤ H + E l) ∧
        1 ≤ h ∧ h ≤ H ∧ 2 ≤ a i h ∧
        E i = m ∧ H-h+1 = d ∧ a i h = m/d + 1 ∧
        D ≤ 4 * (a i h - 1)*(H-h+1)^2 ∧
        ∀ ε δ : ℝ, 0 < ε → ε ≤ (d:ℝ)/16 → 0 < δ → δ ≤ 1/8 →
          ε ≤ (↑(H-h+1 : ℕ) : ℝ)/16 ∧
          (D:ℝ)/(512*ε^2)*log (1/(4*δ)) ≤
            ((a i h:ℝ)-1)*(↑(H-h+1 : ℕ) : ℝ)^2/(128*ε^2)*log (1/δ) := by
    intro m d D
    let i : Bool := if E true ≤ E false then false else true
    let h := H-d+1
    let k := m/d + 1
    let a := fun (l : Bool) (t : ℕ) => if l = i ∧ h ≤ t then k else 1
    have hi : E i = m := by
      unfold i m
      split <;> omega
    have hd : 0 < d := lt_min hH hE
    have dm : d ≤ m := min_le_right _ _
    have dh : d ≤ H := min_le_left _ _
    have hh : 1 ≤ h := by unfold h; omega
    have hhH : h ≤ H := by unfold h; omega
    have val : H-h+1 = d := by unfold h; omega
    have hk : 2 ≤ k := Nat.succ_le_succ (Nat.div_pos dm hd)
    have ha : a i h = k := by simp [a]
    have fit : d * (k-1) ≤ m := by simpa [k] using Nat.mul_div_le m d
    have root (l) : a l 0 = 1 := by simp [a,show ¬h ≤ 0 by omega]
    have mono (l t) (_ : t < H) : a l t ≤ a l (t+1) := by
      unfold a
      by_cases hl : l = i
      · simp only [hl,true_and]
        split_ifs <;> omega
      · simp [hl]
    have cap (l) : (∑ t : Fin H, a l (t.val+1)) ≤ H + E l := by
      by_cases e : l = i
      · subst l
        have eq (t : Fin H) : a i (t.val+1) = 1 + (if h ≤ t.val+1 then k-1 else 0) := by
          simp only [a,true_and]
          split_ifs <;> omega
        let t₀ : Fin H := ⟨h-1,by omega⟩
        have tail : univ.filter (fun t : Fin H => h ≤ t.val+1) = Ici t₀ := by
          ext t; simp only [mem_filter,mem_univ,true_and,mem_Ici]
          change _ ↔ h-1 ≤ t.val
          omega
        simp_rw [eq]
        rw [sum_add_distrib,← sum_filter,tail,sum_const,sum_const,card_univ,Fintype.card_fin,
          Fin.card_Ici,smul_eq_mul,smul_eq_mul,mul_one,hi]
        rw [show H - t₀.val = d by change H-(h-1) = d; omega]
        exact Nat.add_le_add_left fit _
      · simp [a,e]
    have small : D ≤ 2*m*d := by
      have each (l : Bool) : E l * min (E l) H ≤ m*d := by
        have low : E l ≤ m := by cases l <;> unfold m <;> omega
        exact Nat.mul_le_mul low (by unfold d; omega)
      rw [two_mul,add_mul]
      simpa only [D,Fintype.sum_bool] using Nat.add_le_add (each true) (each false)
    have upper : m < k*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    have enough : D ≤ 4 * (a i h - 1)*(H-h+1)^2 := by
      rw [ha,val]
      calc
        _ ≤ 2*m*d := small
        _ ≤ 2*(k*d)*d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 upper.le)
        _ = (2*k)*d^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    refine ⟨a,i,h,root,mono,cap,hh,hhH,by rwa [ha],hi,val,ha,enough,?_⟩
    intro ε δ he he' hδ hδ'
    refine ⟨by rwa [val],?_⟩
    have cast : (D:ℝ) ≤ 4 * ((a i h : ℝ)-1) * (↑(H-h+1 : ℕ) : ℝ)^2 := by
      have h1 : 1 ≤ a i h := by omega
      rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub h1]
      exact_mod_cast enough
    have logpos : 0 ≤ log (1/(4*δ)) := Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity : 0 < 4*δ)]
      linarith)
    have logs : log (1/(4*δ)) ≤ log (1/δ) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hδ (by linarith))
    have frac : (D:ℝ)/(512*ε^2) ≤ ((a i h:ℝ)-1)*(↑(H-h+1 : ℕ) : ℝ)^2/(128*ε^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right cast (show 0 ≤ (128:ℝ)*ε^2 by positivity)]
    exact mul_le_mul frac logs logpos (le_trans (by positivity) frac)
  have trial (H : ℕ) (B δ : ℝ) (hH : 1 ≤ H) (hB : 1 ≤ B)
      (hd : 0 < δ) (hd1 : δ ≤ 1) :
      let L := 1 + log (16 * H * B / δ)
      let T := ⌈2^32 * B * L^4⌉₊
      let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
      1 ≤ T ∧ (T:ℝ) ≤ 2^33 * B * L^4 ∧
        8 * (48*I)^2 * (∑ j ∈ range H, 1 / ((j:ℝ)+1))^2 * B ≤ T := by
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
    have t1 : 1 ≤ B * L^4 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ l1)
    have lo : 2^32 * B * L^4 ≤ (T:ℝ) := Nat.le_ceil _
    have hi : (T:ℝ) < 2^32 * B * L^4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have ub : (T:ℝ) + 1 ≤ 2^33 * B * L^4 := by linarith only [hi,t1]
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
    have harmonic (n : ℕ) (hn : 1 ≤ n) :
        ∑ j ∈ range n, 1 / ((j:ℝ)+1) ≤ 1 + log n := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        have np : (0:ℝ) < n := by exact_mod_cast hn
        have low := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/(n+1))
        rw [log_div np.ne' (by positivity)] at low
        have eq : (n:ℝ)/(n+1)+1/(n+1)=1 := by field_simp
        rw [sum_range_succ,Nat.cast_succ]
        linarith only [low,ih,eq]
    have hu : ∑ j ∈ range H, 1 / ((j:ℝ)+1) ≤ L := (harmonic H hH).trans (add_le_add_right lh _)
    refine ⟨by exact_mod_cast tp, by linarith only [ub], ?_⟩
    apply le_trans _ lo
    calc
      _ ≤ 8*(48*(153*L))^2*L^2*B := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ B * L^4 by positivity]
  intro feasible good n periods
  have hd : δ < 1 := by linarith only [hd1]
  have dl : δ ≤ 1 := hd.le
  have low := small H terminal pool allowed ε δ he hδ hd1
  have high := profile H terminal pool allowed ε δ he hδ hd hH
  have leg (T : ℕ) (hT : feasible T) : IsLeast good n ∧ n ≤ T := by
    have ne : good.Nonempty := ⟨T,hT⟩
    exact ⟨⟨Nat.sInf_mem ne,fun _ hb => Nat.sInf_le hb⟩,Nat.sInf_le (show T ∈ good from hT)⟩
  have zeroCost : feasible 0 → feasible 0 ∧ n = 0 :=
    fun win => ⟨win,Nat.eq_zero_of_le_zero (leg _ win).2⟩
  constructor
  · intro u pos inc admits dom hp score Φ B L T
    obtain ⟨atEnd,empty,locate⟩ := cut H hH u pos inc terminal
    constructor
    · intro no
      have forced : ∀ i j, u i j = 1 := empty.mp no
      apply zeroCost
      intro N
      exact (zero H terminal pool allowed ε δ he hδ hd hH
        (fun w hw i => (dom w hw i _).trans_eq (forced i _))).1
    intro active
    obtain ⟨a,i,h,root,mono,width,hh,hlt,hk,last,value,first⟩ := locate active
    change (a i h - 1)*(H-h+1)^2 = Φ at value
    have pe : 1 ≤ periods := by unfold periods; split <;> omega
    obtain ⟨tpos,ceiling,threshold⟩ := trial periods B δ pe (le_max_left _ _) hδ dl
    let I := log (16 * periods * ((T:ℝ)+1)^4 / δ)
    let har := ∑ j ∈ range periods, 1 / ((j : ℝ)+1)
    have enough : 8*(48*I)^2 * har^2 * Φ / ε^2 ≤ T := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) ((Φ:ℝ)/ε^2))
        (by positivity : 0 ≤ 8*(48*I)^2 * har^2)).trans threshold
    have ok : feasible T := by
      cases ht : terminal
      · have per : periods = H := by simp [periods,ht]
        have eq : Φ = univ.sup (fun p : Bool × Fin H => (u p.1 p.2 - 1)*(H-p.2.val)^2) := by
          simp [Φ,score,ht]
        intro N
        refine high T tpos 1 false u (fun _ => 0) (Or.inl rfl) (fun w hw => dom w hw) ?_
        rw [if_pos (rfl : (1:ℝ) = 1), if_neg Bool.false_ne_true]
        unfold I har at enough
        rw [per,eq] at enough
        convert enough using 1
        ring
      · have per : periods = 1 := by simp [periods,ht]
        have lastWidth (w) (hw : allowed w) (i : Bool) :
            w i ⟨H-1,by omega⟩ ≤ Φ+1 := by
          refine (dom w hw i _).trans ?_
          have eq : Φ = max (u false ⟨H-1,by omega⟩ - 1) (u true ⟨H-1,by omega⟩ - 1) := atEnd ht
          cases i <;> omega
        apply terminalWin H terminal pool allowed ε δ he hδ hd hH ht (hp ht)
          T Φ tpos active lastWidth
        simpa [I,har,per] using enough
    obtain ⟨minim,bound⟩ := leg T ok
    refine ⟨h,hh,hlt,first,minim,bound,ceiling,?_⟩
    intro radius
    have member : allowed (fun j t => a j (t.val+1)) := by
      have eq : (fun j (t : Fin H) => a j (t.val+1)) = u := funext (fun j => funext (width j))
      rw [eq]
      exact admits
    have hlow := low a root mono member i h hh hlt last hk radius n minim.1
    rw [← value,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ a i h),Nat.cast_one]
    exact hlow
  · intro full E domain m d D ρ u k T
    constructor
    · intro none
      apply zeroCost
      apply noExcess H terminal pool allowed ε δ he hδ hd hH
      intro w hw l
      have h := (domain w).mp hw l
      unfold m at none
      have el : E l = 0 := by cases l <;> omega
      simpa only [el,Nat.add_zero] using h
    intro positive rad
    obtain ⟨a,i,h,root,mono,budget,hh,hhH,hk,_,depth,_,estimate,transfer⟩ :=
      caps H hH E positive
    have eligible : allowed (fun l (t : Fin H) => a l (t.val+1)) := (domain _).mpr budget
    have ht : terminal = true → h = H := by simp [full]
    have eq : (D:ℝ) = (E false:ℝ) * min (E false:ℝ) H + (E true:ℝ) * min (E true:ℝ) H := by
      simp [D,Fintype.sum_bool,add_comm]
    have eps : ε < min (max (E false:ℝ) (E true:ℝ)) H / 2 := by
      simpa only [d,m,Nat.cast_min,Nat.cast_max,min_comm] using rad
    have ok : feasible T := by
      intro N
      have fixed := conf (N := N) H terminal pool allowed ε δ he hδ hd hH E positive eps
        (fun w hw => (domain w).mp hw)
      unfold T k u
      rw [eq]
      exact fixed
    obtain ⟨least,bound⟩ := leg T ok
    refine ⟨least,bound,?_,?_⟩
    · intro tiny
      obtain ⟨le,slack⟩ := transfer ε δ he tiny hδ hd1
      exact slack.trans (low a root mono eligible i h hh hhH ht hk le n least.1)
    · intro mid
      have e : ε < (↑(H-h+1:ℕ):ℝ)/2 := by rw [depth]; exact rad
      have search := large H terminal pool allowed ε δ he hδ hd1 a root mono eligible
        i h hh hhH ht hk e n least.1
      refine le_trans ?_ search
      have hd' : (↑(H-h+1:ℕ):ℝ) ≤ 16*ε := by
        have ed : H-h+1 = d := depth
        rw [ed]
        linarith only [mid]
      have wc : (D:ℝ) ≤ 4*((a i h:ℝ)-1)*(↑(H-h+1:ℕ):ℝ)^2 := by
        have hcast : (D:ℝ) ≤ ↑(4 * (a i h - 1)*(H-h+1)^2 : ℕ) := by exact_mod_cast estimate
        simpa [Nat.cast_sub (show 1 ≤ a i h by omega)] using hcast
      have add : 0 ≤ (a i h:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ a i h by omega))
      have sq := pow_le_pow_left₀ (by positivity) hd' 2
      have mlt := mul_le_mul_of_nonneg_left sq (show 0 ≤ 4*((a i h:ℝ)-1) by positivity)
      apply (div_le_iff₀ (by positivity : 0 < 4096*ε^2)).mpr
      linarith only [wc,mlt]

end AdaptiveFTRL.Foundations.Minimax
