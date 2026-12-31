import AdaptiveFTRL.Foundations.UniformPlay
import AdaptiveFTRL.Foundations.TerminalRun
import AdaptiveFTRL.Foundations.KernelUpper
import AdaptiveFTRL.Foundations.KernelTerminal
import AdaptiveFTRL.Foundations.KernelLower
import AdaptiveFTRL.Foundations.KernelSearch
import AdaptiveFTRL.Foundations.KernelConfidence
import AdaptiveFTRL.Foundations.KernelTerminalZero
import AdaptiveFTRL.Foundations.KernelNoExcess
import AdaptiveFTRL.Foundations.Minimax
import AdaptiveFTRL.Foundations.PrivateKernel
import AdaptiveFTRL.Foundations.KernelRegret
import AdaptiveFTRL.Foundations.RegretLink
import AdaptiveFTRL.Foundations.RegretLinkRates
import AdaptiveFTRL.Foundations.PrivateUpper
import AdaptiveFTRL.Foundations.PairNames
import AdaptiveFTRL.Foundations.SupportTransfer
import AdaptiveFTRL.Foundations.PrivateRisk
import AdaptiveFTRL.Foundations.PrivateZero
import AdaptiveFTRL.Foundations.PrivateValue
import AdaptiveFTRL.Foundations.ProfileCandidate
import AdaptiveFTRL.Foundations.TerminalCandidate
import AdaptiveFTRL.Foundations.ConfidenceCandidate
import AdaptiveFTRL.Foundations.PlayerKernel
import AdaptiveFTRL.Foundations.PlayerPrivate
import AdaptiveFTRL.Foundations.Comb
import AdaptiveFTRL.Foundations.SeparationRun
import AdaptiveFTRL.Foundations.CausalLower
import AdaptiveFTRL.Foundations.ProfileGame
import AdaptiveFTRL.Foundations.BranchGame
import AdaptiveFTRL.Foundations.Restarts
import AdaptiveFTRL.Foundations.RadiusJoint
import AdaptiveFTRL.Foundations.RadiusAverage
import AdaptiveFTRL.Foundations.RadiusOne
import AdaptiveFTRL.Foundations.RadiusPath
import AdaptiveFTRL.Foundations.RadiusProduct
import AdaptiveFTRL.Foundations.RadiusTrees
import AdaptiveFTRL.Foundations.RegretExact

/-! Applications of the private and joint-history bounds, including the unit-prior update. -/

namespace AdaptiveFTRL
open Foundations

set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
open Finset Real MeasureTheory Filter Topology
open scoped Classical Real

theorem assembled (H : ℕ) (hH : 0 < H) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ ≤ 1/8) :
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
    let good := {T : ℕ | feasible T}
    let n := sInf good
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
    (∀ T, localOK T → feasible T ∧ n ≤ T) ∧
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
  intro feasible good n Name Path Obs localOK
  constructor
  · intro T ht
    have ok : feasible T := Foundations.PrivateKernel.result H hH terminal pool allowed ε δ T ht
    exact ⟨ok,Nat.sInf_le (show T ∈ good from ok)⟩
  exact Foundations.Minimax.result
    (Foundations.KernelUpper.result (@Foundations.UniformPlay.result))
    (Foundations.KernelTerminal.result (@Foundations.TerminalRun.result))
    Foundations.KernelLower.result Foundations.KernelSearch.result
    (Foundations.KernelConfidence.result (@Foundations.UniformPlay.result))
    Foundations.KernelTerminalZero.result Foundations.KernelNoExcess.result
    H hH terminal pool allowed ε δ he hδ hd1


theorem fixedGap (H T : ℕ) (hT : 0 < T) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
    (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (ok : allowed (fun i j => a i (j.val+1)))
    (player : Bool) (δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1/8) :
    let cuts := (Icc 1 H).filter (fun h => 2 ≤ a player h ∧ (terminal = true → h = H))
    let score := fun h => ((H-h+1:ℕ):ℝ) *
      min (T:ℝ) (sqrt (((a player h:ℝ)-1)*T*log (1/δ)))
    let M := if ne : cuts.Nonempty then (cuts.image score).max' (ne.image score) else 0
    let ε := M / (32 * (T:ℝ))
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
    (0 < M ↔ cuts.Nonempty) ∧
    (0 < M → (∃ h ∈ cuts, score h = M) ∧ ¬ feasible T) := by
  exact Foundations.KernelRegret.result Foundations.KernelLower.result H T hT terminal pool allowed a
    root mono ok player δ hd hd1


theorem regretRate {Names : Type} : let Xplan := Names → ℝ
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
  exact Foundations.RegretLinkRates.result (Names := Names)
    (Foundations.UniformPlay.result (Names := Names)) Foundations.RegretLink.result


theorem privateMinimax (H : ℕ) (hH : 0 < H) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ ≤ 1/8) :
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
    let good := {T : ℕ | localOK T}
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
      (Φ = 0 → localOK 0 ∧ n = 0) ∧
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
      (m = 0 → localOK 0 ∧ n = 0) ∧
      (0 < m → ε < (d:ℝ)/2 →
        IsLeast good n ∧ n ≤ T ∧
        (ε ≤ (d:ℝ)/16 → (D:ℝ)/(512*ε^2)*log (1/(4*δ)) ≤ (n:ℝ)) ∧
        ((d:ℝ)/16 ≤ ε → 3*(D:ℝ)/(4096*ε^2) ≤ (n:ℝ)))) := by
  have hd : δ < 1 := by linarith only [hd1]
  exact Foundations.PrivateValue.result H hH terminal pool allowed ε δ he hδ hd1
    (Foundations.PrivateKernel.result H hH terminal pool allowed ε δ)
    (Foundations.PrivateUpper.result Foundations.PairNames.result (@Foundations.SupportTransfer.result)
      Foundations.PrivateRisk.result H hH terminal pool allowed ε δ)
    (Foundations.PrivateZero.result H terminal pool allowed ε δ he hδ hd hH)
    (Foundations.ProfileCandidate.result (@Foundations.UniformPlay.result) H terminal pool allowed ε δ he hδ hd hH)
    (Foundations.TerminalCandidate.result (@Foundations.TerminalRun.result) H terminal pool allowed ε δ he hδ hd hH)
    (Foundations.ConfidenceCandidate.result (@Foundations.UniformPlay.result) H terminal pool allowed ε δ he hδ hd hH)
    (Foundations.KernelLower.result H terminal pool allowed ε δ he hδ hd1)
    (Foundations.KernelSearch.result H terminal pool allowed ε δ he hδ hd1)


theorem playerTail (H T : ℕ) (hH : 0 < H) (hT : 0 < T) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
    (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (ok : allowed (fun i j => a i (j.val+1)))
    (player : Bool) (δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1/8) :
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
    (0 < M → (∃ h ∈ cuts, score h = M) ∧ ¬ localOK T) := by
  exact Foundations.PlayerPrivate.result Foundations.PlayerKernel.result H T hH hT terminal pool allowed
    a root mono ok player δ hd hd1


theorem branching {Names : Type} : let Xplan := Names → ℝ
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
  exact Foundations.BranchGame.result (Names := Names) (Foundations.UniformPlay.result (Names := Names))


theorem epochs {Names : Type} : let Xplan := Names → ℝ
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
    let A := fun (i : Fin 2) (h : Fin H) => ((nodes (h.val+1)).image (act (i==1))).card
    let K := fun _ : Fin 2 => H
    let active := fun (_ : Fin 2) (h : Fin H) => h
    let E := ∀ i, Option (D i)
    let tag := fun i (e : Option (D i)) => Function.update (fun j => (none : Option (D j))) i e
    let code := fun i e => tag i (some e)
    let epoch := fun (T : ℕ) (δ : ℝ) (O : Type) (p₁ : O → ℝ)
        (vis : O → Fin 2 → Fin H → ℕ) (lossR : O → Fin 2 → ℝ) (gap₁ : O → ℝ) =>
        let m : ℝ := 1
      let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
      let L := log (4+2*(T:ℝ)/m)
      let κ := √(I/L)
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
    let T := fun j : ℕ => (2 : ℝ)^j
    let α := fun j : ℕ => δ₀ / (2 : ℝ)^(j+1)
    let b := fun j : ℕ =>
      48 * Real.sqrt (Real.log (4 + 2*T j) / T j *
        Real.log (16 * H * (T j + 1)^4 / α j))
    let ready := fun j => ∀ i, b j * (∑ h, Real.sqrt (A i h : ℝ)) ≤ ε / 2
    ∃ J, ready J ∧ (∀ j < J, ¬ ready j) ∧
      ∃ (X : Fin (J+1) → Type) (p : ∀ j, X j → ℝ)
        (V : ∀ j, X j → Fin 2 → Fin H → ℕ)
        (R : ∀ j, X j → Fin 2 → ℝ) (gap : ∀ j, X j → ℝ)
        (_ft : ∀ j, Fintype (X j)),
      (∀ j, epoch (2^j.val) (α j.val) (X j) (p j) (V j) (R j) (gap j)) ∧
      letI : ∀ j, Fintype (X j) := _ft
      let Ω := (j : Fin (J+1)) → X j
      let w := fun ω : Ω => ∏ j, p j (ω j)
      let bit := fun (j : Fin (J+1)) (v : Fin H → ℕ) =>
        decide (b j.val * (∑ h, Real.sqrt (v h : ℝ)) ≤ ε / 2)
      let pass := fun j (ω : Ω) => ∀ i, bit j (V j (ω j) i) = true
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω = 1) ∧
      (∀ B : ∀ j, X j → Prop, (∑ ω, if ∀ j, B j (ω j) then w ω else 0) =
        ∏ j, (∑ x, if B j x then p j x else 0)) ∧
      (∀ j (B : X j → Prop), (∑ ω, if B (ω j) then w ω else 0) =
        ∑ x, if B x then p j x else 0) ∧
      ∃ stop : Ω → Fin (J+1),
        (∀ ω, pass (stop ω) ω ∧ (∀ j < stop ω, ¬ pass j ω) ∧
          ∑ j ∈ range ((stop ω).val + 1), 2^j ≤ 2^(J+1) - (1:ℕ)) ∧
        (∀ j ω, stop ω ≤ j ↔ ∃ k ≤ j, pass k ω) ∧
        (∑ ω, if ε < gap (stop ω) (ω (stop ω)) then w ω else 0) ≤ δ₀ := by
  exact Foundations.Restarts.result (Names := Names) (Foundations.UniformPlay.result (Names := Names))


theorem separation (δ M N : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hM : 0 < M) (hN : 0 < N) :
  ∃ c H₀ : ℝ, 0 < c ∧ 4 ≤ H₀ ∧
  ∀ (n A T : ℕ) (η γ Δ : ℝ) (hn : 1 ≤ n) (_hH : 4 ≤ n+1) (_hT : 1 ≤ T)
    (_he : 0 < η) (_hg : 0 < γ) (_hd : 0 < Δ),
    let H := n+1
    let A₀ := H*(H+3)/2
    A₀ ≤ A →
    let B := Fin (1+(A-A₀))
    let Policy := (Fin H → Set.Icc (0:ℝ) 1) × ↥(stdSimplex ℝ B)
    let E := Option (B ⊕ Fin n)
    let z : E := none
    let j : E := some (.inr ⟨n-1,Nat.sub_lt hn Nat.one_pos⟩)
    let P := fun (σ : Policy) (h : ℕ) => if hh : h < H then (σ.1 ⟨h,hh⟩).val else (1:ℝ)
    let D := fun (σ : Policy) (b : B) => σ.2.val b
    let reach := fun (σ : Policy) (h : ℕ) => ∏ a ∈ range h, P σ a
    let Q : Policy → E → ℝ := fun σ e =>
        e.elim (reach σ H) (Sum.elim (fun b => (1-P σ 0) * D σ b)
          (fun l : Fin n => reach σ (l.val+1) * (1-P σ (l.val+1))))
    let F := fun (L : E → ℝ) (β : ℕ → ℝ) (bpad : ℝ) (σ : Policy) =>
      (∑ e, Q σ e * L e) +
      (1-P σ 0) * bpad * (∑ b, D σ b * log (Fintype.card B * D σ b)) +
      (∑ h ∈ range H, (∏ a ∈ range h, P σ a) * β h *
        (P σ h * log (2*P σ h) + (1-P σ h)*log (2*(1-P σ h))))
    let prior := ∑ h ∈ range n, Fintype.card (Fin 2 ⊕ Fin h)
    prior + Fintype.card E = A ∧
    (∃ best : (E → ℝ) → (ℕ → ℝ) → ℝ → Policy, ∀ L β b σ, F L β b (best L β b) ≤ F L β b σ) ∧
    ∀ (best : (E → ℝ) → (ℕ → ℝ) → ℝ → Policy)
      (_ : ∀ L β b σ, F L β b (best L β b) ≤ F L β b σ)
      (other : ℕ → (Fin T → Option E) → ℕ → ℝ)
      (pad : ℕ → (Fin T → Option E) → ℝ) (_ : ∀ t σ, 0 ≤ pad t σ),
    let Tape := Fin T → E
    let past := fun t (x : Tape) j => if j.val < t then some (x j) else none
    let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else z
    let State := (E → ℝ) × (E → ℝ)
    let β := fun (t : ℕ) σ (s : State) h => (1 + max (other t σ h) ((s.1 z + s.1 j)/2)) / η
    let chosen := fun t σ (s : State) => best s.2 (β t σ s) (pad t σ)
    let step := fun t σ (e : E) (s : State) =>
      let q := Q (chosen t σ s)
      ((fun k => s.1 k + if e = k then 1 / (q k + γ/(1+s.1 k)) else 0),
       (fun k => s.2 k + if e = k then (if k = z then 0 else Δ) / (q k + γ/(1+s.1 k)) else 0))
    let state := fun t (x : Tape) => Nat.rec (motive := fun _ => State) (0,0)
        (fun r s => step r (past r x) (draw r x) s) t
    let play := fun t x => chosen t (past t x) (state t x)
    let q := fun t x => Q (play t x)
    let wt := fun n (x : Tape) => ∏ t ∈ range n, q t x (draw t x)
    let gap := fun x => Δ * (1 - (∑ t ∈ range T, q t x z) / T)
        - sInf (Set.range fun σ => Δ * (1 - Q σ z))
    let g := max 1 γ
    let k := ⌈4*g*log (1+g)⌉₊
    (∀ x, 0 ≤ wt T x) ∧ (∑ x, wt T x = 1) ∧
    ((T:ℝ)*η*Δ ≤ H/64 → (7:ℝ)/8 ≤ ∑ x, if Δ/2 ≤ gap x then wt T x else 0) ∧
    ((k:ℝ) ≤ T/8 → η*Δ ≤ H/2048 →
        7/8 - exp (-(T:ℝ)/64) ≤ ∑ x, if Δ/8 ≤ gap x then wt T x else 0) ∧
    (∀ ε : ℝ, H₀ ≤ H → 0 < ε → ε ≤ 1/16 → (T:ℝ) ≤ c*H^2*A/ε^2 →
      let I := log (3*(A:ℝ)*T/δ)
      let v := 1 + log (1+(T:ℝ)) / log 2
      η ≤ M * (2 * √(I*T/(v*A))) → γ ≤ N * √(2*I*H*T/(v*A)) →
      Δ = 16 * ε → 3/4 ≤ ∑ x, if 2*ε ≤ gap x then wt T x else 0) := by
  exact Foundations.SeparationRun.result Foundations.Comb.result δ M N hδ hδ' hM hN


theorem profileCut
    (H : ℕ) (a : Fin 2 → ℕ → ℕ)
    (root : ∀ i, a i 0 = 1) (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (i : Fin 2) (h : ℕ) (hk : 2 ≤ a i h) (hh : 1 ≤ h) (hhH : h ≤ H) :
    let Φ : ℕ := (a i h - 1)*(H-h+1)^2
    ∀ ε δ : ℝ, 0 < ε → ε ≤ ((H-h+1:ℕ):ℝ)/16 → 0 < δ → δ ≤ 1/8 →
    let parent := fun (i : Fin 2) (t j : ℕ) => if j < a i t then j else 0
    let menu := fun i t u => (range (a i (t+1))).filter fun j => parent i t j = u
    let _legal := fun i (z : ℕ → ℕ) => z 0 = 0 ∧ ∀ t < H, z (t+1) ∈ menu i t (z t)
    let k : ℕ := a i h
    let d : ℝ := ↑(H-h+1:ℕ)
    let mean := fun (j : Fin k) (r : ℕ) => if r = j.val then 1/2 + 4*ε/d else 1/2
    let U := fun (g : ℕ → ℝ) r => ∑ _s ∈ Icc h H, if i = 0 then g r else 1-g r
    let _gain := fun j (p : ℕ → ℝ) r =>
      let avg := ∑ b ∈ range k, p b * U j b
      if i = 0 then U j r - avg else avg - U j r
    let pay := fun (b : Bool) (s : ℕ) =>
      if h ≤ s ∧ s ≤ H then (if i = 0 then b else !b) else false
    let Path := Fin 2 → ℕ → ℕ
    let Record := List (Path × (ℕ → Bool))
    let index := fun b : Bool => if b then (1:Fin 2) else 0
    let _row := fun l => a (index l)
    let side := i == (1:Fin 2)
    let Q := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
      (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
      ∀ t < H, ∀ r < a l t, ∑ u ∈ menu l t r, x (t+1) u = x t r}
    let mass := fun (g : ℕ → ℝ) r s => g (parent i h (if side then s else r))
    let J := fun g (x y : ℕ → ℕ → ℝ) =>
      ∑ r ∈ range (a 0 H), ∑ s ∈ range (a 1 H),
        x H r * y H s * (mass g r s * (if side then 0 else d) +
          (1-mass g r s) * (if side then d else 0))
    let gap := fun g x y => sSup ((fun v => J g v y) '' Q 0) - sInf (J g x '' Q 1)
    let view := fun b (t : ℕ) (u : ℕ) => if u ≤ t then pay b u else false
    let rule := fun (Seed : Type) => Seed → Record → Fin 2 → ℕ → ℕ → Finset ℕ → (ℕ → Bool) → ℕ
    let rollout := fun (Seed : Type) (pick : rule Seed) (s : Seed) (R : Record) b l (t : ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun j r => pick s R l j r (menu l j r) (view b j)) t
    let feasible := fun (G : Set (ℕ → ℝ)) (T : ℕ) =>
      let Ω := Fin T → Bool
      let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
      let cyl := fun (t : ℕ) (ω : Ω) => {v : Ω | ∀ q < t, bit q v = bit q ω}
      ∃ (Seed : Type) (_sm : MeasurableSpace Seed) (ν : Measure Seed)
        (pick : rule Seed) (out : Seed → Record → Fin 2 → ℕ → ℕ → ℝ),
      let move := rollout Seed pick
      IsProbabilityMeasure ν ∧
      (∀ s R l t r v, t < H → r < a l t → pick s R l t r (menu l t r) v ∈ menu l t r) ∧
      (∀ s R l, out s R l ∈ Q l) ∧
      let hist := fun s ω t => Nat.rec (motive := fun _ => Record) []
        (fun n R => R ++ [(move s R (bit n ω), pay (bit n ω))]) t
      let arm := fun s t ω =>
        let r := move s (hist s ω t) false i h
        if hr : r < k then (⟨r, hr⟩ : Fin k) else ⟨0,lt_of_lt_of_le (by decide : 0 < 2) hk⟩
      let plan := fun s ω => out s (hist s ω T) i h
      (∀ t ω, Measurable (fun s => arm s t ω)) ∧
      (∀ ω r, Measurable (fun s => plan s ω r)) ∧
      ∀ g ∈ G, ∃ μ : Measure (Seed × Ω),
        IsProbabilityMeasure μ ∧
        (∀ A : Set Seed, MeasurableSet A → μ.real (A ×ˢ Set.univ) = ν.real A) ∧
        (∀ t < T, ∀ (ω : Ω) (A : Set Seed), MeasurableSet A → ∀ r,
          (∀ s ∈ A, ∀ v ∈ cyl t ω, move s (hist s v t) (bit t v) i h = r) →
          μ.real (A ×ˢ cyl (t+1) ω) =
            μ.real (A ×ˢ cyl t ω) * (if bit t ω then g r else 1-g r)) ∧
        μ.real {x : Seed × Ω | ε < gap g (out x.1 (hist x.1 x.2 T) 0)
          (out x.1 (hist x.1 x.2 T) 1)} ≤ δ
    ∀ G : Set (ℕ → ℝ), (∀ j, mean j ∈ G) →
    (∀ T, feasible G T → (Φ:ℝ) / (128*ε^2) * log (1/δ) ≤ (T:ℝ)) ∧
    (∀ S : Set ℕ, S.Nonempty → (∀ T ∈ S, feasible G T) → (Φ:ℝ) / (128*ε^2) * log (1/δ) ≤ (sInf S : ℕ)) := by
  exact Foundations.ProfileGame.result Foundations.CausalLower.result H a root mono i h hk hh hhH


theorem privateBudgets (H : ℕ) (hH : 0 < H) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (hd1 : δ < 1) :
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
    (∀ (T : ℕ) (hT : 0 < T) (κ : ℝ)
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
    Γ^2 * factor / ε^2 ≤ T → localOK T) ∧
    (terminal = true → pool = false → ∀ (T Kterm : ℕ), 0 < T → 0 < Kterm →
    (∀ w, allowed w → ∀ i, w i ⟨H-1,by omega⟩ ≤ Kterm+1) →
    8*(48*log (16 * ((T:ℝ)+1)^4 / δ))^2 * Kterm / ε^2 ≤ T → localOK T) ∧
    ∀ E : Bool → ℕ,
    1 ≤ max (E false) (E true) →
    ε < min (max (E false:ℝ) (E true:ℝ)) H / 2 →
    (∀ W, allowed W → ∀ i, (∑ j, W i j) ≤ H + E i) →
    let D₀ := (E false:ℝ) * min (E false:ℝ) H + (E true:ℝ) * min (E true:ℝ) H
    let ρ := if ε ≤ 1 then 1 else (H:ℝ)
    let u := max 2 (D₀/ε^2)
    let k₀ := 2^28 * u * log (8*ρ*u)
    let T := ⌈k₀ * log (32*H*k₀/δ)⌉₊
    localOK T := by
  intro Name Path Obs localOK
  have build := Foundations.PrivateUpper.result Foundations.PairNames.result (@Foundations.SupportTransfer.result)
    Foundations.PrivateRisk.result H hH terminal pool allowed ε δ
  constructor
  · intro T ht κ total u E I L Γ score Φ D har factor mode cap size
    apply build T
    exact Foundations.ProfileCandidate.result (@Foundations.UniformPlay.result) H terminal pool allowed
      ε δ he hδ hd1 hH T ht κ total u E mode cap size
  constructor
  · intro ht hp T K pos large bound size
    apply build T
    exact Foundations.TerminalCandidate.result (@Foundations.TerminalRun.result) H terminal pool allowed
      ε δ he hδ hd1 hH ht hp T K pos large bound size
  · intro E pos rad budget D ρ u k T
    apply build T
    exact Foundations.ConfidenceCandidate.result (@Foundations.UniformPlay.result) H terminal pool allowed
      ε δ he hδ hd1 hH E pos rad budget


theorem zeroRadius (H X Y : ℕ) (hH : 0 < H) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    let Record := ℕ × (Fin H → ℕ × ℕ)
    let Rule := Bool → Ω → Record → ℕ → ℕ → ℝ
    let valid := fun d : Rule => ∀ i w h n,
      (∀ a : Fin (n+1), 0 ≤ d i w h (n+1) a.val) ∧
      (∑ a : Fin (n+1), d i w h (n+1) a.val) = 1
    let unif : Rule := fun _ _ _ n _ => 1 / (n:ℝ)
    let B := fun k : Fin H → ℕ => ∑ j, (H-j.val)*k j
    let p := fun (k : Fin H → ℕ) (h : Fin H) =>
      ∏ j : Fin H, if j ≤ h then 1 / ((k j : ℝ)+1) else 1
    let R := fun k l => ∑ h : Fin H, (1 - min (p k h) (p l h))
    let ext := fun i : Bool => if i then Y else X
    let trees := fun (d : Rule) (r : ℝ) =>
      ∀ {Z : Type} (nodes : ℕ → Finset Z) (up : Z → Z)
    (Obs E : Bool → Type) (ft : ∀ i, Fintype (E i))
    (own : ∀ i, E i → Obs i) (obs : ∀ i, Z → Obs i) (act : ∀ i, Z → E i)
    (par : ∀ i, Obs i → Option (E i)) (dep : ∀ i, Obs i → ℕ)
    (_hmenu : ∀ i x, ∃ e, own i e = x)
    (_hdep : ∀ i x, dep i x < H)
    (_hpar : ∀ i x e, par i x = some e → dep i (own i e) < dep i x)
    (_hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
    (_hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z))
    (_hrec : ∀ t < H, ∀ z ∈ nodes t, ∀ i,
        par i (obs i z) = if t=0 then none else some (act i z))
    (c : Z → ℝ) (_hc : ∀ z, 0 ≤ c z) (_init : ∑ z ∈ nodes 0, c z = 1)
    (_kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
    (reward : Z → ℝ) (_hr : ∀ z, reward z ∈ Set.Icc (0:ℝ) 1),
    letI : ∀ i, Fintype (E i) := ft
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let m := fun i (u : E i → ℝ) x => (par i x).elim (1:ℝ) u
    let Q := fun i => {u : E i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = m i u x}
    let policyOf := fun i (u : E i → ℝ) e =>
      if m i u (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ)
      else u e / m i u (own i e)
    let χ : ℕ → Z → ℝ := Nat.rec (motive := fun _ => Z → ℝ) c
      (fun _ prev z => prev (up z) * c z)
    let A := fun i t => ((nodes t).filter fun z => 0 < χ t z).image (act i)
    (∀ i, (∑ h : Fin H, (A i (h.val+1)).card) ≤ H + ext i) →
    ∀ (code : ∀ i, Obs i → Record) (num : ∀ i, E i → ℕ),
    (∀ i x, Set.BijOn (num i) (menu i x : Set (E i)) (Set.Iio (menu i x).card)) →
    let playProb := fun i w e => d i w (code i (own i e)) (menu i (own i e)).card (num i e)
    let payoff := fun (f : E false → ℝ) (g : E true → ℝ) =>
      let law := Nat.rec (motive := fun _ => Z → ℝ) c (fun _ prev z =>
        prev (up z) * f (act false z) * g (act true z) * c z)
      ∑ h : Fin H, ∑ z ∈ nodes (h.val+1), law (h.val+1) z * reward z
    let regret := fun w =>
      sSup ((fun x => payoff (policyOf false x) (playProb true w)) '' Q false) -
      sInf ((fun y => payoff (playProb false w) (policyOf true y)) '' Q true)
    Integrable regret μ ∧ (∫ w, regret w ∂μ) ≤ r
    let possible := {r : ℝ | ∃ d : Rule, valid d ∧ trees d r}
    ∃ k l, B k ≤ X ∧ B l ≤ Y ∧
      (∀ u v, B u ≤ X → B v ≤ Y → R u v ≤ R k l) ∧
      valid unif ∧ trees unif (R k l) ∧
      (∀ d, valid d → ∀ r, trees d r → R k l ≤ r) ∧
      IsLeast possible (R k l) ∧ sInf possible = R k l := by
  exact Foundations.RadiusTrees.result Foundations.RadiusJoint.result Foundations.RadiusAverage.result
    Foundations.RadiusPath.result Foundations.RadiusOne.result Foundations.RadiusProduct.result H X Y hH μ


theorem privateRegret {Names : Type} :
    let Xplan := Names → ℝ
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
  exact Foundations.RegretExact.result (Names := Names) (regretRate (Names := Names)) playerTail

end AdaptiveFTRL
