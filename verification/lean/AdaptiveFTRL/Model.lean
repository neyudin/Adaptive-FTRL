import AdaptiveFTRL.Reply
import AdaptiveFTRL.Explicit
import AdaptiveFTRL.Foundations.PrivateKernel
import AdaptiveFTRL.Foundations.KernelLower
import AdaptiveFTRL.Foundations.PrivateZero

/-!
# Private and full-observation learning rules

A private rule fixes its seed law and both players' maps before the choice of the game.
A stronger learner may see both trees and every terminal history. Its maps are fixed before
the chance kernel. These definitions use the same risk, based on the full deviation gap.
-/

namespace AdaptiveFTRL.Learning

open Finset Real MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

variable (H : ℕ) (terminal pool : Bool) (allowed : DepthProfile H → Prop) (ε δ : ℝ)

/-- A player sees the menus, actions and costs on its own path. Its deployment rule
returns the realization mass of a queried coordinate. -/
def PrivateOK (T : ℕ) :=
  ∃ (S : Type) (_ms : MeasurableSpace S) (μ : Measure S)
    (move : Bool → S → ℕ → (Fin T → Option (Observation H)) → Query → ℝ)
    (answer : Bool → S → (Fin T → Observation H) → Query → ℝ),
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

/-- A learner with a common history and access to both trees. -/
def FullOK (T : ℕ) :=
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

def budgets := {T | PrivateOK H terminal pool allowed ε δ T}

def minimax := sInf (budgets H terminal pool allowed ε δ)

variable {H terminal pool allowed ε δ} {T : ℕ}

theorem PrivateOK.full (hh : 0 < H) (h : PrivateOK H terminal pool allowed ε δ T) :
    FullOK H terminal pool allowed ε δ T :=
  Foundations.PrivateKernel.result H hh terminal pool allowed ε δ T h

theorem free (hh : 0 < H) (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (h : (∀ w, allowed w → ∀ i, w i ⟨H-1,by omega⟩ ≤ 1) ∨
      (∀ w, allowed w → ∀ i, ∑ j, w i j ≤ H)) :
    PrivateOK H terminal pool allowed ε δ 0 :=
  Foundations.PrivateZero.result H terminal pool allowed ε δ he hd hd' hh h

theorem FullOK.cut (h : FullOK H terminal pool allowed ε δ T)
    (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
    (mono : ∀ i t, t < H → a i t ≤ a i (t+1)) (ok : allowed (fun i j ↦ a i (j.val+1)))
    (player : Bool) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ H) (last : terminal = true → j = H)
    (two : 2 ≤ a player j) (small : ε ≤ ((H-j+1:ℕ):ℝ)/16) :
    ((a player j:ℝ)-1)*((H-j+1:ℕ):ℝ)^2 / (128*ε^2)*log (1/δ) ≤ (T:ℝ) :=
  Foundations.KernelLower.result H terminal pool allowed ε δ he hd hd' a root mono ok
    player j hj hj' last two small T h

end
end AdaptiveFTRL.Learning
