import Mathlib

namespace AdaptiveFTRL.Foundations.KernelRegret
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
open Finset MeasureTheory
open Real (log sqrt)
open scoped Classical

/- Fixed-budget consequence of the full-tree lower bound. The threshold is
   the maximum cumulative rate for one player's profile, divided by 32T.
   The performance test concerns the joint gap of arbitrary recommended
   plans and includes averaged plans. The terminal test restricts the
   maximizing depth to the last stage. -/
theorem result (lower : ∀ (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (_he : 0 < ε) (_hδ : 0 < δ) (_hd1 : δ ≤ 1/8),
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
    ∀ (a : Bool → ℕ → ℕ) (_root : ∀ i, a i 0 = 1)
      (_mono : ∀ i t, t < H → a i t ≤ a i (t+1)),
    allowed (fun i j => a i (j.val+1)) →
    ∀ (player : Bool) (h : ℕ), 1 ≤ h → h ≤ H → (terminal = true → h = H) →
      2 ≤ a player h → ε ≤ ((H-h+1:ℕ):ℝ)/16 →
    ∀ T, feasible T →
      ((a player h:ℝ)-1)*((H-h+1:ℕ):ℝ)^2 / (128*ε^2)*log (1/δ) ≤ (T:ℝ))
    (H T : ℕ) (hT : 0 < T) (terminal pool : Bool)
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
  intro cuts score M ε feasible
  have tpos : (0:ℝ) < T := by exact_mod_cast hT
  have logs : 0 < log (1/δ) :=
    Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith only [hd1]))
  have positive (h : ℕ) (hh : h ∈ cuts) : 0 < score h := by
    have width : (2:ℝ) ≤ a player h := by exact_mod_cast (mem_filter.mp hh).2.1
    have w : 0 < (a player h:ℝ)-1 := by linarith only [width]
    unfold score
    positivity
  have attained (ne : cuts.Nonempty) : ∃ h ∈ cuts, score h = M := by
    unfold M
    rw [dif_pos ne]
    exact mem_image.mp (Finset.max'_mem _ _)
  have iffM : 0 < M ↔ cuts.Nonempty := by
    constructor
    · intro pos
      by_contra empty
      rw [show M = 0 by unfold M; rw [dif_neg empty]] at pos
      exact lt_irrefl _ pos
    · intro ne
      obtain ⟨h,hh,eq⟩ := attained ne
      exact eq ▸ positive h hh
  refine ⟨iffM,fun pos => ⟨attained (iffM.mp pos),?_⟩⟩
  obtain ⟨h,hh,eq⟩ := attained (iffM.mp pos)
  obtain ⟨bounds,width,last⟩ := mem_filter.mp hh
  obtain ⟨h1,hH⟩ := mem_Icc.mp bounds
  let d : ℝ := ((H-h+1:ℕ):ℝ)
  let A : ℝ := (a player h:ℝ)-1
  let y := min (T:ℝ) (sqrt (A*T*log (1/δ)))
  have dpos : 0 < d := by unfold d; positivity
  have Apos : 0 < A := by
    have w : (2:ℝ) ≤ a player h := by exact_mod_cast width
    unfold A
    linarith only [w]
  have ypos : 0 < y := by unfold y; positivity
  have yT : y ≤ T := min_le_left _ _
  have ys : y ^ 2 ≤ A * T * log (1/δ) := by
    have r := pow_le_pow_left₀ ypos.le (show y ≤ sqrt (A*T*log (1/δ)) from min_le_right _ _) 2
    rwa [Real.sq_sqrt (by positivity)] at r
  have ep : 0 < ε := by unfold ε; positivity
  have scaled : ε * (32 * (T:ℝ)) = d * y := by
    unfold ε
    rw [div_mul_cancel₀ _ (by positivity)]
    exact eq.symm
  have small : ε ≤ d / 16 := by
    have q := mul_le_mul_of_nonneg_left yT dpos.le
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 32*T by positivity)).mp
    rw [scaled]
    linarith only [q,mul_pos dpos tpos]
  intro feasibleT
  have need : A * d ^ 2 / (128 * ε ^ 2) * log (1/δ) ≤ (T:ℝ) :=
    lower H terminal pool allowed ε δ ep hd hd1
      a root mono ok player h h1 hH last width small T feasibleT
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at need
  have lhs := mul_le_mul_of_nonneg_left ys (sq_nonneg d)
  have rhs := mul_le_mul_of_nonneg_right need tpos.le
  have eq2 := congrArg (fun z : ℝ => z^2) scaled
  linarith only [lhs,rhs,eq2,sq_pos_of_pos (mul_pos dpos ypos)]

end AdaptiveFTRL.Foundations.KernelRegret
