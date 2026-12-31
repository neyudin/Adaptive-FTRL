import Mathlib

namespace AdaptiveFTRL.Foundations.PlayerPrivate
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 22000
open Finset MeasureTheory
open Real (log sqrt)
open scoped Classical

/- The lower premise is the full statement of PlayerKernel. A private rule
   chooses the two players' probabilities before the tree is specified.
   Each choice uses the seed, own private history and current menu path.
   The played realization mass is the product along the ancestor chain.
   For every kernel this reduction preserves each tape's probability and
   the sum of expected gains against each fixed feasible deviation. -/
theorem result (lower : ∀ (H T : ℕ) (_hT : 0 < T) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (a : Bool → ℕ → ℕ) (_root : ∀ i, a i 0 = 1)
    (_mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (_ok : allowed (fun i j => a i (j.val+1)))
    (player : Bool) (δ : ℝ) (_hd : 0 < δ) (_hd1 : δ ≤ 1/8),
    let cuts := (Icc 1 H).filter (fun h => 2 ≤ a player h ∧ (terminal = true → h = H))
    let score := fun h => ((H-h+1:ℕ):ℝ) *
      min (T:ℝ) (sqrt (((a player h:ℝ)-1)*T*log (1/δ)))
    let M := if ne : cuts.Nonempty then (cuts.image score).max' (ne.image score) else 0
    let _ε := M / (32 * (T:ℝ))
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
      let gain := fun c (x : D false → ℝ) (y : D true → ℝ)
          (b : (D false → ℝ) × (D true → ℝ)) =>
        if player then pay c x y - pay c x b.2 else pay c b.1 y - pay c x y
      ∃ (S : Type) (_ms : MeasurableSpace S) (μ : Measure S)
        (q : ∀ i, S → ℕ → Past → D i → ℝ),
        IsProbabilityMeasure μ ∧
        (∀ i s t, t < T → ∀ σ, q i s t σ ∈ U i) ∧
        ∀ c, valid c →
          let wt := fun s (x : Tape) => ∏ t : Fin T,
            prob c (q false s t.val (past t.val x)) (q true s t.val (past t.val x)) (x t)
          let regret := fun s (x : Tape) => sSup ((fun b => ∑ t : Fin T,
            gain c (q false s t.val (past t.val x)) (q true s t.val (past t.val x)) b)
            '' (U false ×ˢ U true))
          let risk := fun s => ∑ x, if M/32 < regret s x then wt s x else 0
          Integrable risk μ ∧ (∫ s, risk s ∂μ) ≤ δ
    (0 < M ↔ cuts.Nonempty) ∧
    (0 < M → (∃ h ∈ cuts, score h = M) ∧ ¬ feasible T))
    (H T : ℕ) (hH : 0 < H) (hT : 0 < T) (terminal pool : Bool)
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
  have liftPlans (H : ℕ) {N : Type} (nodes : ℕ → Finset N) (up : N → N)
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
        (β : ∀ i, D i → ℝ) :
        let menu := fun i x => univ.filter (fun e => own i e = x)
        let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
        let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                             ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
        (∀ i e, 0 ≤ β i e) → (∀ i x, ∑ e ∈ menu i x, β i e = 1) →
        ∃ q : ∀ i, D i → ℝ,
          (∀ i, q i ∈ U i) ∧
          (∀ i e, q i e = base i (q i) (own i e) * β i e) ∧
          (∀ i t, 0 < t → t ≤ H → ∀ z ∈ nodes t,
            q i (act i z) = ∏ j ∈ range t, β i (act i ((up^[t-(j+1)]) z))) ∧
          ∀ c : N → ℝ,
          let χ := Nat.rec (motive := fun _ => N → ℝ) c
            (fun _ prev z => prev (up z) * c z)
          let law := Nat.rec (motive := fun _ => N → ℝ) c
            (fun _ prev z => prev (up z) * β false (act false z) * β true (act true z) * c z)
          ∀ t, 0 < t → t ≤ H → ∀ z ∈ nodes t,
            χ t z * q false (act false z) * q true (act true z) = law t z ∧
            law t z = c ((up^[t]) z) * ∏ j ∈ range t,
              let y := (up^[t-(j+1)]) z
              β false (act false y) * β true (act true y) * c y := by
    intro menu base U nonneg total
    clear hmenu
    have compat (i) (u v : D i → ℝ) (x)
        (agree : ∀ a, dep i (own i a) < dep i x → u a = v a) : base i u x = base i v x := by
      unfold base
      cases hp : par i x with
      | none => rfl
      | some a => exact agree a (hpar i x a hp)
    have extend (i k) : ∃ v : D i → ℝ, (∀ e, 0 ≤ v e) ∧
        ∀ e, dep i (own i e) < k → v e = base i v (own i e) * β i e := by
      induction k with
      | zero => exact ⟨fun _ => 0,fun _ => le_rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
      | succ k ih =>
        obtain ⟨v,hv,fv⟩ := ih
        let w := fun a => if dep i (own i a) < k then v a
            else base i v (own i a) * β i a
        have old (a) (ha : dep i (own i a) < k) : w a = v a := if_pos ha
        refine ⟨w,?_,?_⟩
        · intro a
          unfold w
          split
          · exact hv a
          · refine mul_nonneg ?_ (nonneg i a)
            unfold base
            cases par i (own i a) with
            | none => exact zero_le_one
            | some e => exact hv e
        · intro a ha
          rw [compat i w v _ (fun b hb => old b (hb.trans_le (Nat.lt_succ_iff.mp ha)))]
          by_cases h : dep i (own i a) < k
          · exact (old _ h).trans (fv _ h)
          · exact if_neg h
    choose q hq recur using fun i => extend i H
    have step (i e) : q i e = base i (q i) (own i e) * β i e := recur i e (hdep i _)
    have feasible (i) : q i ∈ U i := by
      refine ⟨hq i,?_⟩
      intro x
      calc
        _ = ∑ e ∈ menu i x, base i (q i) x * β i e := by
          refine sum_congr rfl fun e he => ?_
          rw [step i e, (mem_filter.mp he).2]
        _ = _ := by rw [← mul_sum,total,mul_one]
    let m := fun i (t : ℕ) z => if t = 0 then (1:ℝ) else q i (act i z)
    have next (i t) (ht : t < H) (z) (hz : z ∈ nodes (t+1)) :
        m i (t+1) z = m i t (up z) * β i (act i z) := by
      unfold m
      rw [if_neg (Nat.succ_ne_zero t),step,hlegal t ht z hz i]
      unfold base
      rw [hrec t ht _ (hprev t ht z hz) i]
      split <;> rfl
    have unfoldPath (f : N → ℝ) (v : ℕ → N → ℝ)
        (hv : ∀ t < H, ∀ z ∈ nodes (t+1), v (t+1) z = v t (up z) * f z)
        (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
        v t z = v 0 ((up^[t]) z) * ∏ j ∈ range t, f ((up^[t-(j+1)]) z) := by
      induction t generalizing z with
      | zero => simp
      | succ t ih =>
        rw [hv t ht z hz,ih (by omega) _ (hprev t ht z hz),prod_range_succ,
          Nat.sub_self,Function.iterate_zero_apply,Function.iterate_succ_apply,mul_assoc]
        have eq : (∏ j ∈ range t, f ((up^[t-(j+1)]) (up z))) =
            ∏ j ∈ range t, f ((up^[t+1-(j+1)]) z) := by
          refine prod_congr rfl ?_
          intro j hj
          have h := mem_range.mp hj
          rw [show t+1-(j+1) = t-(j+1)+1 by omega,Function.iterate_succ_apply]
        rw [eq]
    refine ⟨q,feasible,step,?_,?_⟩
    · intro i t pos ht z hz
      have e := unfoldPath (fun n => β i (act i n)) (m i) (next i) t ht z hz
      simpa only [m,if_neg pos.ne',if_pos rfl,one_mul] using e
    intro c χ law t pos ht z hz
    have joint (s : ℕ) (hs : s ≤ H) (y) (hy : y ∈ nodes s) :
        χ s y * m false s y * m true s y = law s y := by
      induction s generalizing y with
      | zero =>
        change c y * (1:ℝ) * 1 = c y
        simp
      | succ s ih =>
        rw [next false s hs y hy,next true s hs y hy]
        change χ s (up y) * c y * _ * _ =
          law s (up y) * β false (act false y) * β true (act true y) * c y
        rw [← ih (by omega) _ (hprev s hs y hy)]
        ring
    constructor
    · simpa only [m,if_neg pos.ne'] using joint t ht z hz
    · apply unfoldPath (fun y => β false (act false y) * β true (act true y) * c y) law _ t ht z hz
      intro s _ y _
      change law s (up y) * β false (act false y) * β true (act true y) * c y =
        law s (up y) * (β false (act false y) * β true (act true y) * c y)
      ring
  intro cuts score M Name Path Obs localOK
  obtain ⟨eq,obstruction⟩ := lower H T hT terminal pool allowed a root mono ok player δ hd hd1
  refine ⟨eq,?_⟩
  intro positive
  obtain ⟨attain,fail⟩ := obstruction positive
  refine ⟨attain,?_⟩
  rintro ⟨S,ms,μ,move,pμ,win⟩
  apply fail
  intro N nodes up X D ft own obs act par dep hmenu hdep hpar hprev hlegal hrec cost hloss
    complement name hinj leaf₀ timed menu base U A mark sizes valid hasKernel Z Tape Past past
    χ prob reward pay gain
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
  obtain ⟨pn,ps,control⟩ := win nodes up X D own obs act par dep hmenu hdep hpar
    hprev hlegal hrec cost hloss complement name hinj leaf₀ timed sizes hasKernel
  have selectQ (s t σ) := liftPlans H nodes up X D own obs act par dep hmenu hdep hpar
    hprev hlegal hrec (strategy s t σ) (pn s t σ) (ps s t σ)
  choose q info using selectQ
  have agree (s t σ i) : q s t σ i = played i s t σ := by
    have chain (k : ℕ) (e : D i) (hk : dep i (own i e) < k) :
        q s t σ i e = mass s t σ i k e := by
      induction k generalizing e with
      | zero => omega
      | succ k ih =>
        rw [(info s t σ).2.1 i e]
        change base i (q s t σ i) (own i e) * strategy s t σ i e =
          base i (mass s t σ i k) (own i e) * strategy s t σ i e
        unfold base
        cases hp : par i (own i e) with
        | none => rfl
        | some b =>
          simp only [Option.elim_some]
          rw [ih b ((hpar i _ _ hp).trans_le (Nat.le_of_lt_succ hk))]
    exact funext fun e => chain H e (hdep i _)
  refine ⟨S,ms,μ,played,pμ,?_,?_⟩
  · intro i s t _ σ
    rw [← agree]
    exact (info s t σ).1 i
  intro c hc wt regret risk
  let pathProb := fun (β : ∀ i, D i → ℝ) (z : Z) =>
    c ((up^[H]) z.val) * ∏ j ∈ range H,
      let y := (up^[H-(j+1)]) z.val
      β false (act false y) * β true (act true y) * c y
  let w := fun s (x : Tape) => ∏ t : Fin T, pathProb (strategy s t.val (past t.val x)) (x t)
  have heq : wt = w := by
    funext s x
    unfold wt w
    apply prod_congr rfl
    intro t _
    have h := (info s t.val (past t.val x)).2.2.2 c H hH le_rfl (x t).val (x t).property
    rw [agree,agree] at h
    exact h.1.trans h.2
  unfold risk
  rw [heq]
  exact control c hc

end AdaptiveFTRL.Foundations.PlayerPrivate
