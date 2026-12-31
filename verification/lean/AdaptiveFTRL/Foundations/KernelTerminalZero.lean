import Mathlib

namespace AdaptiveFTRL.Foundations.KernelTerminalZero
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
open Finset MeasureTheory
open Real (log sqrt)
open scoped Classical

/- At most one label at the terminal stage, for each player, implies
   a zero best-response gap for every pair of realization plans. Both
   ordinary and pooled labels are allowed. Each realization mass is
   constant across leaves for a fixed player. Normalization then makes
   the product of those two constants independent of both plans. This
   argument needs no restrictions on the earlier stage rewards. Uniform
   play is a feasible rule even when the episode count is zero. -/
theorem result (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (_hd1 : δ < 1) (hH : 0 < H) :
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
      ∀ c, valid c → ∀ x ∈ U false, ∀ y ∈ U true, gap c x y = 0 := by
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
  intro feasible cap
  refine And.symm ?_
  have universal :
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
      let χ := fun c : N → ℝ => Nat.rec (motive := fun _ => N → ℝ) c
        (fun _ prev z => prev (up z) * c z)
      let prob := fun c (x : D false → ℝ) (y : D true → ℝ) (z : Z) =>
        χ c H z.val * x (act false z.val) * y (act true z.val)
      let reward := fun y : Z => ∑ j : Fin H, cost true ((up^[H-(j.val+1)]) y.val)
      let pay := fun c x y => ∑ z : Z, prob c x y z * reward z
      let gap := fun c x y =>
        sSup ((fun v => pay c v y) '' U false) - sInf (pay c x '' U true)
      ∀ c, valid c → ∀ x ∈ U false, ∀ y ∈ U true, gap c x y = 0 := by
    intro N nodes up X D inst own obs act par dep hmenu hdep hpar hprev hlegal hrec cost hloss
      complement name hinj leaf₀ stg menu base U A mark ok valid existence Z χ prob reward pay gap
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
    let labKey := fun i e => if pool then L i e else some e
    have one (i) : (((nodes H).image (act i)).image (fun e => mark i (labKey i e))).card ≤ 1 := by
      have width := cap _ (ok L rule mass) i
      simpa only [labKey,A,Nat.sub_add_cancel hH] using width
    have across (i) x (hx : x ∈ U i) (z : Z) : x (act i z.val) = x (act i leaf₀.val) := by
      have mem (y : Z) : mark i (labKey i (act i y.val)) ∈
          (((nodes H).image (act i)).image (fun e => mark i (labKey i e))) :=
        mem_image_of_mem _ (mem_image_of_mem _ y.property)
      have ee := congrFun (Finset.card_le_one.mp (one i) _ (mem z) _ (mem leaf₀)) i
      have eq : labKey i (act i z.val) = labKey i (act i leaf₀.val) := by
        simpa only [mark, Function.update_self] using ee
      have repr (e) : (labKey i e).elim (1:ℝ) x = x e := by
        unfold labKey
        split
        · exact mass i _ hx e
        · rfl
      exact (repr _).symm.trans ((congrArg (fun a : Option (D i) => a.elim (1:ℝ) x) eq).trans (repr _))
    intro c hc x hx y hy
    let W := ∑ z : Z, χ c H z.val
    let M := fun (u : D false → ℝ) (v : D true → ℝ) => u (act false leaf₀.val) * v (act true leaf₀.val)
    have readout (u) (hu : u ∈ U false) (v) (hv : v ∈ U true) (z : Z) :
        prob c u v z = χ c H z.val * M u v := by
      unfold prob M
      rw [across _ _ hu z,across _ _ hv z,mul_assoc]
    have norm (u) (hu : u ∈ U false) (v) (hv : v ∈ U true) : W * M u v = 1 := by
      have h : ∑ z : Z, prob c u v z = 1 :=
        (law H hH nodes up X D own obs act par dep hmenu hdep hpar hprev hlegal hrec
          c hc.1 hc.2.1 hc.2.2).2 _ hu _ hv
      unfold W
      rw [sum_mul]
      simpa only [readout u hu v hv] using h
    have wn : W ≠ 0 := by
      intro wz
      have fail := norm x hx y hy
      rw [wz,zero_mul] at fail
      exact zero_ne_one fail
    have same (u) (hu : u ∈ U false) (v) (hv : v ∈ U true) : pay c u v = pay c x y := by
      have eq : M u v = M x y := mul_left_cancel₀ wn ((norm u hu v hv).trans (norm x hx y hy).symm)
      unfold pay
      apply sum_congr rfl
      intro z _
      rw [readout u hu v hv,readout x hx y hy,eq]
    have row : IsGreatest ((fun v => pay c v y) '' U false) (pay c x y) := by
      refine ⟨⟨x,hx,rfl⟩,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact (same u hu y hy).le
    have col : IsLeast (pay c x '' U true) (pay c x y) := by
      refine ⟨⟨y,hy,rfl⟩,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      exact (same x hx v hv).ge
    unfold gap
    rw [row.csSup_eq,col.csInf_eq,sub_self]

  refine ⟨universal,?_⟩
  intro N nodes up X D inst own obs act par dep hmenu hdep hpar hprev hlegal hrec cost hloss
    complement name hinj leaf₀ stg menu base U A mark ok valid existence Z Tape Past past χ prob reward pay gap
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
  -- Solve the uniform flow equations in increasing order of depth.
  have uniform (i) : ∃ v, v ∈ U i := by
    have grow (k : ℕ) : ∃ v : D i → ℝ, (∀ e, 0 ≤ v e) ∧
        ∀ e, dep i (own i e) < k → v e = base i v (own i e) / (menu i (own i e)).card := by
      induction k with
      | zero => exact ⟨fun _ => 0,fun _ => le_rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
      | succ k ih =>
        obtain ⟨v,hv,fv⟩ := ih
        let w := fun a => if dep i (own i a) < k then v a
            else base i v (own i a) / (menu i (own i a)).card
        have old (a) (ha : dep i (own i a) < k) : w a = v a := if_pos ha
        refine ⟨w,?_,?_⟩
        · intro a
          unfold w
          split
          · exact hv a
          · exact div_nonneg (mpos i v hv _) (size i _).le
        · intro a ha
          rw [compat i w v _ (fun b hb => old b (hb.trans_le (Nat.lt_succ_iff.mp ha)))]
          by_cases h : dep i (own i a) < k
          · exact (old _ h).trans (fv _ h)
          · exact if_neg h
    obtain ⟨v,hv,fv⟩ := grow H
    refine ⟨v,hv,?_⟩
    · intro x
      calc
        _ = ∑ _e ∈ menu i x, base i v x / (menu i x).card := by
          refine sum_congr rfl fun a ha => ?_
          rw [fv a (hdep i _),(mem i x a).mp ha]
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size i x).ne']

  choose p hp using uniform
  have eq := universal nodes up X D own obs act par dep hmenu hdep hpar hprev hlegal hrec cost hloss
    complement name hinj leaf₀ stg ok existence
  refine ⟨Unit,inferInstance,Measure.dirac (),fun i _ _ _ => p i,fun i _ _ => p i, by infer_instance,
    fun i _ _ _ _ => hp i, fun i _ _ => hp i,?_⟩
  intro c hc wt risk
  have zero : gap c (p false) (p true) = 0 := eq c hc _ (hp false) _ (hp true)
  have no : ¬ ε < gap c (p false) (p true) := by rw [zero]; exact not_lt_of_ge he.le
  have none : risk = fun _ => 0 := by
    funext s
    simp only [risk,if_neg no,sum_const_zero]
  rw [none]
  refine ⟨integrable_const _,?_⟩
  rw [integral_zero]
  exact hδ.le

end AdaptiveFTRL.Foundations.KernelTerminalZero
