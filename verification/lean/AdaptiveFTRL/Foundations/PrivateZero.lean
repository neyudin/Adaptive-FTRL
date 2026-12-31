import Mathlib

namespace AdaptiveFTRL.Foundations.PrivateZero
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
open Finset MeasureTheory
open Real (log sqrt)
open scoped Classical

/- A single private rule suffices with no training if both players
   have terminal width at most one or if their total counts have no
   excess over H.  The width conditions can count pooled labels or
   ordinary actions.  Each admissible tree has zero gap for every
   feasible pair.  The recommendation depends only on the current
   query path, and the same function is used across all trees. -/
theorem result (H : ℕ) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) (_hd1 : δ < 1) (hH : 0 < H) :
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
    ((∀ w, allowed w → ∀ i, w i ⟨H-1,by omega⟩ ≤ 1) ∨
      (∀ w, allowed w → ∀ i, ∑ j, w i j ≤ H)) → localOK 0 := by
  have extendMenu {R : Type} (H : ℕ)
      (P : R → (ℕ → Option (Finset (ℕ × ℕ) × (ℕ × ℕ))) → ℝ → Prop)
      (single : ∀ r p x y, P r p x → P r p y → x = y) :
      let Name := ℕ × ℕ
      let Path := ℕ → Option (Finset Name × Name)
      ∃ move mass : R → Path → ℝ,
        ∀ {D X : Type} [Fintype D] (own : D → X) (par : X → Option D) (dep : X → ℕ)
        (name : D → Name)
        (hmenu : ∀ x, ∃ e, own e = x) (hdep : ∀ x, dep x < H)
        (hpar : ∀ x e, par x = some e → dep (own e) < dep x)
        (hinj : Function.Injective name) (r : R),
        let menu := fun x => univ.filter (fun e => own e = x)
        let base := fun (u : D → ℝ) x => (par x).elim (1:ℝ) u
        let U := {u : D → ℝ | (∀ e, 0 ≤ u e) ∧
                             ∀ x, (∑ e ∈ menu x, u e) = base u x}
        let ancestors := Nat.rec (motive := fun _ => D → Option D)
          (fun e => some e) (fun _ prev e => (prev e).bind (fun a => par (own a)))
        let query := fun e n => (ancestors n e).map
          (fun a => ((menu (own a)).image name,name a))
        let play := fun (u : D → ℝ) e =>
          if base u (own e) = 0 then 1 / ((menu (own e)).card:ℝ) else u e / base u (own e)
        (∀ e, 0 ≤ move r (query e)) ∧
        (∀ x, ∑ e ∈ menu x, move r (query e) = 1) ∧
        (fun e => mass r (query e)) ∈ U ∧
        ∀ u ∈ U, (∀ e, P r (query e) (play u e)) →
          ∀ e, move r (query e) = play u e ∧ mass r (query e) = u e := by
    intro Name Path
    let raw := fun r p => if h : ∃ x, P r p x then h.choose else 0
    let tryMenu := fun r (p : Path) (A : Finset Name) a =>
      raw r (Function.update p 0 (some (A,a)))
    let ok := fun (A : Finset Name) (v : Name → ℝ) =>
      (∀ a ∈ A, 0 ≤ v a) ∧ ∑ a ∈ A, v a = 1
    let move := fun r (p : Path) => (p 0).elim (0:ℝ) (fun info =>
      if ok info.1 (tryMenu r p info.1) then tryMenu r p info.1 info.2
      else 1 / (info.1.card:ℝ))
    let weight := fun r => Nat.rec (motive := fun _ => Path → ℝ)
      (fun _ => 1) (fun _ prev p =>
        if p 0 = none then 1 else move r p * prev (fun n => p (n+1)))
    refine ⟨move,fun r => weight r H,?_⟩
    intro D X ft own par dep name hmenu hdep hpar hinj r menu base U ancestors query play
    have pos (x) : 0 < (menu x).card := by
      obtain ⟨e,he⟩ := hmenu x
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    have invsum (x) : ∑ _e ∈ menu x, 1 / ((menu x).card:ℝ) = 1 := by
      rw [sum_const,nsmul_eq_mul,one_div,mul_inv_cancel₀]
      exact_mod_cast (pos x).ne'
    let A := fun x => (menu x).image name
    have zero (e) : query e 0 = some (A (own e),name e) := rfl
    have anc (e : D) (n) : ancestors (n+1) e =
        (par (own e)).bind (ancestors n) := by
      induction n with
      | zero => change par (own e) = (par (own e)).bind (fun a => some a)
                cases par (own e) <;> rfl
      | succ n ih =>
        change (ancestors (n+1) e).bind _ = _
        rw [ih]
        cases par (own e) <;> rfl
    have alter (e f : D) (he : own f = own e) :
        Function.update (query e) 0 (some (A (own e),name f)) = query f := by
      funext j
      cases j with
      | zero => rw [Function.update_self,zero,he]
      | succ j =>
        rw [Function.update_of_ne (Nat.succ_ne_zero _)]
        unfold query
        rw [anc,anc,he]
    let init := fun e => raw r (query e)
    let valid := fun x => (∀ e ∈ menu x, 0 ≤ init e) ∧ ∑ e ∈ menu x, init e = 1
    have checked (e : D) : ok (A (own e)) (tryMenu r (query e) (A (own e))) ↔ valid (own e) := by
      let x := own e
      let v := tryMenu r (query e) (A x)
      have alt (f) (hf : f ∈ menu x) : v (name f) = init f := by
        unfold v tryMenu init x
        rw [alter e f (mem_filter.mp hf).2]
      have sums : ∑ a ∈ A x, v a = ∑ f ∈ menu x, init f := by
        unfold A
        rw [sum_image hinj.injOn]
        exact sum_congr rfl alt
      change ((∀ a ∈ A x, 0 ≤ v a) ∧ ∑ a ∈ A x, v a = 1) ↔ _
      rw [sums]
      refine and_congr_left' ?_
      constructor
      · intro h f hf
        rw [← alt f hf]
        exact h (name f) (mem_image_of_mem name hf)
      · intro h a ha
        obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
        exact (alt f hf).symm ▸ h f hf
    let b := fun e => move r (query e)
    have cond (e : D) : b e = if valid (own e) then init e else
        1 / ((menu (own e)).card:ℝ) := by
      unfold b move
      rw [zero]
      change (if ok (A (own e)) (tryMenu r (query e) (A (own e))) then
        tryMenu r (query e) (A (own e)) (name e) else 1 / ((A (own e)).card:ℝ)) = _
      by_cases v : valid (own e)
      · rw [if_pos ((checked e).mpr v),if_pos v]
        unfold tryMenu init
        rw [alter e e rfl]
      · rw [if_neg (mt (checked e).mp v),if_neg v,
          show (A (own e)).card = (menu (own e)).card from card_image_of_injective _ hinj]
    have nn (e) : 0 ≤ b e := by
      rw [cond]
      split
      · rename_i h
        exact h.1 _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      · positivity
    have total (x) : ∑ e ∈ menu x, b e = 1 := by
      by_cases v : valid x
      · refine (sum_congr rfl ?_).trans v.2
        intro e he
        rw [cond,(mem_filter.mp he).2,if_pos v]
      · refine (sum_congr rfl ?_).trans (invsum x)
        intro e he
        rw [cond,(mem_filter.mp he).2,if_neg v]
    let q := fun e => weight r H (query e)
    have noneweight (p : Path) (hn : p 0 = none) (n : ℕ) : weight r n p = 1 := by
      cases n with
      | zero => rfl
      | succ n =>
        change (if p 0 = none then 1 else _) = _
        rw [if_pos hn]
    have recEq (e : D) (n) : weight r (n+1) (query e) =
        b e * base (fun f => weight r n (query f)) (own e) := by
      change (if query e 0 = none then 1 else move r (query e) *
        weight r n (fun j => query e (j+1))) = _
      rw [if_neg (by rw [zero]; simp)]
      unfold b base
      congr 1
      cases he : par (own e) with
      | none =>
        apply noneweight
        unfold query
        rw [anc,he]
        rfl
      | some a =>
        have tails : (fun j => query e (j+1)) = query a := by
          funext j
          unfold query
          rw [anc,he]
          rfl
        rw [tails]
        rfl
    have stable (n) (e : D) (lt : dep (own e) < n) :
        ∀ k, dep (own e) < k → weight r n (query e) = weight r k (query e) := by
      induction n generalizing e with
      | zero => omega
      | succ n ih =>
        intro k hk
        cases k with
        | zero => omega
        | succ k =>
          rw [recEq,recEq]
          unfold base
          cases hh : par (own e) with
          | none => rfl
          | some a =>
            have ha := hpar _ _ hh
            exact congrArg (b e * ·) (ih a (by omega) k (by omega))
    have recur (e) : q e = b e * base q (own e) := by
      exact (stable H e (hdep _) (H+1) (by have := hdep (own e); omega)).trans (recEq e H)
    have qpos (n) (e : D) (lt : dep (own e) < n) : 0 ≤ q e := by
      induction n generalizing e with
      | zero => omega
      | succ n ih =>
        rw [recur]
        refine mul_nonneg (nn e) ?_
        unfold base
        cases he : par (own e) with
        | none => exact zero_le_one
        | some a => exact ih a (lt_of_lt_of_le (hpar _ _ he) (Nat.le_of_lt_succ lt))
    have qok : q ∈ U := by
      refine ⟨fun e => qpos H e (hdep _),?_⟩
      intro x
      calc
        ∑ e ∈ menu x, q e = ∑ e ∈ menu x, b e * base q x := by
          apply sum_congr rfl
          intro e he
          rw [recur,(mem_filter.mp he).2]
        _ = base q x := by rw [← sum_mul,total,one_mul]
    refine ⟨nn,total,qok,?_⟩
    intro u hu req
    have prescribed (e) : init e = play u e := by
      have hex : ∃ a, P r (query e) a := ⟨_,req e⟩
      unfold init raw
      rw [dif_pos hex]
      exact single _ _ _ _ hex.choose_spec (req e)
    have bn (x) : 0 ≤ base u x := by
      rw [← hu.2 x]
      exact sum_nonneg (fun e _ => hu.1 e)
    have isValid (x) : valid x := by
      constructor
      · intro e _
        rw [prescribed]
        unfold play
        split
        · positivity
        · exact div_nonneg (hu.1 _) (bn _)
      · by_cases eq : base u x = 0
        · refine (sum_congr rfl ?_).trans (invsum x)
          intro e he
          rw [prescribed]
          unfold play
          rw [(mem_filter.mp he).2,if_pos eq]
        · calc
            ∑ e ∈ menu x, init e = ∑ e ∈ menu x, u e / base u x := by
              refine sum_congr rfl ?_
              intro e he
              rw [prescribed]
              unfold play
              rw [(mem_filter.mp he).2,if_neg eq]
            _ = 1 := by rw [← sum_div,hu.2 x,div_self eq]
    have beh (e) : b e = play u e := by rw [cond,if_pos (isValid _),prescribed]
    have urec (e) : u e = b e * base u (own e) := by
      rw [beh]
      unfold play
      by_cases eq : base u (own e) = 0
      · rw [if_pos eq,eq,mul_zero]
        have h := single_le_sum (f:=u) (fun f _ => hu.1 f)
          (show e ∈ menu (own e) from mem_filter.mpr ⟨mem_univ _,rfl⟩)
        exact le_antisymm (h.trans (hu.2 _ ▸ eq.le : (∑ f ∈ menu (own e), u f) ≤ 0)) (hu.1 e)
      · rw [if_neg eq,div_mul_cancel₀ _ eq]
    have agree (n) (e : D) (lt : dep (own e) < n) : q e = u e := by
      induction n generalizing e with
      | zero => omega
      | succ n ih =>
        rw [recur,urec]
        unfold base
        cases he : par (own e) with
        | none => rfl
        | some a =>
          exact congrArg (b e * ·) (ih a (lt_of_lt_of_le (hpar _ _ he) (Nat.le_of_lt_succ lt)))
    exact fun e => ⟨beh e,agree H e (hdep _)⟩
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
  intro Name Path Obs localOK cap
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
      let w := fun j : Fin H =>
        ((A i j.val).image (fun e => mark i (labKey i e))).card
      rcases cap with last | cap
      · have final := last _ (ok L rule mass) i
        simpa only [labKey,A,Nat.sub_add_cancel hH] using final
      have total : ∑ j, w j ≤ H := cap _ (ok L rule mass) i
      have levels (r : ℕ) (hr : r ≤ H) : (nodes (H-r)).Nonempty := by
        induction r with
        | zero => exact ⟨leaf₀.val,leaf₀.property⟩
        | succ r ih =>
          obtain ⟨z,hz⟩ := ih (by omega)
          rw [show H-r = H-(r+1)+1 by omega] at hz
          exact ⟨up z,hprev (H-(r+1)) (by omega) z hz⟩
      have pos (j : Fin H) : 1 ≤ w j := by
        have h := levels (H - (j.val+1)) (by omega)
        rw [show H - (H - (j.val+1)) = j.val+1 by omega] at h
        obtain ⟨z,hz⟩ := h
        exact Finset.card_pos.mpr ⟨_,mem_image_of_mem _ (mem_image_of_mem _ hz)⟩
      have small (j : Fin H) : w j ≤ 1 := by
        by_contra! h
        have larger : (∑ _ : Fin H, (1 : ℕ)) < ∑ t, w t :=
          Finset.sum_lt_sum (fun t _ => pos t) ⟨j,mem_univ _,h⟩
        have := larger.trans_le total
        simp at this
      simpa only [w,labKey,A,Nat.sub_add_cancel hH] using small ⟨H-1,by omega⟩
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

  obtain ⟨move,mass,fit⟩ := extendMenu (R := Unit) H (fun _ _ _ => False)
    (fun _ _ _ _ h => False.elim h)
  refine ⟨Unit,inferInstance,Measure.dirac (),fun _ _ _ _ => move (),
    fun _ _ _ => mass (),by infer_instance,?_⟩
  intro N nodes up X D inst own obs act par dep hmenu hdep hpar hprev hlegal hrec cost hloss
    complement name hinj leaf₀ stg menu base U A mark ok valid existence Z Tape Past past
    χ prob reward pay gap record ancestors query strategy ans
  have good (i) := fit (own i) (par i) (dep i) (name i) (hmenu i) (hdep i) (hpar i) (hinj i) ()
  have legal (i s x) : ans i s x ∈ U i := (good i).2.2.1
  refine ⟨fun _ _ _ i => (good i).1,fun _ _ _ i => (good i).2.1,legal,?_⟩
  intro c hc pathProb wt risk
  have eq := universal nodes up X D own obs act par dep hmenu hdep hpar hprev hlegal hrec cost hloss
    complement name hinj leaf₀ stg ok existence c hc
  have no (s x) : ¬ ε < gap c (ans false s x) (ans true s x) := by
    have zero : gap c (ans false s x) (ans true s x) = 0 := eq _ (legal false s x) _ (legal true s x)
    rw [zero]
    exact not_lt_of_ge he.le
  have none : risk = fun _ => 0 := by
    funext s
    simp only [risk,if_neg (no s _),sum_const_zero]
  rw [none]
  refine ⟨integrable_const _,?_⟩
  rw [integral_zero]
  exact hδ.le

end AdaptiveFTRL.Foundations.PrivateZero
