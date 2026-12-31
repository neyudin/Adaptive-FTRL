import Mathlib

namespace AdaptiveFTRL.Foundations.PrivateRisk
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 11000
open Finset
open scoped Classical

/- The behavioral probabilities and recommendations need agree with
   the reference plans only on histories of positive probability.
   Both complete tape laws, including impossible histories, are then
   equal. In particular the private play has the same risk. -/
theorem result (H : ℕ) (hH : 0 < H) {N : Type} (nodes : ℕ → Finset N) (up : N → N)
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
    (leaf₀ : ↥(nodes H)) (T : ℕ) (ε δ : ℝ)
    (gap : (D false → ℝ) → (D true → ℝ) → ℝ) :
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
    let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
    let Z := ↥(nodes H)
    let Tape := Fin T → Z
    let Past := Fin T → Option Z
    let past := fun (t : ℕ) (x : Tape) (j : Fin T) => if j.val < t then some (x j) else none
    let χ := Nat.rec (motive := fun _ => N → ℝ) c
      (fun _ prev z => prev (up z) * c z)
    let prob := fun (x : D false → ℝ) (y : D true → ℝ) (z : Z) =>
      χ H z.val * x (act false z.val) * y (act true z.val)
    ∀ p : ∀ i, ℕ → Past → D i → ℝ,
    (∀ i t, t < T → ∀ σ, p i t σ ∈ U i) →
    let avg := fun i (x : Tape) => ∑ t : Fin T, (T:ℝ)⁻¹ • p i t.val (past t.val x)
    let wt := fun x : Tape => ∏ t : Fin T,
      prob (p false t.val (past t.val x)) (p true t.val (past t.val x)) (x t)
    (∑ ω : {x : Tape // 0 < wt x},
      if ε < gap (avg false ω.val) (avg true ω.val) then wt ω.val else 0) ≤ δ →
    ∀ (strategy : ℕ → Past → ∀ i, D i → ℝ) (ans : ∀ i, Tape → D i → ℝ),
    (∀ t σ i e, 0 ≤ strategy t σ i e) →
    (∀ t σ i a, ∑ e ∈ menu i a, strategy t σ i e = 1) →
    let play := fun i (u : D i → ℝ) e =>
      if base i u (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ) else u e / base i u (own i e)
    (∀ x, 0 < wt x → ∀ t < T, ∀ i e, strategy t (past t x) i e = play i (p i t (past t x)) e) →
    (∀ i x, 0 < wt x → ans i x = avg i x) →
    let pathProb := fun (β : ∀ i, D i → ℝ) (z : Z) =>
      c ((up^[H]) z.val) * ∏ j ∈ range H,
        let y := (up^[H-(j+1)]) z.val
        β false (act false y) * β true (act true y) * c y
    let weight := fun x : Tape => ∏ t : Fin T, pathProb (strategy t.val (past t.val x)) (x t)
    (∑ x, if ε < gap (ans false x) (ans true x) then weight x else 0) ≤ δ := by
  have leafLaw (H : ℕ) (hH : 0 < H) {N : Type} (nodes : ℕ → Finset N) (up : N → N)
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
  have liftBehavior (H : ℕ) {N : Type} (nodes : ℕ → Finset N) (up : N → N)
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
  have transfer {W : Type} [Fintype W] (p q : W → ℝ) (bad bad' : W → Prop)
      (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
      (sp : ∑ w, p w = 1) (sq : ∑ w, q w = 1)
      (wt : ∀ w, 0 < p w → q w = p w)
      (same : ∀ w, 0 < p w → (bad' w ↔ bad w)) :
      q = p ∧ (∑ w, if bad' w then q w else 0) = ∑ w, if bad w then p w else 0 := by
    have le (w) : p w ≤ q w := by
      rcases (hp w).eq_or_lt with h|h
      · exact h ▸ hq w
      · exact (wt w h).symm.le
    have eq : q = p := by
      funext w
      by_contra ne
      have lt := lt_of_le_of_ne (le w) (Ne.symm ne)
      have h := sum_lt_sum (s := univ) (fun u _ => le u) ⟨w,mem_univ w,lt⟩
      exact (ne_of_lt h) (sp.trans sq.symm)
    refine ⟨eq,?_⟩
    rw [eq]
    apply sum_congr rfl
    intro w _
    rcases (hp w).eq_or_lt with h|h
    · simp [← h]
    · rw [same w h]
  intro menu base U Z Tape Past past χ prob p valid avg wt accurate strategy ans
    nonneg total play action output pathProb weight
  let _ : Nonempty Z := ⟨leaf₀⟩
  have law₀ := leafLaw H hH nodes up X D own obs act par dep hmenu hdep hpar hprev hlegal hrec
    c hc init kernel
  have nn (x) (hx : x ∈ U false) (y) (hy : y ∈ U true) (z : Z) : 0 ≤ prob x y z :=
    mul_nonneg (mul_nonneg (law₀.1 z.val) (hx.1 _)) (hy.1 _)
  have norm (x) (hx : x ∈ U false) (y) (hy : y ∈ U true) : ∑ z : Z, prob x y z = 1 :=
    law₀.2 x hx y hy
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
  let run := fun (p : ∀ i, ℕ → Past → D i → ℝ) (x : Tape) =>
    ∏ t : Fin T, prob (p false t.val (past t.val x)) (p true t.val (past t.val x)) (x t)
  have law (p : ∀ i, ℕ → Past → D i → ℝ)
      (good : ∀ i t, t < T → ∀ σ, p i t σ ∈ U i) :
      (∀ x, 0 ≤ run p x) ∧ ∑ x, run p x = 1 := by
    constructor
    · intro x
      exact prod_nonneg (fun t _ => nn _ (good false _ t.isLt _) _ (good true _ t.isLt _) _)
    · refine productMass T (fun t x =>
        prob (p false t.val (past t.val x)) (p true t.val (past t.val x))) ?_ ?_
      · intro t x
        exact norm _ (good false _ t.isLt _) _ (good true _ t.isLt _)
      · intro t x y h
        have eq : past t.val x = past t.val y := by
          funext j
          by_cases hj : j.val < t.val
          · simp only [past,hj,if_true,h j hj]
          · simp [past,hj]
        rw [eq]
  have liftAll (t σ) := liftBehavior H nodes up X D own obs act par dep hmenu hdep hpar hprev
    hlegal hrec (strategy t σ) (nonneg t σ) (total t σ)
  choose q info using liftAll
  let b := fun i t σ => q t σ i
  have validB (i t) (_ : t < T) (σ) : b i t σ ∈ U i := (info t σ).1 i
  have weightEq : weight = run b := by
    funext x
    unfold weight run
    apply prod_congr rfl
    intro t _
    have h := (info t.val (past t.val x)).2.2.2 c H hH le_rfl (x t).val (x t).property
    exact (h.1.trans h.2).symm
  have lawP : (∀ x, 0 ≤ wt x) ∧ ∑ x, wt x = 1 := law p valid
  have lawB : (∀ x, 0 ≤ weight x) ∧ ∑ x, weight x = 1 := weightEq.symm ▸ law b validB
  have flow (i) (v) (hv : v ∈ U i) (e) : v e = base i v (own i e) * play i v e := by
    have le : v e ≤ base i v (own i e) := by
      rw [← hv.2]
      exact single_le_sum (f:=v) (fun d _ => hv.1 d) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    unfold play
    by_cases h : base i v (own i e) = 0
    · rw [if_pos h,h,zero_mul]
      exact le_antisymm (le.trans_eq h) (hv.1 e)
    · rw [if_neg h,mul_div_cancel₀ _ h]
  have agrees (x) (hx : 0 < wt x) : weight x = wt x := by
    rw [weightEq]
    unfold run wt
    apply prod_congr rfl
    intro t _
    have equal (i) : b i t.val (past t.val x) = p i t.val (past t.val x) := by
      let v := p i t.val (past t.val x)
      let w := b i t.val (past t.val x)
      have recW (e) : w e = base i w (own i e) * play i v e := by
        rw [← show strategy t.val (past t.val x) i e = play i v e from action x hx _ t.isLt i e]
        exact (info t.val (past t.val x)).2.1 i e
      have recV (e) : v e = base i v (own i e) * play i v e := flow i v (valid i _ t.isLt _) e
      have ind (n : ℕ) : ∀ e, dep i (own i e) < n → w e = v e := by
        induction n with
        | zero => intro e he; exact False.elim (Nat.not_lt_zero _ he)
        | succ n ih =>
          intro e he
          have same : base i w (own i e) = base i v (own i e) := by
            unfold base
            cases h : par i (own i e) with
            | none => rfl
            | some a => exact ih a ((hpar i _ _ h).trans_le (Nat.le_of_lt_succ he))
          exact (recW e).trans ((congrArg (fun z => z * play i v e) same).trans (recV e).symm)
      funext e
      exact ind H e (hdep i _)
    rw [equal false,equal true]
  obtain ⟨_,eq⟩ := transfer wt weight
    (fun x => ε < gap (avg false x) (avg true x))
    (fun x => ε < gap (ans false x) (ans true x))
    lawP.1 lawB.1 lawP.2 lawB.2 agrees
    (by intro x hx; rw [output false x hx,output true x hx])
  rw [eq,← Fintype.sum_subtype_add_sum_subtype (fun x => 0 < wt x)]
  have zero : (∑ x : {x : Tape // ¬0 < wt x},
      if ε < gap (avg false x.val) (avg true x.val) then wt x.val else 0) = 0 := by
    apply sum_eq_zero
    intro x _
    rw [le_antisymm (le_of_not_gt x.property) (lawP.1 x.val)]
    simp
  rw [zero,add_zero]
  exact accurate

end AdaptiveFTRL.Foundations.PrivateRisk
