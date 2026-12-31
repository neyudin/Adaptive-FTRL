import Mathlib

namespace AdaptiveFTRL.Foundations.PrivatePlay
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 22000
open Finset Real Filter Topology
open scoped Classical

/- Private execution of Algorithm 1 for the game of GameGuarantee.lean.
   We construct both players' plans and counts for every admissible game.
   Plans at time t depend only on a player's own labels and losses before t.
   Existence is by minimization on the projected flow polytopes. The minimizer
   can be selected using the polytope, so this construction alone does not
   establish independence from the unobserved part of the tree. -/

theorem result : ∀ {N E : Type} [Fintype E] [DecidableEq E] (T H : ℕ) (_hH : 0 < H) (_hT : 0 < T) (δ m κ : ℝ) (_hd : 0 < δ) (_hd1 : δ < 1) (_hm : 1 ≤ m) (nodes : ℕ → Finset N) (up : N → N)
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
    (K : Fin 2 → ℕ) (active : (i : Fin 2) → Fin (K i) → Fin H)
    (_complement : ∀ x, cost false x = 1 - cost true x) (_inj : ∀ i, Function.Injective (active i))
    (project : (i : Fin 2) → (D (i == 1) → ℝ) → Fin (K i) × E → ℝ)
    (label : (i : Fin 2) → Fin (K i) → N → E)
    (ix : (i : Fin 2) → ↥(nodes H) → Option (Fin (K i) × E))
    (leaf₀ : ↥(nodes H)),
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
    let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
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
    (∀ i e, (∃ d, ∀ u ∈ U (i==1), project i u e = u d) ∨
      ∃ k ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ U (i==1), project i u e = k) →
    let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
    m ≤ 4*I → 1 ≤ κ →
    ∃ plans : (i : Bool) → ℕ → S → D i → ℝ,
      (∀ i t, t ≤ T → ∀ σ, plans i t σ ∈ U i) ∧
      (∀ (i : Fin 2) t (σ τ : S), t ≤ T →
        (∀ j : Fin T, j.val < t → ∀ h,
         pick i h ((σ j).getD leaf₀) = pick i h ((τ j).getD leaf₀) ∧
         loss i h ((σ j).getD leaf₀) = loss i h ((τ j).getD leaf₀)) →
        plans (i==1) t σ = plans (i==1) t τ) ∧
    let q₀ := fun i t σ => project i (plans (i == 1) t σ)
    let r := fun i h t σ x => χ (d i h) x *
      plans (!(i == 1)) t σ (act (!(i == 1)) x)
    let _v₀ := fun (k : Bool) (i : Fin 2) t σ (e : Fin (K i) × E) =>
      ∑ x ∈ nodes (d i e.1) with label i e.1 x = e.2,
        r i e.1 t σ x * (if k then (1:ℝ) else cost (i == 1) x)
    let P := fun t (σ : S) y =>
      chance y * (ix 0 y).elim (1:ℝ) (q₀ 0 t σ) * (ix 1 y).elim (1:ℝ) (q₀ 1 t σ)
    let Tape := Fin T → Z
    let past := fun t (x : Tape) j => if j.val < t then some (x j) else none
    let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else leaf₀
    let wt := fun n (x : Tape) => ∏ t ∈ range n, P t (past t x) (draw t x)
    let Ω := {x : Tape // 0 < wt T x}
    let _w := fun ω : Ω => wt T ω.val
    let hist := fun t (ω : Ω) => past t ω.val
    let a := fun i (ω : Ω) t h => pick i h (draw t ω.val)
    let z := fun i (ω : Ω) t h => loss i h (draw t ω.val)
    let q := fun i (ω : Ω) t => q₀ i t (hist t ω)
    ∃ n : (i : Fin 2) → Ω → ℕ → Fin (K i) × E → ℝ,
    (∀ i ω e, n i ω 0 e = 0) ∧
    let shift : ℝ := m / (3*m+2*T)
    let k := fun i ω h t => ((range t).image fun s => a i ω s h).card
    let _V := fun i ω h => k i ω h T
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
    (∀ i ω t, t < T → ∀ e, n i ω (t+1) e = n i ω t e + inc i ω t e) ∧
    (∀ i ω t, t ≤ T → ∀ x ∈ Q i, F i ω t (q i ω t) ≤ F i ω t x) := by
  have build {E : Type} [Fintype E] [DecidableEq E] (K T : ℕ) (hT : 0 < T)
      (I m κ : ℝ) (hI : 0 < I) (hm : 0 < m) (hκ : 0 ≤ κ)
      (Q : Set (Fin K × E → ℝ)) (compact : IsCompact Q) (nonempty : Q.Nonempty)
      (box : ∀ u ∈ Q, ∀ e, u e ∈ Set.Icc (0:ℝ) 1) :
      let P := Fin K × E → ℝ
      let Obs := Fin K → E × Set.Icc (0:ℝ) 1
      let Stream := ℕ → Obs
      let a := fun (ω : Stream) t h => (ω t h).1
      let z := fun (ω : Stream) t h => (ω t h).2.val
      let k := fun ω h t => ((range t).image fun s => a ω s h).card
      let scale := fun ω t h => √((1+(k ω h t:ℝ))/T)
      let shift : ℝ := m / (3*m+2*T)
      let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
      ∃ q n : Stream → ℕ → P,
        let g := fun ω t (e : Fin K × E) =>
          (4*I + κ / scale ω t e.1) / (m + n ω t e)
        let inc := fun ω t (e : Fin K × E) =>
          if a ω t e.1 = e.2 then 1/(q ω t e + g ω t e) else 0
        let est := fun ω t (e : Fin K × E) =>
          if e.2 = a ω t e.1 then z ω t e.1/(q ω t e + g ω t e) else 0
        let weight := fun ω t (e : Fin K × E) =>
          scale ω t e.1 * ((if 0 < n ω t e then m else 0) + n ω t e)
        let F := fun ω t (x : P) => ∑ s ∈ range t, ∑ e,
          (x e * est ω s e + (weight ω (s+1) e-weight ω s e)*B (x e) (q ω s e))
        (∀ ω τ t, (∀ s < t, ω s = τ s) → q ω t = q τ t ∧ n ω t = n τ t) ∧
        (∀ ω e, n ω 0 e = 0) ∧
        (∀ ω t e, n ω (t+1) e = n ω t e + inc ω t e) ∧
        (∀ ω t e, 0 ≤ n ω t e ∧ 0 < g ω t e ∧ 0 < q ω t e + g ω t e) ∧
        (∀ ω t, q ω t ∈ Q ∧ ∀ x ∈ Q, F ω t (q ω t) ≤ F ω t x) := by
    intro P Obs Stream a z k scale shift B
    have shiftpos : 0 < shift := by unfold shift; positivity
    have selector : ∀ f : P → ℝ, ∃ u ∈ Q, ContinuousOn f Q → IsMinOn f Q u := by
      intro f
      by_cases hc : ContinuousOn f Q
      · obtain ⟨u,hu,ho⟩ := compact.exists_isMinOn nonempty hc
        exact ⟨u,hu,fun _ => ho⟩
      · obtain ⟨u,hu⟩ := nonempty
        exact ⟨u,hu,fun hf => (hc hf).elim⟩
    choose select selmem selmin using selector
    let G := fun (d : Fin K → ℝ) (v : P) (e : Fin K × E) =>
      (4*I + κ / d e.1) / (m + v e)
    let W := fun (d : Fin K → ℝ) (v : P) (e : Fin K × E) =>
      d e.1 * ((if 0 < v e then m else 0) + v e)
    let State := P × (P → ℝ)
    let step := fun (o : Obs) (d d' : Fin K → ℝ) (s : State) =>
      let u := select s.2
      let v : P := fun e => s.1 e +
        if (o e.1).1 = e.2 then 1/(u e + G d s.1 e) else 0
      let r : P := fun e =>
        if e.2 = (o e.1).1 then (o e.1).2.val/(u e + G d s.1 e) else 0
      (v, fun x : P => s.2 x + ∑ e, (x e * r e + (W d' v e - W d s.1 e)*B (x e) (u e)))
    let run := fun (ω : Stream) => Nat.rec (motive := fun _ => State)
      (0,0) (fun t => step (ω t) (scale ω t) (scale ω (t+1)))
    let q := fun ω t => select (run ω t).2
    let n := fun ω t => (run ω t).1
    refine ⟨q,n,?_⟩
    intro g inc est weight F
    have next (ω : Stream) (t : ℕ) :
        run ω (t+1) = step (ω t) (scale ω t) (scale ω (t+1)) (run ω t) := rfl
    have update (ω : Stream) (t : ℕ) (e) : n ω (t+1) e = n ω t e + inc ω t e := rfl
    have sameScale (ω τ : Stream) (t : ℕ) (h : ∀ s < t, ω s = τ s) :
        scale ω t = scale τ t := by
      funext j
      have eq : k ω j t = k τ j t := by
        unfold k
        apply congrArg Finset.card
        apply image_congr
        intro s hs
        simp only [a,h s (mem_range.mp hs)]
      unfold scale
      rw [eq]
    have causal (ω τ : Stream) (t : ℕ) (h : ∀ s < t, ω s = τ s) : run ω t = run τ t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have old : ∀ s < t, ω s = τ s := fun s hs => h s (Nat.lt_succ_of_lt hs)
        rw [next,next,h t (Nat.lt_succ_self _),sameScale ω τ t old,sameScale ω τ (t+1) h,ih old]
    have pos (ω : Stream) (t : ℕ) (e) (hn : 0 ≤ n ω t e) :
        0 < g ω t e ∧ 0 < q ω t e + g ω t e := by
      have hg : 0 < g ω t e := by unfold g scale; positivity
      exact ⟨hg,add_pos_of_nonneg_of_pos (box _ (selmem _) e).1 hg⟩
    have nn (ω : Stream) (t : ℕ) (e) : 0 ≤ n ω t e := by
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        rw [update]
        apply add_nonneg ih
        unfold inc
        split
        · exact (one_div_pos.mpr (pos ω t e ih).2).le
        · exact le_rfl
    have obj (ω : Stream) (t : ℕ) (x : P) : (run ω t).2 x = F ω t x := by
      induction t with
      | zero => simp [F,run]
      | succ t ih =>
        unfold F at ih ⊢
        rw [sum_range_succ,← ih]
    have continuousF (ω : Stream) (t : ℕ) : ContinuousOn (F ω t) Q := by
      unfold F
      apply continuousOn_finsetSum
      intro s _
      apply continuousOn_finsetSum
      intro e _
      have c : ContinuousOn (fun x : P => x e) Q := (continuous_apply e).continuousOn
      have l := (c.add (continuousOn_const (c := shift))).log
        (fun x hx => (add_pos_of_nonneg_of_pos (box x hx e).1 shiftpos).ne')
      unfold B
      exact (c.mul continuousOn_const).add
        (continuousOn_const.mul ((((c.add continuousOn_const).mul
          (l.sub continuousOn_const)).sub c).add continuousOn_const))
    refine ⟨?_,fun _ _ => rfl,update,fun ω t e => ⟨nn ω t e,pos ω t e (nn ω t e)⟩,?_⟩
    · intro ω τ t h
      unfold q n
      rw [causal ω τ t h]
      exact ⟨rfl,rfl⟩
    · intro ω t
      have eq : (run ω t).2 = F ω t := funext (obj ω t)
      unfold q
      rw [eq]
      exact ⟨selmem _,selmin _ (continuousF ω t)⟩

  intro N E _ _ T H hH hT δ m κ hd hd1 hm nodes up X D _ own obs act par dep hmenu hdep hpar
    hprev hlegal hrec c hc init kernel cost hloss K active complement inj project label ix leaf₀
    menu base U χ Z S Q chance d path pick loss mapping I hmI hk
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
  have extend (i n) (hn : n ≤ H) (u : D i → ℝ) (hu : ∀ a, 0 ≤ u a)
      (flow : ∀ x, dep i x < n → (∑ a ∈ menu i x, u a) = base i u x) :
      ∃ v ∈ U i, ∀ e, dep i (own i e) < n → v e = u e := by
    have grow (k : ℕ) (hk : n ≤ k) :
        ∃ v : D i → ℝ, (∀ a, 0 ≤ v a) ∧
          (∀ x, dep i x < k → (∑ a ∈ menu i x, v a) = base i v x) ∧
          (∀ e, dep i (own i e) < n → v e = u e) := by
      induction k, hk using Nat.le_induction with
      | base => exact ⟨u,hu,flow,fun _ _ => rfl⟩
      | succ k hk ih =>
        obtain ⟨v,hv,fv,eq⟩ := ih
        let w := fun a => if dep i (own i a) < k then v a
            else base i v (own i a) / (menu i (own i a)).card
        have old (a) (ha : dep i (own i a) < k) : w a = v a := if_pos ha
        refine ⟨w,?_,?_,fun a ha => (old a (ha.trans_le hk)).trans (eq a ha)⟩
        · intro a
          unfold w
          split
          · exact hv a
          · exact div_nonneg (mpos i v hv _) (size i _).le
        · intro x hx
          rw [compat i w v x (fun a ha => old a (ha.trans_le (Nat.lt_succ_iff.mp hx)))]
          by_cases h : dep i x < k
          · rw [← fv x h]
            apply sum_congr rfl
            intro a ha
            exact old a (by rwa [(mem i x a).mp ha])
          · calc
              _ = ∑ _a ∈ menu i x, base i v x / (menu i x).card := by
                refine sum_congr rfl fun a ha => ?_
                simp only [w,(mem i x a).mp ha,if_neg h]
              _ = _ := by
                rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size i x).ne']
    obtain ⟨v,hv,fv,ev⟩ := grow H hn
    exact ⟨v, ⟨hv,fun x => fv x (hdep i x)⟩, ev⟩
  have space : ∀ i, Convex ℝ (Q i) ∧ IsCompact (Q i) ∧
        (∀ u ∈ U (i==1), ∀ e, project i u e ∈ Set.Icc (0:ℝ) 1) := by
    have convexU (b : Bool) : Convex ℝ (U b) := by
      intro u hu v hv a c' ha hc' hac
      refine ⟨fun e => add_nonneg (mul_nonneg ha (hu.1 e)) (mul_nonneg hc' (hv.1 e)),?_⟩
      intro x
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
        hu.2 x,hv.2 x]
      unfold base
      cases par b x with
      | none => simpa using hac
      | some e => rfl
    have boundedU (b : Bool) (u) (hu : u ∈ U b) (e) : u e ≤ 1 := by
      induction e using WellFounded.induction (measure (fun a => dep b (own b a))).wf with
      | h e ih =>
        have mem : e ∈ menu b (own b e) := by simp [menu]
        have le : u e ≤ ∑ j ∈ menu b (own b e), u j :=
          single_le_sum (fun a _ => hu.1 a) mem
        rw [hu.2] at le
        refine le.trans ?_
        unfold base
        cases h : par b (own b e) with
        | none => exact le_rfl
        | some a => exact ih a (hpar b _ _ h)
    have compactU (b : Bool) : IsCompact (U b) := by
      have cont (x) : Continuous (fun u => base b u x) := by
        unfold base
        cases par b x with
        | none => exact continuous_const
        | some a => exact continuous_apply a
      have closed : IsClosed (U b) := by
        unfold U
        simp only [Set.ofPred_and,Set.ofPred_forall]
        exact (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
          (isClosed_iInter fun x => isClosed_eq
            (continuous_finsetSum _ (fun e _ => continuous_apply e)) (cont x))
      exact (isCompact_Icc (a := (0 : D b → ℝ)) (b := (1 : D b → ℝ))).of_isClosed_subset
        closed (fun u hu => ⟨hu.1,boundedU b u hu⟩)
    intro i
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb hab
      have comb := convexU (i==1) hu hv ha hb hab
      refine ⟨_,comb,?_⟩
      funext e
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rcases mapping i e with ⟨d,hd⟩|⟨k,_,hk⟩
      · rw [hd _ comb,hd u hu,hd v hv]
        rfl
      · rw [hk _ comb,hk u hu,hk v hv,← add_mul,hab,one_mul]
    · apply (compactU (i==1)).image_of_continuousOn
      apply continuousOn_pi.mpr
      intro e
      rcases mapping i e with ⟨d,hd⟩|⟨k,_,hk⟩
      · exact (continuous_apply d).continuousOn.congr (fun u hu => hd u hu)
      · exact continuousOn_const.congr (fun u hu => hk u hu)
    · intro u hu e
      rcases mapping i e with ⟨d,hd⟩|⟨k,hk,h⟩
      · rw [hd _ hu]
        exact ⟨hu.1 d,boundedU _ _ hu d⟩
      · rwa [h _ hu]

  have nonempty (i : Fin 2) : (Q i).Nonempty := by
    obtain ⟨v,hv,_⟩ := extend (i==1) 0 (Nat.zero_le _) (fun _ => 0) (fun _ => le_rfl)
      (fun x hx => (Nat.not_lt_zero _ hx).elim)
    exact ⟨_,v,hv,rfl⟩
  have box (i) (x) (hx : x ∈ Q i) : ∀ e, x e ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨v,hv,rfl⟩ := hx
    exact (space i).2.2 v hv
  have ex (i) := build (K i) T hT I m κ (by linarith only [hm,hmI])
    (by linarith only [hm]) (by linarith only [hk]) (Q i) (space i).2.1 (nonempty i) (box i)
  choose q' n' props using ex
  let see := fun i (σ : S) (t : ℕ) (h : Fin (K i)) =>
    let y := if ht : t < T then (σ ⟨t,ht⟩).getD leaf₀ else leaf₀
    (pick i h y, (⟨loss i h y,hloss _ _⟩ : Set.Icc (0:ℝ) 1))
  have lift (i) (x : Fin (K i) × E → ℝ) (hx : x ∈ Q i) :
      ∃ u ∈ U (i==1), project i u = x := hx
  let chooseU := fun i x hx => (lift i x hx).choose
  let view := fun i t σ => q' i (see i σ) t
  have memQ (i t σ) : view i t σ ∈ Q i := ((props i).2.2.2.2 (see i σ) t).1
  let full := fun i t σ => chooseU i (view i t σ) (memQ i t σ)
  let plans : (i : Bool) → ℕ → S → D i → ℝ := fun i => match i with
    | false => full 0
    | true => full 1
  have same (i : Fin 2) : plans (i==1) = full i := by fin_cases i <;> rfl
  have proj (i t σ) : project i (plans (i==1) t σ) = view i t σ := by
    rw [same]
    exact (lift i _ (memQ i t σ)).choose_spec.2
  refine ⟨plans,?_,?_,?_⟩
  · intro i t _ σ
    cases i
    · exact (lift 0 _ (memQ 0 t σ)).choose_spec.1
    · exact (lift 1 _ (memQ 1 t σ)).choose_spec.1
  · intro i t σ τ ht agree
    rw [same]
    have eq : view i t σ = view i t τ := by
      apply ((props i).1 _ _ _ ?_).1
      intro j hj
      funext h
      have jt := hj.trans_le ht
      obtain ⟨l,r⟩ := agree ⟨j,jt⟩ hj h
      apply Prod.ext
      · simpa only [see,dif_pos jt] using l
      · apply Subtype.ext
        simpa only [see,dif_pos jt] using r
    exact congrArg (fun x : Q i => chooseU i x.1 x.2)
      (show (⟨_,memQ i t σ⟩ : Q i) = ⟨_,memQ i t τ⟩ from Subtype.ext eq)
  intro q₀ r v₀ P Tape past draw wt Ω w hist a z q
  let stream := fun i (ω : Ω) t h => (a i ω t h,(⟨z i ω t h,hloss _ _⟩ : Set.Icc (0:ℝ) 1))
  let n := fun i (ω : Ω) => n' i (stream i ω)
  refine ⟨n,fun i ω => (props i).2.1 (stream i ω),?_⟩
  intro shift k V scale b g inc est B lam F
  have eq (i) (ω : Ω) (t : ℕ) : q i ω t = q' i (stream i ω) t := by
    unfold q q₀
    rw [proj]
    apply ((props i).1 _ _ _ ?_).1
    intro j hj
    funext h
    by_cases hjt : j < T
    · simp only [see,hist,past,dif_pos hjt,if_pos hj,Option.getD_some,stream,a,z,draw]
    · simp only [see,dif_neg hjt,stream,a,z,draw]
  constructor
  · intro i ω t _ e
    unfold inc g
    rw [eq]
    exact (props i).2.2.1 (stream i ω) t e
  · intro i ω t _ x hx
    unfold F est g
    simp only [eq]
    exact ((props i).2.2.2.2 (stream i ω) t).2 x hx

end AdaptiveFTRL.Foundations.PrivatePlay
