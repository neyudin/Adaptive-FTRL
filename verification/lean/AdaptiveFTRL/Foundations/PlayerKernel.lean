import Mathlib

namespace AdaptiveFTRL.Foundations.PlayerKernel
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
open Finset MeasureTheory
open Real (log sqrt)
open scoped Classical

/- Individual pseudo-regret for an arbitrary seed and a learner observing
   the complete leaf after each round. The comparator is fixed across all
   rounds. Its inactive coordinate drops out of every summand. On the
   hard game a pure comparator attains the full supremum, and its gain
   depends on the mean mass assigned to a single prefix. -/
theorem result (H T : ℕ) (hT : 0 < T) (terminal pool : Bool)
    (allowed : (Bool → Fin H → ℕ) → Prop)
    (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
    (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (ok : allowed (fun i j => a i (j.val+1)))
    (player : Bool) (δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1/8) :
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
    (0 < M → (∃ h ∈ cuts, score h = M) ∧ ¬ feasible T) := by
  have build (H h : ℕ) (hh : 1 ≤ h) (hhH : h ≤ H)
      (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
      (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
      (player : Bool) :
      let N := ℕ × ℕ × ℕ × Bool
      let bits := fun t => if t < h then ({false} : Finset Bool) else univ
      let nodes := fun t => ({t} : Finset ℕ) ×ˢ
        (range (a false t) ×ˢ (range (a true t) ×ˢ bits t))
      let idx := fun (i : Bool) (z : N) => if i then z.2.2.1 else z.2.1
      let parent := fun i t r => if r < a i t then r else 0
      let up : N → N := fun z => (z.1-1,parent false (z.1-1) z.2.1,
        parent true (z.1-1) z.2.2.1,if z.1 ≤ h then false else z.2.2.2)
      let X := fun i => (t : Fin H) × Fin (a i t.val)
      let D := fun i => (t : Fin H) × Fin (a i (t.val+1))
      let name := fun i (e : D i) => (e.1.val,e.2.val)
      let dep := fun i (x : X i) => x.1.val
      ∃ (own : ∀ i, D i → X i) (obs : ∀ i, N → X i) (act : ∀ i, N → D i)
        (par : ∀ i, X i → Option (D i)),
      ∀ (g : ℕ → ℝ) (hg : ∀ r, g r ∈ Set.Icc (0:ℝ) 1),
      let c := fun z : N => if z.1 = h then
        (if z.2.2.2 then g (idx player z) else 1 - g (idx player z)) else 1
      let pay := fun z : N =>
        if h ≤ z.1 ∧ z.1 ≤ H then (if player then !z.2.2.2 else z.2.2.2) else false
      let cost := fun (i : Bool) z =>
        let r := if pay z then (1:ℝ) else 0
        if i then r else 1-r
      let χ : ℕ → N → ℝ := Nat.rec (motive := fun _ => N → ℝ) c
        (fun _ prior z => prior (up z) * c z)
      let tag := fun i (e : D i) =>
        Function.update (fun j => (none : Option (D j))) i (some e)
      (∀ i x, ∃ e, own i e = x) ∧
      (∀ i x, dep i x < H) ∧
      (∀ i x e, par i x = some e → dep i (own i e) < dep i x) ∧
      (∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t) ∧
      (∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z)) ∧
      (∀ t < H, ∀ z ∈ nodes t, ∀ i, par i (obs i z) =
        if t = 0 then none else some (act i z)) ∧
      (∀ z, 0 ≤ c z) ∧ (∑ z ∈ nodes 0, c z = 1) ∧
      (∀ t < H, ∀ y ∈ nodes t, ∀ b d, own false b = obs false y → own true d = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = b ∧ act true z = d, c z) = 1) ∧
      (∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ z, cost false z = 1 - cost true z) ∧
      (∀ i, Function.Injective (name i)) ∧ (nodes H).Nonempty ∧
      (∀ i t, t < H → ∀ z ∈ nodes t,
        (dep i (obs i z), (obs i z).2.val) = (t,idx i z)) ∧
      (∀ i t, t < H → ∀ z ∈ nodes (t+1),
        name i (act i z) = (t,idx i z)) ∧
      (∀ i t, t < H → ((nodes (t+1)).image (act i)).card = a i (t+1)) ∧
      (∀ i t, t < H → (((nodes (t+1)).image (act i)).image (name i)).card = a i (t+1)) ∧
      (∀ t < H, ∀ z ∈ nodes (t+1), t+1 ≠ h → c z = 1) ∧
      (∀ t < H, ∀ z ∈ nodes (t+1), h < t+1 → (up z).2.2.2 = z.2.2.2) ∧
      (∀ t < H, ∀ z ∈ nodes (t+1), t+1 < h → cost true z = 0) ∧
      (∀ i t, t < H → (((nodes (t+1)).image (act i)).image (tag i)).card = a i (t+1)) ∧
      (∀ z ∈ nodes H, χ H z =
        if z.2.2.2 then g (parent player h (idx player z))
        else 1 - g (parent player h (idx player z))) ∧
      (∀ z ∈ nodes H, (∑ j : Fin H, cost true ((up^[H-(j.val+1)]) z)) =
        ((H-h+1 : ℕ) : ℝ) * cost true z) ∧
      let choices := fun i x => univ.filter (fun e => own i e = x)
      let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
      let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                             ∀ x, (∑ e ∈ choices i x, u e) = base i u x}
      let A := fun i t => (nodes (t+1)).image (act i)
      let mark := fun i (e : Option (D i)) =>
        Function.update (fun j => (none : Option (D j))) i e
      let Z := ↥(nodes H)
      let chance := fun y : Z => χ H y.val
      let reward := fun y : Z => ∑ j : Fin H, cost true ((up^[H-(j.val+1)]) y.val)
      let payFull := fun (x : D false → ℝ) (y : D true → ℝ) =>
        ∑ z : Z, chance z * x (act false z.val) * y (act true z.val) * reward z
      let riskGap := fun x y => sSup ((fun v => payFull v y) '' U false) -
        sInf (payFull x '' U true)
      let liftPlan := fun i (x : ℕ → ℕ → ℝ) (e : D i) => x (e.1.val+1) e.2.val
      let menu := fun l t r => (range (a l (t+1))).filter fun u => parent l t u = r
      let Q := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
        (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
        ∀ t < H, ∀ r < a l t, ∑ u ∈ menu l t r, x (t+1) u = x t r}
      let purePlan := fun l j t r => if r = parent l t j then (1:ℝ) else 0
      let d := ((H-h+1:ℕ):ℝ)
      let w := fun r s => g (parent player h (if player then s else r))
      let J := fun x y : ℕ → ℕ → ℝ =>
        ∑ r ∈ range (a false H), ∑ s ∈ range (a true H),
          x H r * y H s * (w r s * (if player then 0 else d) + (1-w r s) * (if player then d else 0))
      let price := fun r => ∑ _ ∈ Icc h H, if player then 1-g r else g r
      let value := fun x : ℕ → ℕ → ℝ => ∑ r ∈ range (a player h), x h r * price r
      let gap := fun x y => sSup ((fun v => J v y) '' Q false) - sInf (J x '' Q true)
      (∀ i, U i = liftPlan i '' Q i) ∧
      (∀ L : ∀ i, D i → Option (D i),
        (∀ i u, u ∈ U i → ∀ e, (L i e).elim (1:ℝ) u = u e) →
        ∀ i t, t < H → ((A i t).image (fun e => mark i (L i e))).card = a i (t+1)) ∧
      (∀ i r, purePlan i r ∈ Q i) ∧
      ∀ x ∈ Q false, ∀ y ∈ Q true,
        payFull (liftPlan false x) (liftPlan true y) = value (if player then y else x) := by
    intro N bits nodes idx parent up X D name dep
    have pos (i) (t : ℕ) (ht : t ≤ H) : 0 < a i t := by
      induction t with
      | zero => rw [root]; decide
      | succ t ih => exact (ih (by omega)).trans_le (mono i t ht)
    let zero : Fin H := ⟨0,by omega⟩
    let mkX := fun i (t r : ℕ) =>
      if v : t < H ∧ r < a i t then
        (⟨⟨t,v.1⟩,⟨r,v.2⟩⟩ : X i) else ⟨zero,⟨0,pos i 0 (by omega)⟩⟩
    let mkD := fun i (t r : ℕ) =>
      if v : t < H ∧ r < a i (t+1) then
        (⟨⟨t,v.1⟩,⟨r,v.2⟩⟩ : D i) else ⟨zero,⟨0,pos i 1 (by omega)⟩⟩
    let own := fun i (e : D i) => mkX i e.1.val (parent i e.1.val e.2.val)
    let obs := fun i (z : N) => mkX i z.1 (idx i z)
    let act := fun i (z : N) => mkD i (z.1-1) (idx i z)
    let par := fun i (x : X i) =>
      if x.1.val = 0 then none else some (mkD i (x.1.val-1) x.2.val)
    refine ⟨own,obs,act,par,?_⟩
    intro g hg c pay cost χ tag
    let info := fun i (x : X i) => (x.1.val,x.2.val)
    have readX (i) (t r : ℕ) (ht : t < H) (hr : r < a i t) :
        info i (mkX i t r) = (t,r) := by
      simp only [info,mkX,dif_pos (And.intro ht hr)]
    have readD (i) (t r : ℕ) (ht : t < H) (hr : r < a i (t+1)) :
        name i (mkD i t r) = (t,r) := by
      simp only [name,mkD,dif_pos (And.intro ht hr)]
    have backD (i) (e : D i) : mkD i e.1.val e.2.val = e := by
      unfold mkD
      rw [dif_pos (And.intro e.1.isLt e.2.isLt)]
    have inj (i) : Function.Injective (name i) := by
      intro e d eq
      have t : e.1.val = d.1.val := congrArg Prod.fst eq
      have r : e.2.val = d.2.val := congrArg Prod.snd eq
      exact (backD i e).symm.trans (by rw [r,t,backD])
    have pbound (i) (t : ℕ) (ht : t ≤ H) (r) : parent i t r < a i t := by
      unfold parent
      split
      · assumption
      · exact pos i t ht
    have owner (i) (e : D i) :
        info i (own i e) = (e.1.val,parent i e.1.val e.2.val) :=
      readX i _ _ e.1.isLt (pbound i _ e.1.isLt.le _)
    have menu (i) (x : X i) : ∃ e, own i e = x := by
      let e : D i := ⟨x.1,⟨x.2.val, x.2.isLt.trans_le (mono i _ x.1.isLt)⟩⟩
      refine ⟨e,?_⟩
      change mkX i x.1.val (if x.2.val < a i x.1.val then x.2.val else 0) = x
      rw [if_pos x.2.isLt]
      unfold mkX
      rw [dif_pos (And.intro x.1.isLt x.2.isLt)]
    have earlier (i) (x : X i) (e : D i) (he : par i x = some e) :
        dep i (own i e) < dep i x := by
      unfold par at he
      split at he
      · contradiction
      · rename_i hn
        have xt := x.1.isLt
        have hr : x.2.val < a i (x.1.val-1+1) := by
          rw [show x.1.val-1+1 = x.1.val by omega]
          exact x.2.isLt
        have n : name i e = (x.1.val-1,x.2.val) := by
          rw [← Option.some.inj he]
          exact readD i _ _ (by omega) hr
        have d1 : dep i (own i e) = e.1.val := congrArg Prod.fst (owner i e)
        have d2 : e.1.val = x.1.val-1 := congrArg Prod.fst n
        rw [d1,d2]
        change x.1.val-1 < x.1.val
        omega
    have member (t) (z : N) : z ∈ nodes t ↔ z.1 = t ∧ z.2.1 < a false t ∧
        z.2.2.1 < a true t ∧ (t < h → z.2.2.2 = false) := by
      obtain ⟨s,r,u,q⟩ := z
      unfold nodes
      rw [Finset.mem_product,Finset.mem_singleton,Finset.mem_product,Finset.mem_range,
        Finset.mem_product,Finset.mem_range]
      by_cases ht : t < h <;> simp [bits,ht]
    have valid (i) (t) (z) (hz : z ∈ nodes t) : idx i z < a i t := by
      obtain ⟨_,l,r,_⟩ := (member t z).mp hz
      cases i
      · exact l
      · exact r
    have observed (i) (t) (ht : t < H) (z) (hz : z ∈ nodes t) :
        info i (obs i z) = (t,idx i z) := by
      unfold obs
      rw [((member t z).mp hz).1]
      exact readX i _ _ ht (valid i t z hz)
    have action (i) (t) (ht : t < H) (z) (hz : z ∈ nodes (t+1)) :
        name i (act i z) = (t,idx i z) := by
      unfold act
      rw [((member _ z).mp hz).1,Nat.add_sub_cancel]
      exact readD i _ _ ht (valid i _ z hz)
    have prev (t) (ht : t < H) (z) (hz : z ∈ nodes (t+1)) : up z ∈ nodes t := by
      obtain ⟨d,_,_,_⟩ := (member _ z).mp hz
      rw [member]
      simp only [up,d,Nat.add_sub_cancel]
      exact ⟨True.intro,pbound false _ ht.le _,pbound true _ ht.le _,fun lt => if_pos lt⟩
    have legal (t) (ht : t < H) (z) (hz : z ∈ nodes (t+1)) (i) :
        own i (act i z) = obs i (up z) := by
      have d := ((member _ z).mp hz).1
      have e : (act i z).1.val = t := congrArg Prod.fst (action i t ht z hz)
      have r : (act i z).2.val = idx i z := congrArg Prod.snd (action i t ht z hz)
      unfold own obs
      rw [r,e]
      cases i <;> simp [idx,up,d]
    have recLaw (t) (ht : t < H) (z) (hz : z ∈ nodes t) (i) :
        par i (obs i z) = if t=0 then none else some (act i z) := by
      have d := ((member _ z).mp hz).1
      have e : (obs i z).1.val = t := congrArg Prod.fst (observed i t ht z hz)
      have r : (obs i z).2.val = idx i z := congrArg Prod.snd (observed i t ht z hz)
      unfold par act
      rw [r,e,d]
    have allowed (t) (ht : t < H) (y) (hy : y ∈ nodes t) (i) (b : D i)
        (hb : own i b = obs i y) :
        b.1.val = t ∧ b.2.val < a i (t+1) ∧ parent i t b.2.val = idx i y := by
      have same := (owner i b).symm.trans ((congrArg (info i) hb).trans (observed i t ht y hy))
      obtain ⟨l,r⟩ := Prod.mk.inj same
      rw [← l]
      exact ⟨rfl,b.2.isLt,r⟩
    have kernel (t) (ht : t < H) (y) (hy : y ∈ nodes t) (b : D false) (d : D true)
        (hb : own false b = obs false y) (hd : own true d = obs true y) :
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = b ∧ act true z = d, c z) = 1 := by
      obtain ⟨yb,_,_,ybit⟩ := (member _ y).mp hy
      obtain ⟨bt,br,bp⟩ := allowed t ht y hy false b hb
      obtain ⟨dt,dr,dp⟩ := allowed t ht y hy true d hd
      change parent false t b.2.val = y.2.1 at bp
      change parent true t d.2.val = y.2.2.1 at dp
      let next : Bool → N := fun q => (t+1,b.2.val,d.2.val,q)
      let seeds := if t+1 = h then (univ : Finset Bool) else {y.2.2.2}
      have point (q) : q ∈ seeds ↔ t+1 = h ∨ q = y.2.2.2 := by
        by_cases he : t+1 = h <;> simp [seeds,he]
      have validNext (q) (hq : q ∈ seeds) : next q ∈ nodes (t+1) := by
        refine (member _ _).mpr ⟨rfl,br,dr,?_⟩
        intro lt
        change q = false
        rcases (point q).mp hq with he|he
        · omega
        · exact he.trans (ybit (by omega))
      have same : (nodes (t+1)).filter (fun z => up z = y ∧ act false z = b ∧ act true z = d) =
          seeds.image next := by
        ext z
        constructor
        · intro hz
          obtain ⟨hz,uz,az,bz⟩ := mem_filter.mp hz
          have nx := action false t ht z hz
          have ny := action true t ht z hz
          rw [az] at nx
          rw [bz] at ny
          have e1 : b.2.val = z.2.1 := congrArg Prod.snd nx
          have e2 : d.2.val = z.2.2.1 := congrArg Prod.snd ny
          have dz := ((member _ z).mp hz).1
          refine mem_image.mpr ⟨z.2.2.2,(point _).mpr ?_,?_⟩
          · by_cases eq : t+1 = h
            · exact Or.inl eq
            right
            by_cases lt : t+1 < h
            · exact (((member _ z).mp hz).2.2.2 lt).trans (ybit (by omega)).symm
            · have hu : (up z).2.2.2 = y.2.2.2 := congrArg (fun w : N => w.2.2.2) uz
              simpa [up,dz,show ¬t+1 ≤ h by omega] using hu
          · exact Prod.ext dz.symm (Prod.ext e1 (Prod.ext e2 rfl))
        · intro hz
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
          have hz := validNext q hq
          have carry : (if t+1 ≤ h then false else q) = y.2.2.2 := by
            split
            · exact (ybit (by omega)).symm
            · exact ((point q).mp hq).resolve_left (by omega)
          refine mem_filter.mpr ⟨hz,?_,inj false ?_,inj true ?_⟩
          · exact Prod.ext yb.symm (Prod.ext bp (Prod.ext dp carry))
          · rw [action false t ht _ hz]
            change (t,b.2.val) = (b.1.val,b.2.val)
            exact Prod.ext bt.symm rfl
          · rw [action true t ht _ hz]
            change (t,d.2.val) = (d.1.val,d.2.val)
            exact Prod.ext dt.symm rfl
      have ni : Function.Injective next := fun _ _ e => congrArg (fun z : N => z.2.2.2) e
      rw [same,sum_image ni.injOn]
      by_cases cut : t+1 = h
      · have eq : seeds = {false,true} := by
          ext q
          cases q <;> simp [seeds,cut]
        rw [eq,sum_insert (by decide : false ∉ ({true} : Finset Bool)),sum_singleton]
        simp only [c,next,cut,if_true,Bool.false_eq_true,if_false]
        cases player <;> simp [idx]
      · simp [seeds,cut,c,next]
    have plain (i) (t) (ht : t < H) : ((nodes (t+1)).image (act i)).card = a i (t+1) := by
      have eq : ((nodes (t+1)).image (act i)).image (name i) =
          (range (a i (t+1))).image (fun r => (t,r)) := by
        ext x
        rw [image_image]
        constructor
        · intro hx
          obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
          exact mem_image.mpr ⟨idx i z,mem_range.mpr (valid i _ z hz),(action i t ht z hz).symm⟩
        · intro hx
          obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
          have hr := mem_range.mp hr
          cases i
          · let z : N := (t+1,r,0,false)
            have hz : z ∈ nodes (t+1) :=
              (member _ _).mpr ⟨rfl,hr,pos true _ ht,fun _ => rfl⟩
            exact mem_image.mpr ⟨z,hz,action false t ht z hz⟩
          · let z : N := (t+1,0,r,false)
            have hz : z ∈ nodes (t+1) :=
              (member _ _).mpr ⟨rfl,pos false _ ht,hr,fun _ => rfl⟩
            exact mem_image.mpr ⟨z,hz,action true t ht z hz⟩
      have distinct : Function.Injective (fun r : ℕ => (t,r)) :=
        fun _ _ e => congrArg Prod.snd e
      rw [← card_image_of_injective _ (inj i),eq,card_image_of_injective _ distinct,card_range]
    have carried (t) (_ : t < H) (z) (hz : z ∈ nodes (t+1)) (gt : h < t+1) :
        (up z).2.2.2 = z.2.2.2 := by
      simp only [up,((member _ z).mp hz).1,if_neg (not_le.mpr gt)]
    have early (t) (_ : t < H) (z) (hz : z ∈ nodes (t+1)) (lt : t+1 < h) :
        cost true z = 0 := by
      simp [cost,pay,((member _ z).mp hz).1,not_le.mpr lt]
    have tagInj (i) : Function.Injective (tag i) := by
      intro b d eq
      simpa [tag] using congrFun eq i
    have grow (i) (t : ℕ) (ht : h ≤ t) (le : t ≤ H) : a i h ≤ a i t := by
      induction t, ht using Nat.le_induction with
      | base => exact le_rfl
      | succ t _ ih => exact (ih (by omega)).trans (mono i t le)
    -- The level-h prefix recovered from any later endpoint is invariant
    -- when taking one step towards the root.
    have recover (i) (t) (ht : t < H) (z) (hz : z ∈ nodes (t+1)) (lower : h ≤ t) :
        parent i h (idx i (up z)) = parent i h (idx i z) := by
      have e : idx i (up z) = parent i t (idx i z) := by
        cases i <;> simp [up,idx,((member _ z).mp hz).1]
      rw [e]
      have m := grow i t lower ht.le
      unfold parent
      split_ifs <;> omega
    have likelihood (t) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
        χ t z = if t < h then 1 else
          (if z.2.2.2 then g (parent player h (idx player z))
          else 1 - g (parent player h (idx player z))) := by
      induction t generalizing z with
      | zero =>
        change c z = _
        simp [c,((member _ z).mp hz).1,show 0 ≠ h by omega,show 0 < h by omega]
      | succ t ih =>
        change χ t (up z) * c z = _
        rw [ih (by omega) _ (prev t ht _ hz)]
        have dz := ((member _ z).mp hz).1
        rcases lt_trichotomy (t+1) h with lt|eq|gt
        · simp only [if_pos lt,if_pos (show t < h by omega),c,dz,if_neg lt.ne,one_mul]
        · have ix : parent player h (idx player z) = idx player z := by
            have hr := valid player _ z hz
            rw [eq] at hr
            exact if_pos hr
          rw [if_pos (show t < h by omega),if_neg (show ¬t+1 < h by omega),one_mul,ix]
          unfold c
          rw [if_pos (dz.trans eq)]
        · have norm : c z = 1 := if_neg (show z.1 ≠ h by omega)
          rw [if_neg (show ¬t < h by omega),if_neg (show ¬t+1 < h by omega),norm,mul_one,
            carried t ht z hz gt,recover player t ht z hz (by omega)]
    have ancestor (n t : ℕ) (bound : t+n ≤ H) (z) (hz : z ∈ nodes (t+n)) :
        (up^[n]) z ∈ nodes t ∧ (h ≤ t → ((up^[n]) z).2.2.2 = z.2.2.2) := by
      induction n generalizing z with
      | zero => exact ⟨hz,fun _ => rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply]
        obtain ⟨hu,bit⟩ := ih (by omega) _ (prev (t+n) bound _ hz)
        exact ⟨hu,fun lower => (bit lower).trans (carried (t+n) bound z hz (by omega))⟩
    have payoff (z) (hz : z ∈ nodes H) :
        (∑ j : Fin H, cost true ((up^[H-(j.val+1)]) z)) =
          ((H-h+1 : ℕ) : ℝ) * cost true z := by
      let f := fun j : ℕ => cost true ((up^[H-(j+1)]) z)
      have step (j : ℕ) (hj : j < H) : (up^[H-(j+1)]) z ∈ nodes (j+1) ∧
          (h ≤ j+1 → ((up^[H-(j+1)]) z).2.2.2 = z.2.2.2) := by
        have eq : j+1+(H-(j+1)) = H := by omega
        exact ancestor _ _ eq.le z (by rwa [eq])
      change ∑ j : Fin H, f j.val = _
      rw [Fin.sum_univ_eq_sum_range f H]
      calc
        _ = ∑ j ∈ Ico (h-1) H, f j := by
          symm
          apply sum_subset
          · intro j hj
            exact mem_range.mpr (mem_Ico.mp hj).2
          · intro j hj hm
            have hj := mem_range.mp hj
            have lt : j+1 < h := by rw [mem_Ico] at hm; omega
            exact early j hj _ (step j hj).1 lt
        _ = ∑ _j ∈ Ico (h-1) H, cost true z := by
          apply sum_congr rfl
          intro j hj
          obtain ⟨lj,uj⟩ := mem_Ico.mp hj
          have lo : h ≤ j+1 := by omega
          obtain ⟨mem,bit⟩ := step j uj
          have dz := ((member _ _).mp hz).1
          have du := ((member _ _).mp mem).1
          simp [f,cost,pay,du,dz,bit lo,lo,hhH,show j+1 ≤ H from uj]
        _ = _ := by
          rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show H-(h-1) = H-h+1 by omega]
    refine ⟨menu,fun i x => x.1.isLt,earlier,prev,legal,recLaw,?_,?_,kernel,
      ?_,?_,inj,?_,observed,action,plain,?_,?_,carried,early,?_,?_,payoff,?_⟩
    · intro z
      have lo := (hg (idx player z)).1
      have hi := (hg (idx player z)).2
      unfold c
      split_ifs <;> linarith
    · simp [nodes,bits,root,show 0 < h by omega,c,show 0 ≠ h by omega]
    · intro i z
      cases i <;> cases b : pay z <;> norm_num [cost,b,Set.mem_Icc]
    · intro z
      rfl
    · exact ⟨(H,0,0,false),(member _ _).mpr ⟨rfl,pos false H le_rfl,pos true H le_rfl,fun _ => rfl⟩⟩
    · intro i t ht
      rw [card_image_of_injective _ (inj i),plain i t ht]
    · intro t _ z hz ne
      simp only [c,((member _ z).mp hz).1,if_neg ne]
    · intro i t ht
      rw [card_image_of_injective _ (tagInj i),plain i t ht]
    · intro z hz
      rw [likelihood H le_rfl z hz,if_neg (not_lt.mpr hhH)]
    intro choices base U A mark Z chance reward payFull riskGap liftPlan cmenu Q purePlan
      d w J price value gap
    have cut (H h : ℕ) (hh : 1 ≤ h) (le : h ≤ H)
        (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
        (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
        (i : Bool) (g : ℕ → ℝ) :
        let parent := fun l t r => if r < a l t then r else 0
        let menu := fun l t r => (range (a l (t+1))).filter fun u => parent l t u = r
        let U := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
          (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
          ∀ t < H, ∀ r < a l t, ∑ u ∈ menu l t r, x (t+1) u = x t r}
        let purePlan := fun l j t r => if r = parent l t j then (1:ℝ) else 0
        let d := ((H-h+1:ℕ):ℝ)
        let w := fun r s => g (parent i h (if i then s else r))
        let J := fun x y : ℕ → ℕ → ℝ =>
          ∑ r ∈ range (a false H), ∑ s ∈ range (a true H),
            x H r * y H s * (w r s * (if i then 0 else d) + (1-w r s) * (if i then d else 0))
        let price := fun r => ∑ _ ∈ Icc h H, if i then 1-g r else g r
        let value := fun x : ℕ → ℕ → ℝ => ∑ r ∈ range (a i h), x h r * price r
        let gap := fun x y => sSup ((fun v => J v y) '' U false) - sInf (J x '' U true)
        (∀ l j, purePlan l j ∈ U l) ∧
        (∀ l, ∀ x ∈ U l, ∀ t ≤ H, ∑ r ∈ range (a l t), x t r = 1) ∧
        ∀ x ∈ U false, ∀ y ∈ U true,
          J x y = value (if i then y else x) := by
      intro parent menu U purePlan d w J price value gap
      have grow (l t s) (ht : t ≤ s) (hs : s ≤ H) : a l t ≤ a l s := by
        induction s,ht using Nat.le_induction with
        | base => exact le_rfl
        | succ s _ ih => exact (ih (by omega)).trans (mono l s hs)
      have size (l t) (ht : t ≤ H) : 0 < a l t := by
        have e := grow l 0 t (Nat.zero_le _) ht
        rw [root l] at e
        exact e
      have valid (l t) (ht : t ≤ H) (r) : parent l t r < a l t := by
        have p := size l t ht
        unfold parent
        split <;> omega
      have link (l t s) (ht : t ≤ s) (hs : s ≤ H) (r) :
          parent l t (parent l s r) = parent l t r := by
        have gl := grow l t s ht hs
        unfold parent
        split_ifs <;> omega
      have pure (l j) : purePlan l j ∈ U l := by
        refine ⟨?_,?_,?_⟩
        · have hj := valid l 0 (Nat.zero_le _) j
          rw [root l] at hj
          exact if_pos (by omega)
        · intro t _ r _
          unfold purePlan
          split <;> norm_num
        · intro t ht r _
          unfold purePlan
          rw [sum_ite_eq']
          have hm : parent l (t+1) j ∈ menu l t r ↔ r = parent l t j := by
            simp only [menu,mem_filter,mem_range,valid l (t+1) ht j,true_and,
              link l t (t+1) (by omega) ht j,eq_comm]
          by_cases e : r = parent l t j
          · rw [if_pos (hm.mpr e),if_pos e]
          · rw [if_neg (fun m => e (hm.mp m)),if_neg e]
      have project (l) (x) (hx : x ∈ U l) (t s) (ts : t ≤ s) (hs : s ≤ H) (f : ℕ → ℝ) :
          (∑ r ∈ range (a l s), x s r * f (parent l t r)) =
            ∑ r ∈ range (a l t), x t r * f r := by
        induction s,ts using Nat.le_induction with
        | base =>
          apply sum_congr rfl
          intro r hr
          rw [show parent l t r = r from if_pos (mem_range.mp hr)]
        | succ s ts ih =>
          have map : ∀ r ∈ range (a l (s+1)), parent l s r ∈ range (a l s) :=
            fun r _ => mem_range.mpr (valid l s (by omega) r)
          refine Eq.trans ?_ (ih (by omega))
          rw [← sum_fiberwise_of_maps_to map (fun r => x (s+1) r * f (parent l t r))]
          refine sum_congr rfl fun r hr => ?_
          rw [← hx.2.2 s hs r (mem_range.mp hr),sum_mul]
          refine sum_congr rfl fun b hb => ?_
          rw [← (mem_filter.mp hb).2,link l t s ts (by omega) b]
      have unit (l) (x) (hx : x ∈ U l) (t) (ht : t ≤ H) :
          (∑ r ∈ range (a l t), x t r) = 1 := by
        simpa [root,hx.1] using project l x hx 0 t (Nat.zero_le _) ht (fun _ => 1)
      have atPure (r) (hr : r < a i h) : value (purePlan i r) = price r := by
        unfold value purePlan
        rw [show parent i h r = r from if_pos hr]
        simp [ite_mul,hr]
      have reaches (x y) (hx : x ∈ U false) (hy : y ∈ U true) :
          J x y = value (if i then y else x) := by
        have pr (r) : price r = d * (if i then 1-g r else g r) := by
          simp only [price,sum_const,Nat.card_Icc,nsmul_eq_mul,d,show H+1-h=H-h+1 by omega]
        have eq (r s) : (w r s * (if i then 0 else d) + (1-w r s) * (if i then d else 0)) =
            price (parent i h (if i then s else r)) := by
          rw [pr]
          unfold w
          split <;> ring
        simp only [J,eq]
        cases i
        · refine Eq.trans ?_ (project false x hx h H le le_rfl price)
          refine sum_congr rfl fun r _ => ?_
          simp only [Bool.false_eq_true,if_false,← sum_mul,← mul_sum,unit true y hy H le_rfl,mul_one]
        · refine Eq.trans ?_ (project true y hy h H le le_rfl price)
          rw [sum_comm]
          refine sum_congr rfl fun s _ => ?_
          simp only [if_true,← sum_mul,unit false x hx H le_rfl,one_mul]
      exact ⟨pure,unit,fun x hx y hy => reaches x y hx hy⟩
    obtain ⟨pure,_,optimal⟩ := cut H h hh hhH a root mono player g
    have backX (i) (x : X i) : mkX i x.1.val x.2.val = x := by
      unfold mkX
      rw [dif_pos (And.intro x.1.isLt x.2.isLt)]
    have generated (i) (x : X i) (e : D i) (he : e ∈ choices i x) :
        e.1.val = x.1.val ∧ parent i x.1.val e.2.val = x.2.val := by
      have eq := (owner i e).symm.trans (congrArg (info i) (mem_filter.mp he).2)
      obtain ⟨t,r⟩ := Prod.mk.inj eq
      exact ⟨t,(congrArg (fun j => parent i j e.2.val) t.symm).trans r⟩
    have choiceSum (i) (x : X i) (p : ℕ → ℕ → ℝ) :
        (∑ e ∈ choices i x, liftPlan i p e) =
          ∑ r ∈ cmenu i x.1.val x.2.val, p (x.1.val+1) r := by
      refine sum_bij (fun e _ => e.2.val) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨ht,hr⟩ := generated i x e he
        exact mem_filter.mpr ⟨mem_range.mpr (by rw [← ht]; exact e.2.isLt),hr⟩
      · intro e he f hf eq
        exact inj i (Prod.ext ((generated i x e he).1.trans (generated i x f hf).1.symm) eq)
      · intro r hr
        obtain ⟨br,pr⟩ := mem_filter.mp hr
        let e : D i := ⟨x.1,⟨r, mem_range.mp br⟩⟩
        refine ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
        change mkX i x.1.val (parent i x.1.val r) = x
        rw [pr,backX]
      · intro e he
        unfold liftPlan
        exact congrArg (fun t => p (t+1) e.2.val) (generated i x e he).1
    have baseLift (i) (x : X i) (p : ℕ → ℕ → ℝ) (hp : p 0 0 = 1) :
        base i (liftPlan i p) x = p x.1.val x.2.val := by
      unfold base par
      split
      · rename_i h0
        have hr := x.2.isLt
        have b : a i x.1.val = 1 := (congrArg (a i) h0).trans (root i)
        have hv : x.2.val < 1 := hr.trans_le b.le
        rw [show x.2.val = 0 by omega,h0,hp]
        rfl
      · rename_i h0
        have he : x.1.val-1+1 = x.1.val := by omega
        have ht := x.1.isLt
        have eq := readD i (x.1.val-1) x.2.val (by omega) (by rw [he]; exact x.2.isLt)
        obtain ⟨l,r⟩ := Prod.mk.inj eq
        change p ((mkD i (x.1.val-1) x.2.val).1.val+1)
          (mkD i (x.1.val-1) x.2.val).2.val = _
        rw [r,l,he]
    have flows (i) (p : ℕ → ℕ → ℝ) (hp : p 0 0 = 1) :
        liftPlan i p ∈ U i ↔ p ∈ Q i := by
      constructor
      · intro hu
        refine ⟨hp,?_,?_⟩
        · intro t ht r hr
          cases t with
          | zero =>
            rw [root] at hr
            rw [show r = 0 by omega,hp]
            exact zero_le_one
          | succ t =>
            let e : D i := ⟨⟨t,ht⟩,⟨r,hr⟩⟩
            exact hu.1 e
        · intro t ht r hr
          let x : X i := ⟨⟨t,ht⟩,⟨r,hr⟩⟩
          have eq := hu.2 x
          rw [choiceSum,baseLift i x p hp] at eq
          exact eq
      · intro hq
        refine ⟨fun e => hq.2.1 _ e.1.isLt _ e.2.isLt,?_⟩
        intro x
        rw [choiceSum,baseLift i x p hp]
        exact hq.2.2 _ x.1.isLt _ x.2.isLt
    have same (i) : U i = liftPlan i '' Q i := by
      ext u
      constructor
      · intro hu
        let p := fun t r : ℕ => if t=0 then (1:ℝ) else u (mkD i (t-1) r)
        have eq : liftPlan i p = u := by
          funext e
          change (if e.1.val + 1 = 0 then 1 else u (mkD i (e.1.val+1-1) e.2.val)) = u e
          simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,backD]
        exact ⟨p,(flows i p rfl).mp (eq.symm ▸ hu),eq⟩
      · rintro ⟨p,hp,rfl⟩
        exact (flows i p hp.1).mpr hp
    have pooled (L : ∀ i, D i → Option (D i))
        (preserve : ∀ i u, u ∈ U i → ∀ e, (L i e).elim (1:ℝ) u = u e)
        (i t) (ht : t < H) : ((A i t).image (fun e => mark i (L i e))).card = a i (t+1) := by
      have level (e) (he : e ∈ A i t) : e.1.val = t := by
        obtain ⟨z,hz,rfl⟩ := mem_image.mp he
        exact congrArg Prod.fst (action i t ht z hz)
      refine Eq.trans (card_image_of_injOn ?_) (plain i t ht)
      intro e he f hf eq
      have sameL : L i e = L i f := by simpa [mark] using congrFun eq i
      let u := liftPlan i (purePlan i e.2.val)
      have hu : u ∈ U i := by
        rw [same]
        exact ⟨_,pure i e.2.val,rfl⟩
      have sameU : u e = u f := by
        rw [← preserve i u hu e,← preserve i u hu f,sameL]
      have te := level e he
      have tf := level f hf
      have self : parent i (t+1) e.2.val = e.2.val := if_pos (by rw [← te]; exact e.2.isLt)
      unfold u liftPlan purePlan at sameU
      have pe : parent i (e.1.val+1) e.2.val = e.2.val := if_pos e.2.isLt
      have pf : parent i (f.1.val+1) e.2.val = e.2.val := by rw [tf]; exact self
      rw [pe,pf,if_pos rfl] at sameU
      have diff : f.2.val = e.2.val := by
        by_contra hn
        rw [if_neg hn] at sameU
        exact one_ne_zero sameU
      exact inj i (Prod.ext (te.trans tf.symm) diff.symm)
    have leafCost (x y : ℕ → ℕ → ℝ) :
        payFull (liftPlan false x) (liftPlan true y) = J x y := by
      let f := fun z : N =>
        χ H z * liftPlan false x (act false z) * liftPlan true y (act true z) *
          (∑ j : Fin H, cost true ((up^[H-(j.val+1)]) z))
      let prob := fun r s (b : Bool) => if b then w r s else 1 - w r s
      let F := fun r s (b : Bool) =>
        prob r s b * x H r * y H s * (d * (if (if player then !b else b) then 1 else 0))
      have eval (z) (hz : z ∈ nodes H) : f z = F z.2.1 z.2.2.1 z.2.2.2 := by
        have he : H-1+1 = H := by omega
        have read (i p) : liftPlan i p (act i z) = p H (idx i z) := by
          obtain ⟨l,r⟩ := Prod.mk.inj (action i (H-1) (by omega) z (by rwa [he]))
          unfold liftPlan
          rw [r,l,he]
        have like : χ H z = prob z.2.1 z.2.2.1 z.2.2.2 := by
          rw [likelihood H le_rfl _ hz,if_neg (not_lt.mpr hhH)]
        unfold f
        rw [like,read,read,payoff _ hz]
        have endcost : cost true z = (if (if player then !z.2.2.2 else z.2.2.2) then 1 else 0) := by
          simp [cost,pay,((member H z).mp hz).1,hhH]
        rw [endcost]
        rfl
      change (∑ y : ↥(nodes H), f y.val) = _
      rw [sum_coe_sort]
      refine Eq.trans (sum_congr rfl eval) ?_
      have bn : bits H = {false,true} := by
        ext q
        cases q <;> simp [bits,not_lt.mpr hhH]
      unfold nodes J
      rw [sum_product,sum_singleton,sum_product]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_product]
      refine sum_congr rfl fun s _ => ?_
      rw [bn,sum_insert (by decide : false ∉ ({true} : Finset Bool)),sum_singleton]
      cases player <;> simp [F,prob] <;> ring
    refine ⟨same,pooled,pure,?_⟩
    intro x hx y hy
    rw [leafCost]
    exact optimal x hx y hy
  have mass (H : ℕ) (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1) :
      let parent := fun i t r => if r < a i t then r else 0
      let menu := fun l t r => (range (a l (t+1))).filter fun u => parent l t u = r
      let Q := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
        (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
        ∀ t < H, ∀ r < a l t, ∑ u ∈ menu l t r, x (t+1) u = x t r}
      (∀ i, ∀ x ∈ Q i, ∀ h ≤ H, ∑ r ∈ range (a i h), x h r = 1) ∧
      (∀ k : ℕ, ∀ x : ℕ → ℝ, (∑ r ∈ range k, x r) = ∑ r : Fin k, x r.val) := by
    intro parent menu Q
    refine ⟨?_,fun k x => (Fin.sum_univ_eq_sum_range x k).symm⟩
    intro i x hx h hh
    induction h with
    | zero => simp [root,hx.1]
    | succ h ih =>
      have prior := ih (by omega)
      have pos : 0 < a i h := by
        by_contra hn
        have empty := Nat.eq_zero_of_not_pos hn
        simp [empty] at prior
      have maps : ∀ u ∈ range (a i (h+1)), parent i h u ∈ range (a i h) := by
        intro u _
        apply mem_range.mpr
        unfold parent
        split <;> assumption
      rw [← sum_fiberwise_of_maps_to maps (x (h+1))]
      refine Eq.trans (sum_congr rfl ?_) prior
      intro r hr
      exact hx.2.2 h hh r (mem_range.mp hr)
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
  have test {Z S : Type} [Fintype Z] [Nonempty Z] [MeasurableSpace S]
      (k T : ℕ) (hk : 2 ≤ k)
      (ε d δ : ℝ) (he : 0 < ε) (hd : 0 < d) (he' : ε ≤ d / 16)
      (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
      (μ : Measure S) [IsProbabilityMeasure μ]
      (r : Z → Fin k) (b : Z → Bool)
      (P : Option (Fin k) → S → ℕ → (Fin T → Option Z) → Z → ℝ)
      (nn : ∀ i s t, t < T → ∀ σ y, 0 ≤ P i s t σ y)
      (norm : ∀ i s t, t < T → ∀ σ, ∑ y, P i s t σ y = 1)
      (factor : ∀ j s t, t < T → ∀ σ y, P (some j) s t σ y =
        P none s t σ y * (if r y = j then (if b y then 1+8*ε/d else 1-8*ε/d) else 1))
      (out : S → (Fin T → Z) → Fin k → ℝ)
      (hn : ∀ s x j, 0 ≤ out s x j) (hs : ∀ s x, ∑ j, out s x j ≤ 1) :
      let past := fun (t : ℕ) (x : Fin T → Z) (j : Fin T) => if j.val < t then some (x j) else none
      let wt := fun i s (x : Fin T → Z) => ∏ t : Fin T, P i s t.val (past t.val x) (x t)
      let fail := fun j s => ∑ x, if out s x j < 3/4 then wt (some j) s x else 0
      ∀ risk : Fin k → S → ℝ, (∀ j s, fail j s ≤ risk j s) →
      (∀ j, Integrable (risk j) μ) → (∀ j, (∫ s, risk j s ∂μ) ≤ δ) →
      ((k:ℝ)-1)*d^2 / (128*ε^2)* log (1/δ) ≤ (T:ℝ) := by
    have testing {Ω : Type} [Fintype Ω] (k T : ℕ) (hk : 2 ≤ k)
        (ε d δ : ℝ) (he : 0 < ε) (hd : 0 < d) (he' : ε ≤ d / 16)
        (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
        (w : Ω → ℝ) (p : Fin k → Ω → ℝ)
        (r : Ω → Fin T → Fin k) (b : Ω → Fin T → Bool)
        (out : Ω → Fin k → ℝ)
        (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
        (hpnorm : ∀ j, ∑ ω, p j ω = 1)
        (hn : ∀ ω j, 0 ≤ out ω j) (hs : ∀ ω, ∑ j, out ω j ≤ 1)
        (ratio : ∀ j ω, p j ω = w ω * ∏ t : Fin T,
          if r ω t = j then (if b ω t then 1+8*ε/d else 1-8*ε/d) else 1)
        (fair : ∀ (t : Fin T) (j : Fin k),
          (∑ ω, if r ω t = j ∧ b ω t = true then w ω else 0) =
          (∑ ω, if r ω t = j ∧ b ω t = false then w ω else 0))
        (accuracy : (∑ j, ∑ ω, if out ω j < 3/4 then p j ω else 0) ≤ k*δ) :
        ((k:ℝ)-1)*d^2 / (128*ε^2)* log (1/δ) ≤ (T:ℝ) := by
      let z := 8*ε/d
      let R := fun t ω => if b ω t then 1+z else 1-z
      let u := fun j t ω => if r ω t = j then R t ω else 1
      let L := fun j ω => ∏ t : Fin T, u j t ω
      let fail := fun j => ∑ ω, if out ω j < 3/4 then w ω * L j ω else 0
      have law (j : Fin k) (ω : Ω) : p j ω = w ω * L j ω := ratio j ω
      have hacc : ∑ j, fail j ≤ k*δ := by
        simpa only [fail,law] using accuracy
      have zp : 0 < z := by dsimp [z]; positivity
      have zsmall : z ≤ 1 / 2 := (div_le_iff₀ hd).mpr (by linarith)
      have rp (j : Fin k) (t : Fin T) (ω : Ω) : 0 < u j t ω := by
        unfold u R
        split_ifs <;> linarith
      have lp (j : Fin k) (ω : Ω) : 0 < L j ω :=
        Finset.prod_pos fun i _ => rp j i ω
      have norm (j : Fin k) : ∑ ω, w ω * L j ω = 1 := by
        simpa only [law] using hpnorm j
      have one (t : Fin T) (ω : Ω) : ∑ j : Fin k, log (u j t ω) = log (R t ω) := by
        have e (j : Fin k) : log (u j t ω) = if r ω t = j then log (R t ω) else 0 := by
          by_cases hj : r ω t = j <;> simp [u,hj]
        simp only [e, sum_ite_eq, mem_univ, if_true]
      have ltape (ω : Ω) : ∑ j : Fin k, log (L j ω) = ∑ t : Fin T, log (R t ω) := by
        have e (j : Fin k) : log (L j ω) = ∑ t : Fin T, log (u j t ω) :=
          Real.log_prod fun t _ => (rp j t ω).ne'
        simp only [e]
        rw [sum_comm]
        exact sum_congr rfl fun t _ => one t ω
      have p1 : 0 < 1-z := by linarith
      have p2 : 0 < 1+z := by positivity
      have balance (t : Fin T) :
          (∑ ω, if b ω t = true then w ω else 0) =
          (∑ ω, if b ω t = false then w ω else 0) := by
        have split (a : Bool) (ω : Ω) :
            (if b ω t = a then w ω else 0) =
            ∑ j : Fin k, if r ω t = j ∧ b ω t = a then w ω else 0 := by
          by_cases e : b ω t = a <;> simp [e]
        simp only [split]
        rw [sum_comm,sum_comm (s := (univ : Finset Ω))]
        exact sum_congr rfl fun j _ => fair t j
      have flog (t : Fin T) :
          ∑ ω, w ω * log (R t ω) = log (1-z^2)/2 := by
        let m := fun a => ∑ ω, if b ω t = a then w ω else 0
        have pair : m true = m false := balance t
        have total : m true + m false = 1 := by
          unfold m
          rw [← sum_add_distrib,← hnorm]
          exact sum_congr rfl fun ω _ => by cases b ω t <;> simp
        have val : m true = 1/2 := by linarith
        have ev : ∑ ω, w ω * log (R t ω) =
            m true * log (1+z) + m false * log (1-z) := by
          unfold m
          rw [sum_mul,sum_mul,← sum_add_distrib]
          apply sum_congr rfl
          intro ω _
          cases h : b ω t <;> simp [R,h]
        rw [ev,←pair,val,show 1-z^2=(1-z)*(1+z) by ring,Real.log_mul p1.ne' p2.ne']
        ring
      let D := fun j => ∑ ω, w ω * log (L j ω)
      have agg : ∑ j, D j = T * (log (1-z^2)/2) := by
        unfold D
        rw [sum_comm]
        simp only [← mul_sum, ltape]
        simp only [mul_sum]
        rw [sum_comm]
        exact (sum_congr rfl (fun t _ => flog t)).trans
          (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
      -- Variational testing argument, applied to each alternative.
      let M := log (1/δ)
      have plus : 0 < 1 / δ := by positivity
      have high : 8 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
      have hm : 0 ≤ M := Real.log_nonneg (by linarith)
      have h2 : 3 * log 2 ≤ M := by
        have a := Real.log_le_log (x := (2:ℝ)^3) (by norm_num)
          (show (2:ℝ)^3 ≤ 1/δ by rw [show (2:ℝ)^3 = 8 by norm_num]; exact high)
        rw [Real.log_pow] at a
        rw [show ((3:ℕ):ℝ) = 3 by norm_num] at a
        exact a
      let bad := fun j ω => out ω j < 3/4
      let score := fun j ω => if bad j ω then M else 0
      let B := fun j => ∑ ω, w ω * score j ω
      have test (j : Fin k) : D j + B j ≤ log 2 - 1/2 + fail j / (2*δ) := by
        have point (ω : Ω) :
            w ω * log (L j ω) + w ω * score j ω ≤
            w ω * log 2 + w ω * L j ω / 2 +
              (if bad j ω then w ω * L j ω else 0) / (2*δ) - w ω := by
          have l := lp j ω
          have h := hw ω
          by_cases fail : bad j ω
          · have a := Real.log_le_sub_one_of_pos
              (show 0 < L j ω*(1/δ)/2 by positivity)
            rw [Real.log_div (by positivity) (by norm_num),Real.log_mul l.ne' plus.ne'] at a
            have aa := mul_le_mul_of_nonneg_left a h
            have b : w ω * (L j ω*(1/δ)/2 - 1) = w ω * L j ω / (2*δ) - w ω := by ring
            rw [b] at aa
            simp only [score,fail,if_true,M]
            linarith [mul_nonneg h l.le]
          · have a := Real.log_le_sub_one_of_pos (show 0 < L j ω/2 by positivity)
            rw [Real.log_div l.ne' (by norm_num)] at a
            simp only [score,fail,if_false,mul_zero,zero_div]
            linarith [mul_le_mul_of_nonneg_left a h]
        have a := sum_le_sum (s := univ) (fun ω _ => point ω)
        simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul,
          hnorm,norm j] at a
        unfold D B fail
        unfold bad at a
        linarith only [a]
      -- At most one coordinate of the recommendation can carry mass ≥ 3/4.
      have count (ω : Ω) : ((k:ℝ)-1) * M ≤ ∑ j, score j ω := by
        have low (j : Fin k) (h : ¬bad j ω) : 3/4 ≤ out ω j := le_of_not_gt h
        by_cases heavy : ∃ j, ¬bad j ω
        · obtain ⟨i,hi⟩ := heavy
          have eval' (j : Fin k) : score j ω = M - (if i = j then M else 0) := by
            by_cases ij : i = j
            · subst j; simp [score,hi]
            have hj : bad j ω := by
              by_contra n
              have a : ∑ l ∈ ({i,j} : Finset (Fin k)), out ω l ≤ ∑ l, out ω l :=
                sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => hn ω l)
              rw [sum_pair ij] at a
              have := hs ω
              linarith [low i hi,low j n]
            simp [score,ij,hj]
          simp only [eval',sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
            sum_ite_eq,mem_univ,if_true]
          exact le_of_eq (by ring)
        · have a : ∀ j, bad j ω := by simpa using heavy
          simp only [score,a,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          linarith
      have count' : ((k:ℝ)-1) * M ≤ ∑ j, B j := by
        have a := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (count ω) (hw ω))
        unfold B
        rw [sum_comm]
        simpa only [← sum_mul, hnorm, one_mul, ← mul_sum] using a
      have sumtest := sum_le_sum (s := univ) (fun j _ => test j)
      rw [sum_add_distrib, agg, sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sumtest
      have failB : (∑ j, fail j) / (2*δ) ≤ (k:ℝ)/2 :=
        (div_le_iff₀ (by positivity)).mpr (by rw [show (k:ℝ)/2*(2*δ) = k*δ by ring]; exact hacc)
      -- Exact numerical constants.
      have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
      have info : ((k:ℝ)-1) * M ≤ 3 * T * (-log (1-z^2)/2) := by
        linarith only [sumtest, failB, count', mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k),
          mul_nonneg (sub_nonneg.mpr hk') hm]
      have zsq : z^2 ≤ 1 / 4 := by nlinarith
      have pos : 0 < 1-z^2 := by linarith
      have dkl : -log (1-z^2)/2 ≤ (2/3)*z^2 := by
        have q := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
        rw [Real.log_inv] at q
        have a : (1-z^2)⁻¹ ≤ 1+(4/3)*z^2 := by
          rw [← one_div,div_le_iff₀ pos]
          linarith [mul_nonneg (sub_nonneg.mpr zsq) (sq_nonneg z)]
        linarith
      have tot := info.trans (mul_le_mul_of_nonneg_left dkl (by positivity))
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have t := mul_le_mul_of_nonneg_right tot (sq_nonneg d)
      have e : 3 * T * (2/3*z^2) * d^2 = T * (128*ε^2) := by
        unfold z
        field_simp
        ring
      rw [e] at t
      change ((k:ℝ)-1)*d^2 * M ≤ (T:ℝ) * (128*ε^2)
      linarith only [t]

    intro past wt fail risk major hint accuracy
    have int : Integrable (fun s => ∑ j, risk j s) μ :=
      integrable_finsetSum univ (fun j _ => hint j)
    obtain ⟨s,hseed⟩ := exists_le_integral int
    have hacc : (∑ j, fail j s) ≤ k*δ := by
      refine le_trans (sum_le_sum (s := univ) (fun j _ => major j s)) (le_trans hseed ?_)
      rw [integral_finsetSum univ (fun j _ => hint j)]
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        using sum_le_sum (s := univ) (fun j _ => accuracy j)
    let Ω := Fin T → Z
    let W := fun (q : ℕ → Option (Fin k)) (ω : Ω) =>
      ∏ t : Fin T, P (q t.val) s t.val (past t.val ω) (ω t)
    have total (q : ℕ → Option (Fin k)) : (∑ ω, W q ω) = 1 := by
      let _ : Inhabited Z := Classical.inhabited_of_nonempty inferInstance
      let Tape := Fin T → Z
      let K := fun t => P (q t) s t
      let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else default
      let wt := fun n (x : Tape) => ∏ t ∈ range n, K t (past t x) (draw t x)
      have ps (t) (ht : t < T) (σ) : (∑ y, K t σ y) = 1 :=
        norm _ s t ht σ
      let C := (Fintype.card Z : ℝ)
      have cp : 0 < C := by unfold C; exact_mod_cast (Fintype.card_pos (α:=Z))
      let rep := fun (t : Fin T) (x : Tape) (y : Z) => Function.update x t y
      have old (t : Fin T) (x : Tape) (y) (r : ℕ) (le : r ≤ t.val) :
          past r (rep t x y) = past r x := by
        funext j
        by_cases h : j.val < r
        · have ne : j ≠ t := fun jt => by rw [jt] at h; omega
          simp only [past,rep,Function.update_apply,ne,if_false]
        · simp [past,h]
      have before (t : Fin T) (x : Tape) (y) (r : ℕ) (lt : r < t.val) :
          draw r (rep t x y) = draw r x := by
        have hr : r < T := lt.trans t.isLt
        have ne : (⟨r,hr⟩:Fin T) ≠ t := fun eq => by
          have e : r = t.val := congrArg Fin.val eq
          omega
        simp [draw,hr,rep,ne]
      have frozen (t : Fin T) (x : Tape) (y) :
          wt t.val (rep t x y) = wt t.val x := by
        apply prod_congr rfl
        intro r hr
        rw [old t x y r (mem_range.mp hr).le,before t x y r (mem_range.mp hr)]
      have now (t : Fin T) (x : Tape) (y) : draw t.val (rep t x y) = y := by
        simp [draw,t.isLt,rep]
      have exchange (t : Fin T) (f : Tape → ℝ) :
          C * ∑ x, f x = ∑ x, ∑ y : Z, f (rep t x y) := by
        let g := fun p : Tape × Z => (rep t p.1 p.2, p.1 t)
        have inv : Function.Involutive g := by
          rintro ⟨x,y⟩
          simp [g,rep]
        have eq := Fintype.sum_equiv (inv.toPerm g) (fun p => f (rep t p.1 p.2))
          (fun p => f p.1) (fun _ => rfl)
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
        simpa only [C,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using eq.symm
      have one (t : Fin T) (f : Tape → ℝ) :
          C * ∑ x, wt (t.val+1) x * f x =
            ∑ x, wt t.val x * ∑ y, K t.val (past t.val x) y * f (rep t x y) := by
        rw [exchange t]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        have upd (u : Tape) : wt (t.val+1) u = wt t.val u * K t.val (past t.val u) (draw t.val u) :=
          prod_range_succ _ _
        rw [upd,frozen,old t x y _ le_rfl,now,mul_assoc]
      have projection (s : ℕ) (hs : s ≤ T) (f : Tape → ℝ)
          (hp : ∀ j : Fin T, s ≤ j.val → ∀ x y, f (rep j x y) = f x) :
          C^(T-s) * ∑ x, wt T x * f x = ∑ x, wt s x * f x := by
        have pastOnly (t : Fin T) (le : s ≤ t.val) :
            C * ∑ x, wt (t.val+1) x * f x = ∑ x, wt t.val x * f x := by
          rw [one t f]
          refine sum_congr rfl fun x _ => ?_
          simp only [hp t le,← sum_mul,ps _ t.isLt,one_mul]
        have aux (n) (hn : s ≤ n) (hu : n ≤ T) :
            C^(n-s) * ∑ x, wt n x * f x = ∑ x, wt s x * f x := by
          induction n, hn using Nat.le_induction with
          | base => simp
          | succ n le ih =>
            rw [show n+1-s=n-s+1 by omega, pow_succ,mul_assoc]
            exact (congrArg (C^(n-s)*·) (pastOnly ⟨n,hu⟩ le)).trans (ih (by omega))
        exact aux T hs le_rfl
      have full : (∑ x, wt T x) = 1 := by
        have id := projection 0 (Nat.zero_le T) (fun _ => 1) (fun _ _ _ _ => rfl)
        apply mul_left_cancel₀ (pow_pos cp T).ne'
        have raw (x) : wt 0 x = 1 := by simp [wt]
        simpa only [Nat.sub_zero,mul_one,raw,sum_const,card_univ,nsmul_eq_mul,Tape,
           Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,C] using id
      refine (sum_congr rfl ?_).trans full
      intro x _
      unfold wt
      rw [Finset.prod_range]
      exact prod_congr rfl fun t _ => by simp [K,draw,t.isLt]
    let w := W (fun _ => none)
    let p := fun j => W (fun _ => some j)
    let z := 8 * ε / d
    let rate := fun j (y : Z) => if r y = j then (if b y then 1+z else 1-z) else 1
    have ratio (j : Fin k) (ω : Ω) :
        p j ω = w ω * ∏ t : Fin T, rate j (ω t) := by
      unfold p w W
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun t _ => factor j s t.val t.isLt _ _
    have balanced (t : Fin T) (j : Fin k) :
        (∑ ω : Ω, if r (ω t) = j ∧ b (ω t) = true then w ω else 0) =
        (∑ ω : Ω, if r (ω t) = j ∧ b (ω t) = false then w ω else 0) := by
      -- Change a single episode's kernel, leaving all other kernels intact.
      let q := fun n : ℕ => if n = t.val then some j else none
      have single (ω : Ω) : W q ω = w ω * rate j (ω t) := by
        have step (u : Fin T) :
            P (q u.val) s u.val (past u.val ω) (ω u) =
            P none s u.val (past u.val ω) (ω u) *
              (if u = t then rate j (ω u) else 1) := by
          by_cases e : u = t
          · subst u
            rw [if_pos rfl,show q t.val = some j from if_pos rfl]
            exact factor j s _ t.isLt _ _
          · have ne : u.val ≠ t.val := fun h => e (Fin.ext h)
            simp [q,ne,e]
        unfold w W
        simp only [step,prod_mul_distrib,Finset.prod_ite_eq',mem_univ,if_true]
      have diff (ω : Ω) : W q ω - w ω = z *
          ((if r (ω t) = j ∧ b (ω t) = true then w ω else 0) -
          (if r (ω t) = j ∧ b (ω t) = false then w ω else 0)) := by
        rw [single]
        by_cases h : r (ω t) = j <;> cases b' : b (ω t) <;> simp [rate,b',h] <;> ring
      have sum := sum_congr (s₁ := univ) rfl (fun ω _ => diff ω)
      have hw : (∑ ω, w ω) = 1 := total (fun _ => none)
      rw [sum_sub_distrib,total,hw,sub_self,← mul_sum,sum_sub_distrib] at sum
      have zp : 0 < z := by unfold z; positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp sum.symm).resolve_left zp.ne')
    exact testing k T hk ε d δ he hd he' hδ hδ' w p (fun ω t => r (ω t))
      (fun ω t => b (ω t)) (out s)
      (fun ω => prod_nonneg fun t _ => nn _ _ _ t.isLt _ _)
      (total (fun _ => none)) (fun j => total (fun _ => some j)) (hn s) (hs s)
      ratio balanced hacc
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
      obtain ⟨h,hcut,eq⟩ := attained ne
      exact eq ▸ positive h hcut
  refine ⟨iffM,fun pos => ⟨attained (iffM.mp pos),?_⟩⟩
  obtain ⟨h,hcut,eq⟩ := attained (iffM.mp pos)
  obtain ⟨bounds,width,last⟩ := mem_filter.mp hcut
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
  have need : A * d ^ 2 / (128 * ε ^ 2) * log (1/δ) ≤ (T:ℝ) := by
    have hh := h1
    have hhH := hH
    have hk := width
    have hterm := last
    have accept := ok
    have he := ep
    have he' := small
    have hδ := hd

    let k := a player h
    let d : ℝ := ((H-h+1:ℕ):ℝ)
    have pd : 0 < d := by unfold d; positivity
    let alt := fun (s : Option (Fin k)) (r : ℕ) =>
      if s.map Fin.val = some r then (1:ℝ)/2 + 4*ε/d else 1/2
    have good (s r) : alt s r ∈ Set.Icc (0:ℝ) 1 := by
      have e : ε ≤ d/16 := he'
      have v : 4*ε/d ≤ 1/4 := (div_le_iff₀ pd).mpr (by linarith only [e])
      have u : 0 < 4*ε/d := by positivity
      unfold alt
      split <;> constructor <;> linarith only [v,u]
    let N := ℕ × ℕ × ℕ × Bool
    let bits := fun t => if t < h then ({false} : Finset Bool) else univ
    let nodes := fun t => ({t} : Finset ℕ) ×ˢ
      (range (a false t) ×ˢ (range (a true t) ×ˢ bits t))
    let idx := fun (i : Bool) (z : N) => if i then z.2.2.1 else z.2.1
    let parent := fun i t r => if r < a i t then r else 0
    let up : N → N := fun z => (z.1-1,parent false (z.1-1) z.2.1,
      parent true (z.1-1) z.2.2.1,if z.1 ≤ h then false else z.2.2.2)
    let X := fun i => (t : Fin H) × Fin (a i t.val)
    let D := fun i => (t : Fin H) × Fin (a i (t.val+1))
    let name := fun i (e : D i) => (e.1.val,e.2.val)
    let dep := fun i (x : X i) => x.1.val
    let c := fun j (z : N) => if z.1 = h then
      (if z.2.2.2 then alt j (idx player z) else 1 - alt j (idx player z)) else 1
    let pay := fun z : N =>
      if h ≤ z.1 ∧ z.1 ≤ H then (if player then !z.2.2.2 else z.2.2.2) else false
    let cost := fun (i : Bool) z =>
      let r := if pay z then (1:ℝ) else 0
      if i then r else 1-r
    obtain ⟨own,obs,act,par,model⟩ := build H h hh hhH a root mono player
    obtain ⟨hm,hdep,hpar,hprev,hlegal,hrec,hc,hinit,hnorm,hloss,hcomp,hinj,ne,_,_,
      _,_,_,_,early,ordinary,_,_,lifted,poolwidth,_⟩ := model (alt none) (good none)
    obtain ⟨leaf,mleaf⟩ := ne
    let Z := ↥(nodes H)
    let Past := Fin T → Option Z
    let Tape := Fin T → Z
    have : Nonempty Z := ⟨⟨leaf,mleaf⟩⟩
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
    let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
    let valid := fun v : N → ℝ =>
      (∀ z, 0 ≤ v z) ∧ (∑ z ∈ nodes 0, v z = 1) ∧
        ∀ t < H, ∀ y ∈ nodes t, ∀ b e,
          own false b = obs false y → own true e = obs true y →
          (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = b ∧ act true z = e, v z) = 1
    have ok (j) : valid (c j) := by
      obtain ⟨_,_,_,_,_,_,hc',hi',hk',_⟩ := model (alt j) (good j)
      exact ⟨hc',hi',hk'⟩
    have game := feasibleT nodes up X D own obs act par dep hm hdep hpar hprev hlegal hrec cost
      hloss hcomp name hinj ⟨leaf,mleaf⟩
    have timed : terminal = true → ∀ t < H, t+1 < H → ∀ x ∈ nodes (t+1), ∀ y ∈ nodes (t+1),
          cost true x = cost true y := by
      intro ht t le lt x hx y hy
      have low : t+1 < h := by rw [hterm ht]; exact lt
      exact (early t le x hx low).trans (early t le y hy low).symm
    specialize game timed
    have eligible (L : ∀ i, D i → Option (D i))
        (_rec : ∀ i e, L i e = if 2 ≤ (menu i (own i e)).card then some e
                         else (par i (own i e)).bind (L i))
        (lp : ∀ i u, u ∈ U i → ∀ e, (L i e).elim (1:ℝ) u = u e) :
        allowed (fun i (t : Fin H) => (((nodes (t.val+1)).image (act i)).image (fun e =>
          Function.update (fun j => (none : Option (D j))) i (if pool then L i e else some e))).card) := by
      convert accept using 1
      funext i t
      cases pool
      · exact ordinary i t.val t.isLt
      · exact poolwidth L lp i t.val t.isLt
    obtain ⟨S,fs,μ,q,hp,hq,accuracy⟩ := game
      (by convert! eligible using 1; congr!)
      ⟨c none,by convert! ok none using 1; congr!⟩
    let χ := fun j => Nat.rec (motive := fun _ => N → ℝ) (c j) (fun _ prev z => prev (up z) * c j z)
    let Pr := fun j (s : S) (t : ℕ) (σ : Past) (z : Z) =>
      χ j H z.val * q false s t σ (act false z.val) * q true s t σ (act true z.val)
    let bit := fun z : Z => z.val.2.2.2
    let arm := fun z : Z => (⟨parent player h (idx player z.val), by
      change (if idx player z.val < k then idx player z.val else 0) < k
      unfold k
      split <;> omega⟩ : Fin k)
    have lawj (j) := law H (by omega) nodes up X D own obs act par dep hm hdep hpar hprev
      hlegal hrec (c j) (ok j).1 (ok j).2.1 (by convert! (ok j).2.2 using 1; congr!)
    have pn : ∀ j s t, t < T → ∀ σ y, 0 ≤ Pr j s t σ y := by
      intro j s t ht σ y
      exact mul_nonneg (mul_nonneg ((lawj j).1 y.val) ((hq false s t ht σ).1 _))
        ((hq true s t ht σ).1 _)
    have norm : ∀ j s t, t < T → ∀ σ, ∑ y, Pr j s t σ y = 1 :=
      fun j s t ht σ => (lawj j).2 _ (hq false s t ht σ) _ (hq true s t ht σ)
    have chance (j) (y : Z) : χ j H y.val =
        if bit y then alt j (arm y).val else 1 - alt j (arm y).val := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_⟩ := model (alt j) (good j)
      exact eq y.val y.property
    have factor : ∀ j s t, t < T → ∀ σ y, Pr (some j) s t σ y = Pr none s t σ y *
        (if arm y = j then (if bit y then 1+8*ε/d else 1-8*ε/d) else 1) := by
      intro j s t ht σ y
      unfold Pr
      rw [chance,chance]
      by_cases e : arm y = j
      · rw [e]
        cases hb : bit y <;> simp [alt] <;> ring
      · have e' : j.val ≠ (arm y).val := fun heq => e (Fin.ext heq.symm)
        cases hb : bit y <;> simp [alt,e,e']
    let m := fun l t r => (range (a l (t+1))).filter fun u => parent l t u = r
    let Q := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
      (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
      ∀ t < H, ∀ r < a l t, ∑ u ∈ m l t r, x (t+1) u = x t r}
    let lift := fun i (x : ℕ → ℕ → ℝ) (e : D i) => x (e.1.val+1) e.2.val
    let past := fun (t : ℕ) (x : Tape) (j : Fin T) => if j.val < t then some (x j) else none
    let played := fun i s (x : Tape) (t : Fin T) => q i s t.val (past t.val x)
    have rep (i s x t) : ∃ v ∈ Q i, lift i v = played i s x t := by
      have hmem : played i s x t ∈ U i := by
        convert! hq i s t.val t.isLt (past t.val x) using 1; congr!
      exact show played i s x t ∈ lift i '' Q i from (lifted i) ▸ hmem
    choose v hv vo using rep
    let answer := fun s x (j : Fin k) => (∑ t, v player s x t h j.val) / T
    have unit (i) (p) (hp : p ∈ Q i) : ∑ r ∈ range (a i h), p h r = 1 :=
      (mass H a root).1 i _ hp h hhH
    have ans : ∀ s x, ∑ j, answer s x j ≤ 1 := by
      intro s x
      unfold answer
      rw [← sum_div,sum_comm]
      have eq (t) : ∑ j : Fin k, v player s x t h j.val = 1 :=
        (mass H a root).2 k (v player s x t h) ▸ unit player _ (hv player s x t)
      simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact (div_self tpos.ne').le
    have nn (s x j) : 0 ≤ answer s x j :=
      div_nonneg (sum_nonneg fun t _ => (hv player s x t).2.1 h hhH j.val j.isLt) tpos.le
    let _ : MeasurableSpace S := fs
    let _ : IsProbabilityMeasure μ := hp
    let wt := fun j s (x : Tape) => ∏ t : Fin T, Pr j s t.val (past t.val x) (x t)
    let reward := fun y : Z => ∑ j : Fin H, cost true ((up^[H-(j.val+1)]) y.val)
    let J := fun j (x : D false → ℝ) (y : D true → ℝ) =>
      ∑ z : Z, χ j H z.val * x (act false z.val) * y (act true z.val) * reward z
    let gain := fun j (x : D false → ℝ) (y : D true → ℝ)
        (b : (D false → ℝ) × (D true → ℝ)) =>
      if player then J j x y - J j x b.2 else J j b.1 y - J j x y
    let gainSum := fun j s x b =>
      ∑ t, gain j (played false s x t) (played true s x t) b
    let regret := fun j s x => sSup (gainSum j s x '' (U false ×ˢ U true))
    let risk := fun j s => ∑ x, if M/32 < regret (some j) s x then wt (some j) s x else 0
    have sure (j) : Integrable (risk j) μ ∧ (∫ s, risk j s ∂μ) ≤ δ := by
      have cl := accuracy (c (some j)) (by convert! ok (some j) using 1; congr!)
      unfold risk regret gainSum gain played J
      convert! cl using 1 <;> congr!
    refine test k T hk ε d δ he pd he' hδ hd1 μ arm bit Pr pn norm factor answer
      nn ans risk ?_ (fun j => (sure j).1) (fun j => (sure j).2)
    intro j s
    let price := fun r => ∑ _ ∈ Icc h H, if player then 1-alt (some j) r else alt (some j) r
    let value := fun x : ℕ → ℕ → ℝ => ∑ r ∈ range k, x h r * price r
    have val (r) : price r =
        d/2 +
        (if r = j.val then (if player then -(4*ε) else 4*ε) else 0) := by
      change (∑ _ ∈ Icc h H, if player then 1-alt (some j) r else alt (some j) r) = _
      rw [sum_const,Nat.card_Icc,nsmul_eq_mul,show H+1-h = H-h+1 by omega]
      change d * _ = _
      by_cases er : r = j.val
      · subst r
        cases player <;> simp [alt] <;> field_simp; ring
      · cases player <;> simp [alt,Ne.symm er,er] <;> ring
    have idv (p) (hp : p ∈ Q player) :
        value p = d/2 + p h j.val * (if player then -(4*ε) else 4*ε) := by
      unfold value
      simp_rw [val,mul_add]
      simp only [mul_ite,mul_zero]
      rw [sum_add_distrib,← sum_mul,unit player p hp]
      simp [j.isLt]
    let pure := fun l r t u => if u = parent l t r then (1:ℝ) else 0
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pureOk,eval⟩ :=
      model (alt (some j)) (good (some j))
    have eval' (p) (hp : p ∈ Q false) (r) (hr : r ∈ Q true) :
        J (some j) (lift false p) (lift true r) = value (if player then r else p) :=
      eval p hp r hr
    have same (i) : U i = lift i '' Q i := lifted i
    have pm (i r) : pure i r ∈ Q i := pureOk i r
    unfold risk
    apply sum_le_sum
    intro x _
    by_cases bad : answer s x j < 3/4
    · rw [if_pos bad]
      have step (p) (hp : p ∈ Q false) (r) (hr : r ∈ Q true) (t) :
          gain (some j) (played false s x t) (played true s x t) (lift false p, lift true r) =
            4*ε*((if player then r else p) h j.val - v player s x t h j.val) := by
        rw [← vo false s x t,← vo true s x t]
        unfold gain
        dsimp only
        rw [eval' _ (hv false s x t) _ (hv true s x t),eval' _ (hv false s x t) _ hr,
          eval' _ hp _ (hv true s x t)]
        have co (p) (hp : p ∈ Q false) (r) (hr : r ∈ Q true) :
            value (if player then r else p) = d/2 +
              (if player then r else p) h j.val * (if player then -(4*ε) else 4*ε) := by
          apply idv
          split <;> rename_i eq
          · rw [eq]; exact hr
          · rw [Bool.eq_false_iff.mpr eq]; exact hp
        rw [co _ (hv false s x t) _ (hv true s x t),co _ (hv false s x t) _ hr,
          co _ hp _ (hv true s x t)]
        have chooseP : v player s x t = if player then v true s x t else v false s x t := by
          exact (show ∀ b : Bool, v b s x t = if b then v true s x t else v false s x t by
            intro b; cases b <;> rfl) player
        rw [chooseP]
        split <;> ring
      let B := ∑ t, 4*ε*(1-v player s x t h j.val)
      have one : (if player then pure true j.val else pure false j.val) h j.val = 1 := by
        have self : parent player h j.val = j.val := if_pos j.isLt
        have eq : (if player then pure true j.val else pure false j.val) = pure player j.val :=
          (show ∀ b : Bool, (if b then pure true j.val else pure false j.val) = pure b j.val by
            intro b; cases b <;> rfl) player
        rw [eq]
        exact if_pos self.symm
      have best : IsGreatest (gainSum (some j) s x '' (U false ×ˢ U true)) B := by
        constructor
        · refine ⟨(lift false (pure false j.val),lift true (pure true j.val)),⟨?_,?_⟩,?_⟩
          · rw [same]; exact ⟨_,pm false j.val,rfl⟩
          · rw [same]; exact ⟨_,pm true j.val,rfl⟩
          · apply sum_congr rfl
            intro t _
            rw [step _ (pm false j.val) _ (pm true j.val),one]
        · rintro _ ⟨⟨p,r⟩,⟨hp,hr⟩,rfl⟩
          change p ∈ U false at hp
          change r ∈ U true at hr
          rw [same] at hp hr
          obtain ⟨p,hp,rfl⟩ := hp
          obtain ⟨r,hr,rfl⟩ := hr
          have mem : (if player then r else p) ∈ Q player := by
            split <;> rename_i eq
            · rw [eq]; exact hr
            · rw [Bool.eq_false_iff.mpr eq]; exact hp
          have ub : (if player then r else p) h j.val ≤ 1 := by
            refine le_trans ?_ (unit player _ mem).le
            exact single_le_sum (fun z hz => mem.2.1 h hhH z (mem_range.mp hz)) (mem_range.mpr j.isLt)
          apply sum_le_sum
          intro t _
          rw [step p hp r hr]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right ub _) (by positivity)
      have fails : M/32 < regret (some j) s x := by
        unfold regret
        rw [best.csSup_eq]
        unfold B
        rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
        have low := (div_lt_iff₀ tpos).mp bad
        have prod := mul_lt_mul_of_pos_left low he
        have sz : ε*(32*T) = M := div_mul_cancel₀ _ (by positivity)
        linarith only [prod,sz]
      exact le_of_eq (if_pos fails).symm
    · rw [if_neg bad]
      split
      · exact prod_nonneg (fun t _ => pn (some j) s t.val t.isLt _ _)
      · exact le_rfl
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at need
  have lhs := mul_le_mul_of_nonneg_left ys (sq_nonneg d)
  have rhs := mul_le_mul_of_nonneg_right need tpos.le
  have eq2 := congrArg (fun z : ℝ => z^2) scaled
  linarith only [lhs,rhs,eq2,sq_pos_of_pos (mul_pos dpos ypos)]

end AdaptiveFTRL.Foundations.PlayerKernel
