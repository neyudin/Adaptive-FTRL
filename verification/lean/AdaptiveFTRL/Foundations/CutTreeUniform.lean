import Mathlib

namespace AdaptiveFTRL.Foundations.CutTreeUniform
set_option autoImplicit false
set_option maxHeartbeats 19000000
set_option maxRecDepth 8000
open Finset MeasureTheory
open scoped Classical

/- The game of Theorem 15, Corollary 16, Corollary 4 and the small-error
part of Theorem 18 as an instance of the finite-level model. A node records
the depth, both players' prefix indices and one hidden bit. Only the depth
and a player's own index are observed there. Actions at level t lead to
level t+1. The same private trees and names work for every mean function.
The bit is drawn once, on entering level h. It is carried forward
by every later transition. The two losses sum to one at each stage.
The pair (level, index) gives a common alphabet across all finite profiles.
The arbitrary continuations of obs and act outside their valid levels have
no effect on the tree.

The realization plans of the finite tree are exactly the images of the
prefix flows. Every pooled label preserving realization weights separates
the actions within a level. The leaf payoff agrees with the cut experiment
even before imposing the flow constraints on the recommendations. This
identifies the two best-response gaps and failure probabilities under an
arbitrary law of the output pair. -/
theorem result (H h : ℕ) (hh : 1 ≤ h) (hhH : h ≤ H)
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
    ∀ (g : ℕ → ℝ) (_hg : ∀ r, g r ∈ Set.Icc (0:ℝ) 1),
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
    let _purePlan := fun l j t r => if r = parent l t j then (1:ℝ) else 0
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
    (∀ x y, payFull (liftPlan false x) (liftPlan true y) = J x y) ∧
    (∀ x y, riskGap (liftPlan false x) (liftPlan true y) = gap x y) ∧
    (∀ x ∈ Q false, ∀ y ∈ Q true, ∀ ε : ℝ,
      ε < riskGap (liftPlan false x) (liftPlan true y) ↔
        ∃ r < a player h, ε < if player then value y - price r else price r - value x) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (x y : Ω → ℕ → ℕ → ℝ) (ε : ℝ),
      μ.real {ω | ε < riskGap (liftPlan false (x ω)) (liftPlan true (y ω))} =
      μ.real {ω | ε < gap (x ω) (y ω)} := by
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
        J x y = value (if i then y else x) ∧
        ∀ ε : ℝ, ε < gap x y ↔
          ∃ r < a i h, ε < if i then value y - price r else price r - value x := by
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
    have interval (x) (hx : x ∈ U i) (lo hi : ℝ)
        (hlo : ∀ j ∈ range (a i h), lo ≤ price j)
        (hhi : ∀ j ∈ range (a i h), price j ≤ hi) :
        lo ≤ value x ∧ value x ≤ hi := by
      have same (r : ℝ) : ∑ j ∈ range (a i h), x h j * r = r := by
        rw [← sum_mul,unit i x hx h le,one_mul]
      exact ⟨(same lo).symm.trans_le (sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hlo j hj) (hx.2.1 h le j (mem_range.mp hj))),
        (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hhi j hj)
          (hx.2.1 h le j (mem_range.mp hj))).trans_eq (same hi)⟩
    have ne : (range (a i h)).Nonempty := ⟨0,mem_range.mpr (size i h le)⟩
    obtain ⟨u,hu,low⟩ := Finset.exists_min_image _ price ne
    obtain ⟨v,hv,high⟩ := Finset.exists_max_image _ price ne
    have bound (z) (hz : z ∈ U i) := interval z hz _ _ low high
    refine ⟨pure,unit,?_⟩
    intro x hx y hy
    refine ⟨reaches x y hx hy,?_⟩
    intro ε
    cases i
    · have row : IsGreatest ((fun q => J q y) '' U false) (price v) := by
        refine ⟨⟨purePlan false v,pure false v,(reaches _ _ (pure _ _) hy).trans (atPure v (mem_range.mp hv))⟩,?_⟩
        rintro _ ⟨q,hq,rfl⟩
        exact (reaches _ _ hq hy).trans_le (bound q hq).2
      have col : IsLeast (J x '' U true) (value x) := by
        refine ⟨⟨y,hy,reaches x y hx hy⟩,?_⟩
        rintro _ ⟨q,hq,rfl⟩
        exact (reaches _ _ hx hq).ge
      unfold gap
      rw [row.csSup_eq,col.csInf_eq]
      constructor
      · exact fun e => ⟨v,mem_range.mp hv,e⟩
      · rintro ⟨r,hr,e⟩
        exact e.trans_le (sub_le_sub_right (high r (mem_range.mpr hr)) _)
    · have row : IsGreatest ((fun q => J q y) '' U false) (value y) := by
        refine ⟨⟨x,hx,reaches x y hx hy⟩,?_⟩
        rintro _ ⟨q,hq,rfl⟩
        exact (reaches _ _ hq hy).le
      have col : IsLeast (J x '' U true) (price u) := by
        refine ⟨⟨purePlan true u,pure true u,(reaches _ _ hx (pure _ _)).trans (atPure u (mem_range.mp hu))⟩,?_⟩
        rintro _ ⟨q,hq,rfl⟩
        exact (reaches _ _ hx hq).ge.trans' (bound q hq).1
      unfold gap
      rw [row.csSup_eq,col.csInf_eq]
      constructor
      · exact fun e => ⟨u,mem_range.mp hu,e⟩
      · rintro ⟨r,hr,e⟩
        exact e.trans_le (sub_le_sub_left (low r (mem_range.mpr hr)) _)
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
  have risk (x y : ℕ → ℕ → ℝ) :
      riskGap (liftPlan false x) (liftPlan true y) = gap x y := by
    unfold riskGap gap
    rw [same,same,Set.image_image,Set.image_image]
    simp only [leafCost]
  refine ⟨same,pooled,leafCost,risk,?_,?_⟩
  · intro x hx y hy ε
    rw [risk]
    exact (optimal x hx y hy).2 ε
  · intro Ω inst μ x y ε
    simp only [risk]

end AdaptiveFTRL.Foundations.CutTreeUniform
