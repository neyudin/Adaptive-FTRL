import Mathlib

namespace AdaptiveFTRL.Foundations.BernoulliTree
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8000
open Finset
open scoped Classical

/- The game of Theorem 15, Corollary 16, Corollary 4 and the small-error
part of Theorem 18 as an instance of the finite-level model. A node records
the depth, both players' prefix indices and one hidden bit. Only the depth
and a player's own index are observed there. Actions at level t lead to
level t+1. The bit is drawn once, on entering level h. It is carried forward
by every later transition. The two losses sum to one at each stage.
The pair (level, index) gives a common alphabet across all finite profiles.
The arbitrary continuations of obs and act outside their valid levels have
no effect on the tree. -/
theorem result (H h : ℕ) (hh : 1 ≤ h) (hhH : h ≤ H)
    (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
    (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (player : Bool) (g : ℕ → ℝ) (hg : ∀ r, g r ∈ Set.Icc (0:ℝ) 1) :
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
    ∃ (own : ∀ i, D i → X i) (obs : ∀ i, N → X i) (act : ∀ i, N → D i)
      (par : ∀ i, X i → Option (D i)),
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
      ((H-h+1 : ℕ) : ℝ) * cost true z) := by
  intro N bits nodes idx parent up X D name dep c pay cost χ tag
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
  refine ⟨own,obs,act,par,menu,fun i x => x.1.isLt,earlier,prev,legal,recLaw,?_,?_,kernel,
    ?_,?_,inj,?_,observed,action,plain,?_,?_,carried,early,?_,?_,payoff⟩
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

end AdaptiveFTRL.Foundations.BernoulliTree
