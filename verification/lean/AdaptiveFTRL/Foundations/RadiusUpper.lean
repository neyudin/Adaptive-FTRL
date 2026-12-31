import Mathlib

namespace AdaptiveFTRL.Foundations.RadiusUpper
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6800
open Finset
open scoped Classical

/- Theorem 24, upper bound in the finite game of Section 2.
   X i and E i are the information sets and action coordinates of player i.
   The first t actions of each player and their chance outcomes are recorded
   in a history from nodes t. A i t collects coordinates on positive-chance
   histories after t moves. The proof shows that these histories are
   exactly the ones reachable by some pair of realization plans.

   The row player is false. Replacing the column (true) plan of q by the
   uniform plan gives the row deviation, and conversely. The two deviations
   may use arbitrary mixed plans. The comparison uses the common law of q,
   so the proof needs neither a pure best response nor a chance tape. -/
theorem part1 {Z : Type} (H : ℕ) (nodes : ℕ → Finset Z) (up : Z → Z)
    (X E : Bool → Type) [∀ i, Fintype (E i)]
    (own : ∀ i, E i → X i) (obs : ∀ i, Z → X i) (act : ∀ i, Z → E i)
    (par : ∀ i, X i → Option (E i)) (dep : ∀ i, X i → ℕ)
    (hmenu : ∀ i x, ∃ e, own i e = x)
    (hdep : ∀ i x, dep i x < H)
    (hpar : ∀ i x e, par i x = some e → dep i (own i e) < dep i x)
    (hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
    (hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z))
    (hrec : ∀ t < H, ∀ z ∈ nodes t, ∀ i,
        par i (obs i z) = if t=0 then none else some (act i z))
    (c : Z → ℝ) (hc : ∀ z, 0 ≤ c z) (init : ∑ z ∈ nodes 0, c z = 1)
    (kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
    (reward : Z → ℝ) (hr : ∀ z, reward z ∈ Set.Icc (0:ℝ) 1) (extra : Bool → ℕ) :
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let m := fun i (u : E i → ℝ) x => (par i x).elim (1:ℝ) u
    let Q := fun i => {u : E i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = m i u x}
    let π := fun i (u : E i → ℝ) e =>
      if m i u (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ)
      else u e / m i u (own i e)
    let χ : ℕ → Z → ℝ := Nat.rec (motive := fun _ => Z → ℝ) c
      (fun _ prev z => prev (up z) * c z)
    let law := fun (q : ∀ i, E i → ℝ) =>
      Nat.rec (motive := fun _ => Z → ℝ) c (fun _ prev z =>
        prev (up z) * π false (q false) (act false z) * π true (q true) (act true z) * c z)
    let _mass := fun i (u : E i → ℝ) (t : ℕ) z => if t=0 then 1 else u (act i z)
    let A := fun i t => ((nodes t).filter fun z => 0 < χ t z).image (act i)
    let J := fun q => ∑ h : Fin H, ∑ z ∈ nodes (h.val+1), law q (h.val+1) z * reward z
    let B := fun k : Fin H → ℕ => ∑ j, (H-j.val)*k j
    let p := fun (k : Fin H → ℕ) (h : Fin H) =>
      ∏ j : Fin H, if j ≤ h then 1 / ((k j : ℝ)+1) else 1
    let R := fun k l => ∑ h : Fin H, (1 - min (p k h) (p l h))
    (∀ i, (∑ h : Fin H, (A i (h.val+1)).card) ≤ H + extra i) →
    (∀ t ≤ H, ∀ z ∈ nodes t, 0 < χ t z ↔
      ∃ q : ∀ i, E i → ℝ, (∀ i, q i ∈ Q i) ∧ 0 < law q t z) ∧
    ∃ k l, B k ≤ extra false ∧ B l ≤ extra true ∧
      (∀ a b, B a ≤ extra false → B b ≤ extra true → R a b ≤ R k l) ∧
      ∃ u : ∀ i, E i → ℝ, (∀ i, u i ∈ Q i) ∧
        (∀ i e, π i (u i) e = 1 / ((menu i (own i e)).card:ℝ)) ∧
        ∀ q : ∀ i, E i → ℝ, (∀ i, q i ∈ Q i) →
          J (Function.update q true (u true)) - J (Function.update q false (u false)) ≤ R k l := by
  intro menu m Q π χ law mass A J B p R budget
  have mem (i x e) : e ∈ menu i x ↔ own i e = x := by simp [menu]
  have size (i x) : 0 < ((menu i x).card:ℝ) := by
    obtain ⟨e,he⟩ := hmenu i x
    exact_mod_cast card_pos.mpr (show (menu i x).Nonempty from ⟨e,(mem i x e).mpr he⟩)
  have mpos (i) (u : E i → ℝ) (hu : ∀ e, 0 ≤ u e) (x) : 0 ≤ m i u x := by
    unfold m
    cases par i x with
    | none => exact zero_le_one
    | some e => exact hu e
  have compat (i) (u v : E i → ℝ) (x)
      (agree : ∀ a, dep i (own i a) < dep i x → u a = v a) : m i u x = m i v x := by
    unfold m
    cases hp : par i x with
    | none => rfl
    | some a => exact agree a (hpar i x a hp)
  -- Solve the uniform flow equations in increasing order of depth.
  have uniform (i) : ∃ v ∈ Q i, ∀ e, π i v e = 1 / ((menu i (own i e)).card:ℝ) := by
    have grow (k : ℕ) : ∃ v : E i → ℝ, (∀ e, 0 ≤ v e) ∧
        ∀ e, dep i (own i e) < k → v e = m i v (own i e) / (menu i (own i e)).card := by
      induction k with
      | zero => exact ⟨fun _ => 0,fun _ => le_rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
      | succ k ih =>
        obtain ⟨v,hv,fv⟩ := ih
        let w := fun a => if dep i (own i a) < k then v a
            else m i v (own i a) / (menu i (own i a)).card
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
    refine ⟨v,⟨hv,?_⟩,?_⟩
    · intro x
      calc
        _ = ∑ _e ∈ menu i x, m i v x / (menu i x).card := by
          refine sum_congr rfl fun a ha => ?_
          rw [fv a (hdep i _),(mem i x a).mp ha]
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size i x).ne']
    · intro a
      unfold π
      split
      · rfl
      · rename_i h
        rw [fv a (hdep i _),div_right_comm,div_self h]
  choose u hu huπ using uniform
  have realize (i) (u : E i → ℝ) (hu : u ∈ Q i) :
      (∀ e, 0 ≤ π i u e ∧ u e = m i u (own i e) * π i u e) ∧
      (∀ x, (∑ e ∈ menu i x, π i u e) = 1) := by
    constructor
    · intro a
      unfold π
      by_cases h : m i u (own i a) = 0
      · rw [if_pos h,h,zero_mul]
        have le := single_le_sum (f:=u) (fun b _ => hu.1 b) ((mem i (own i a) a).mpr rfl)
        rw [hu.2,h] at le
        exact ⟨one_div_nonneg.mpr (size i _).le,le_antisymm le (hu.1 a)⟩
      · rw [if_neg h,mul_div_cancel₀ _ h]
        exact ⟨div_nonneg (hu.1 a) (mpos i u hu.1 _),rfl⟩
    · intro x
      by_cases h : m i u x = 0
      · calc
          _ = ∑ _e ∈ menu i x, 1 / ((menu i x).card:ℝ) := by
            refine sum_congr rfl fun a ha => ?_
            simp [π,(mem i x a).mp ha,h]
          _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size i x).ne']
      · calc
          _ = ∑ e ∈ menu i x, u e / m i u x := by
            refine sum_congr rfl fun a ha => ?_
            simp [π,(mem i x a).mp ha,h]
          _ = _ := by rw [← sum_div,hu.2,div_self h]
  -- Recover stage laws and marginalize terminal expectations.
  have factor (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i)
      (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
      law q t z = χ t z * mass false (q false) t z * mass true (q true) t z := by
    induction t generalizing z with
    | zero =>
      change c z = c z * _ * _
      simp [mass]
    | succ t ih =>
      have hy := hprev t ht z hz
      have step (i) :
          q i (act i z) = mass i (q i) t (up z) * π i (q i) (act i z) := by
        have eq := ((realize i (q i) (hq i)).1 (act i z)).2
        rw [hlegal t ht z hz i] at eq
        have prev : m i (q i) (obs i (up z)) = mass i (q i) t (up z) := by
          unfold m mass
          rw [hrec t ht _ hy i]
          split <;> rfl
        rwa [prev] at eq
      change law q t (up z) * π false (q false) (act false z) *
        π true (q true) (act true z) * c z =
        χ t (up z) * c z * q false (act false z) * q true (act true z)
      rw [ih (by omega) _ hy, step false, step true]
      ring
  have one (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i)
      (t : ℕ) (ht : t < H) (y) (hy : y ∈ nodes t) :
      ∑ z ∈ nodes (t+1) with up z = y, law q (t+1) z = law q t y := by
    let B := (nodes (t+1)).filter fun z => up z = y
    have memA (i) (z) (hz : z ∈ B) : act i z ∈ menu i (obs i y) := by
      obtain ⟨hz',eq⟩ := mem_filter.mp hz
      exact (mem i _ _).mpr ((hlegal t ht _ hz' i).trans (congrArg (obs i) eq))
    let S := (menu false (obs false y)) ×ˢ (menu true (obs true y))
    let pair := fun z => (act false z,act true z)
    have projects (z) (hz : z ∈ B) : pair z ∈ S :=
      mem_product.mpr ⟨memA false z hz,memA true z hz⟩
    let f := fun p : E false × E true =>
      law q t y * π false (q false) p.1 * π true (q true) p.2
    have group (p) (hp : p ∈ S) : (∑ z ∈ B with pair z = p, law q (t+1) z) = f p := by
      obtain ⟨a,b⟩ := p
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      have cp : (∑ z ∈ B with pair z = (a,b), c z) = 1 := by
        simpa only [B,pair,filter_filter,Prod.mk.injEq] using
          kernel t ht y hy a b ((mem false _ _).mp ha) ((mem true _ _).mp hb)
      calc
        _ = f (a,b) * ∑ z ∈ B with pair z = (a,b), c z := by
          rw [mul_sum]
          apply sum_congr rfl
          intro z hz
          have yz := (mem_filter.mp (mem_filter.mp hz).1).2
          obtain ⟨az,bz⟩ := Prod.mk.inj (mem_filter.mp hz).2
          change law q t (up z) * π false (q false) (act false z) *
            π true (q true) (act true z) * c z = _
          rw [yz,az,bz]
        _ = f (a,b) := by rw [cp,mul_one]
    rw [← sum_fiberwise_of_maps_to projects]
    refine (sum_congr rfl group).trans ?_
    unfold S
    rw [sum_product]
    simp only [← mul_sum,(realize true _ (hq true)).2, (realize false _ (hq false)).2,
      mul_one]
  have pull (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i)
      (t : ℕ) (ht : t < H) (f : Z → ℝ) :
      ∑ z ∈ nodes (t+1), law q (t+1) z * f (up z) = ∑ y ∈ nodes t, law q t y * f y := by
    rw [← sum_fiberwise_of_maps_to (hprev t ht)]
    apply sum_congr rfl
    intro y hy
    rw [← one q hq t ht y hy, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [(mem_filter.mp hz).2]
  have norm (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i)
      (t : ℕ) (ht : t ≤ H) : ∑ z ∈ nodes t, law q t z = 1 := by
    induction t with
    | zero => exact init
    | succ t ih =>
      simpa only [mul_one] using (pull q hq t ht (fun _ => 1)).trans
        (by simpa only [mul_one] using ih (by omega))
  have prefixLaw (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i) (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
      ∑ ω ∈ nodes H with (up^[H-t]) ω = z, law q H ω = law q t z := by
    have aux (k : ℕ) (hk : t ≤ k) (le : k ≤ H) :
        ∑ ω ∈ nodes k, law q k ω * (if (up^[k-t]) ω = z then 1 else 0) = law q t z := by
      induction k, hk using Nat.le_induction with
      | base => simp [hz]
      | succ k hk ih =>
        rw [show k+1-t=(k-t)+1 by omega]
        simp only [Function.iterate_succ_apply]
        exact (pull q hq k le (fun y => if (up^[k-t]) y = z then 1 else 0)).trans
          (ih (by omega))
    simpa only [sum_filter,mul_ite,mul_one,mul_zero] using aux H ht le_rfl
  have mapPrefix (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i)
      (t : ℕ) (ht : t ≤ H) (f : Z → ℝ) :
      ∑ ω ∈ nodes H, law q H ω * f ((up^[H-t]) ω) = ∑ z ∈ nodes t, law q t z * f z := by
    have memAt (k : ℕ) (hk : t ≤ k) (le : k ≤ H) (w) (hw : w ∈ nodes k) :
        (up^[k-t]) w ∈ nodes t := by
      induction k, hk using Nat.le_induction generalizing w with
      | base => simpa using hw
      | succ k hk ih =>
        rw [show k+1-t=(k-t)+1 by omega,Function.iterate_succ_apply]
        exact ih (by omega) _ (hprev k le w hw)
    rw [← sum_fiberwise_of_maps_to (memAt H ht le_rfl)]
    apply sum_congr rfl
    intro z hz
    rw [← prefixLaw q hq t ht z hz,sum_mul]
    refine sum_congr rfl fun ω hw => ?_
    rw [(mem_filter.mp hw).2]
  have cn (t z) : 0 ≤ χ t z := by
    induction t generalizing z with
    | zero => exact hc z
    | succ t ih => exact mul_nonneg (ih (up z)) (hc z)
  have mn (i) (v : E i → ℝ) (hv : v ∈ Q i) (t z) : 0 ≤ mass i v t z := by
    unfold mass
    split
    · exact zero_le_one
    · exact hv.1 _
  have lawNN (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i)
      (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) : 0 ≤ law q t z := by
    rw [factor q hq t ht z hz]
    exact mul_nonneg (mul_nonneg (cn t z) (mn _ _ (hq false) t z)) (mn _ _ (hq true) t z)
  have parent (i) (v : E i → ℝ) (t : ℕ) (ht : t < H) (z) (hz : z ∈ nodes (t+1)) :
      m i v (own i (act i z)) = mass i v t (up z) := by
    unfold m mass
    rw [hlegal t ht z hz i,hrec t ht _ (hprev t ht z hz) i]
    split <;> rfl
  have massLE (i) (v : E i → ℝ) (hv : v ∈ Q i)
      (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) : mass i v t z ≤ 1 := by
    induction t generalizing z with
    | zero => simp [mass]
    | succ t ih =>
      have le := single_le_sum (f:=v) (fun b _ => hv.1 b)
        ((mem i (own i (act i z)) (act i z)).mpr rfl)
      rw [hv.2,parent i v t ht z hz] at le
      exact le.trans (ih (by omega) _ (hprev t ht z hz))
  have stepU (i) (t : ℕ) (ht : t < H) (z) (hz : z ∈ nodes (t+1)) :
      mass i (u i) (t+1) z = mass i (u i) t (up z) *
        (1 / ((menu i (obs i (up z))).card:ℝ)) := by
    have eq := ((realize i (u i) (hu i)).1 (act i z)).2
    rw [parent i _ t ht z hz,huπ,hlegal t ht z hz i] at eq
    exact eq
  have positive (i) (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
      0 < mass i (u i) t z := by
    induction t generalizing z with
    | zero => simp [mass]
    | succ t ih =>
      rw [stepU i t ht z hz]
      exact mul_pos (ih (by omega) _ (hprev t ht z hz)) (one_div_pos.mpr (size i _))
  constructor
  · intro t ht z hz
    constructor
    · intro hz'
      refine ⟨u,hu,?_⟩
      rw [factor u hu t ht z hz]
      exact mul_pos (mul_pos hz' (positive false t ht z hz)) (positive true t ht z hz)
    · rintro ⟨q,hq,hpos⟩
      by_contra! h
      rw [factor q hq t ht z hz,le_antisymm h (cn _ _),zero_mul,zero_mul] at hpos
      exact lt_irrefl _ hpos
  -- Every action at a reachable menu has at least one reachable successor.
  have nextMenu (i) (t : ℕ) (ht : t < H) (y) (hy : y ∈ nodes t) (cy : 0 < χ t y) :
      menu i (obs i y) ⊆ A i (t+1) := by
    have pair (a b) (ha : own false a = obs false y) (hb : own true b = obs true y) :
        a ∈ A false (t+1) ∧ b ∈ A true (t+1) := by
      let S := (nodes (t+1)).filter fun z => up z = y ∧ act false z = a ∧ act true z = b
      have ex : ∃ z ∈ S, 0 < c z := by
        by_contra! h
        have en : ∑ z ∈ S, c z = 0 := sum_eq_zero fun z hz => le_antisymm (h z hz) (hc z)
        have eq : ∑ z ∈ S, c z = 1 := kernel t ht y hy a b ha hb
        exact zero_ne_one (en.symm.trans eq)
      obtain ⟨z,hz,hpos⟩ := ex
      obtain ⟨hz',hy',ha',hb'⟩ := mem_filter.mp hz
      have good : z ∈ (nodes (t+1)).filter (fun z => 0 < χ (t+1) z) := by
        refine mem_filter.mpr ⟨hz',?_⟩
        change 0 < χ t (up z) * c z
        rw [hy']
        exact mul_pos cy hpos
      exact ⟨mem_image.mpr ⟨z,good,ha'⟩,mem_image.mpr ⟨z,good,hb'⟩⟩
    intro e he
    have ee := (mem i _ e).mp he
    cases i
    · obtain ⟨b,hb⟩ := hmenu true (obs true y)
      exact (pair e b ee hb).1
    · obtain ⟨a,ha⟩ := hmenu false (obs false y)
      exact (pair a e ha ee).2
  -- Project all actions outside the path menu onto their own previous action.
  -- This image covers every old action except possibly the path action.
  let width := fun i (t : ℕ) => if t=0 then 1 else (A i t).card
  have growWidth (i) (t : ℕ) (ht : t < H) (y) (hy : y ∈ nodes t) (cy : 0 < χ t y) :
      width i t + ((menu i (obs i y)).card - 1) ≤ width i (t+1) := by
    have sub := nextMenu i t ht y hy cy
    have lb := card_le_card sub
    have mp : 0 < (menu i (obs i y)).card := by exact_mod_cast size i (obs i y)
    simp only [width, Nat.succ_ne_zero, if_false]
    by_cases h : t = 0
    · rw [if_pos h]
      omega
    rw [if_neg h]
    let other := A i (t+1) \ menu i (obs i y)
    let prev := fun e => (par i (own i e)).getD (act i y)
    have cover : A i t ⊆ insert (act i y) (other.image prev) := by
      intro a ha
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
      obtain ⟨hw',cw⟩ := mem_filter.mp hw
      obtain ⟨e,he⟩ := hmenu i (obs i w)
      have past : par i (own i e) = some (act i w) := by
        rw [he,hrec t ht w hw' i,if_neg h]
      refine mem_insert.mpr ?_
      by_cases hwEq : act i w = act i y
      · exact Or.inl hwEq
      right
      refine mem_image.mpr ⟨e,mem_sdiff.mpr ⟨nextMenu i t ht w hw' cw ((mem i _ e).mpr he),?_⟩,?_⟩
      · intro same
        rw [(mem i _ e).mp same,hrec t ht y hy i,if_neg h] at past
        exact hwEq (Option.some.inj past.symm)
      · simp [prev,past]
    have ca := (card_le_card cover).trans (card_insert_le _ _)
    have cb : (other.image prev).card ≤ other.card := card_image_le
    have cc : other.card = (A i (t+1)).card - (menu i (obs i y)).card :=
      card_sdiff_of_subset sub
    omega
  let path := fun (w : Z) (t : ℕ) => (up^[H-t]) w
  have predPath (w t) (ht : t < H) : up (path w (t+1)) = path w t := by
    unfold path
    rw [show H-t=(H-(t+1))+1 by omega,Function.iterate_succ_apply']
  have prefixes (w) (hw : w ∈ nodes H) (cw : 0 < χ H w) (t : ℕ) (ht : t ≤ H) :
      path w t ∈ nodes t ∧ 0 < χ t (path w t) := by
    induction ht using Nat.decreasingInduction with
    | self => simpa [path] using And.intro hw cw
    | of_succ t ht ih =>
      rw [← predPath w t ht]
      refine ⟨hprev t ht _ ih.1,?_⟩
      have cp : 0 < χ t (up (path w (t+1))) * c (path w (t+1)) := ih.2
      exact pos_of_mul_pos_left cp (hc _)
  let choices := fun i w (j : Fin H) => (menu i (obs i (path w j.val))).card - 1
  -- Adding a depth includes one more term in both the departure count
  -- and the product giving the uniform realization mass.
  have prefixBound (i w) (hw : w ∈ nodes H) (cw : 0 < χ H w) (t : ℕ) (ht : t ≤ H) :
      1 + (∑ j : Fin H, if j.val < t then choices i w j else 0) ≤ width i t ∧
      (∏ j : Fin H, if j.val < t then 1 / ((choices i w j : ℝ)+1) else 1) =
        mass i (u i) t (path w t) := by
    induction t with
    | zero => simp [width,mass]
    | succ t ih =>
      let a : Fin H := ⟨t,ht⟩
      have sumStep (j : Fin H) :
          (if j.val < t+1 then choices i w j else 0) =
          (if j.val < t then choices i w j else 0) +
          (if j = a then choices i w j else 0) := by
        by_cases e : j = a
        · subst j
          simp [a]
        have ne : j.val ≠ t := fun eq => e (Fin.ext eq)
        simp only [if_neg e,add_zero,show j.val < t+1 ↔ j.val < t by omega]
      have prodStep (j : Fin H) :
          (if j.val < t+1 then 1 / ((choices i w j : ℝ)+1) else 1) =
          (if j.val < t then 1 / ((choices i w j : ℝ)+1) else 1) *
          (if j = a then 1 / ((choices i w j : ℝ)+1) else 1) := by
        by_cases e : j = a
        · subst j
          simp [a]
        have ne : j.val ≠ t := fun eq => e (Fin.ext eq)
        simp only [if_neg e,mul_one,show j.val < t+1 ↔ j.val < t by omega]
      obtain ⟨count,retain⟩ := ih (by omega)
      have good := prefixes w hw cw t (by omega)
      constructor
      · simp only [sumStep,sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true,← add_assoc]
        exact (Nat.add_le_add_right count (choices i w a)).trans
          (growWidth i t ht _ good.1 good.2)
      · have pos : 0 < (menu i (obs i (path w t))).card := by exact_mod_cast size i _
        have eq : (choices i w a : ℝ) + 1 = ((menu i (obs i (path w t))).card:ℝ) := by
          exact_mod_cast Nat.sub_add_cancel pos
        simp only [prodStep,prod_mul_distrib,Finset.prod_ite_eq',mem_univ,if_true]
        rw [retain,eq,stepU i t ht _ (prefixes w hw cw (t+1) ht).1,predPath w t ht]
  have cost (i w) (hw : w ∈ nodes H) (cw : 0 < χ H w) : B (choices i w) ≤ extra i := by
    have count : (∑ h : Fin H, (1 + ∑ j : Fin H, if j ≤ h then choices i w j else 0)) =
        H + B (choices i w) := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_comm]
      unfold B
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter]
      have eq : univ.filter (fun h : Fin H => j ≤ h) = Ici j := by ext; simp
      rw [eq,sum_const,Fin.card_Ici,smul_eq_mul]
    suffices H + B (choices i w) ≤ H + extra i by omega
    rw [← count]
    refine le_trans (sum_le_sum fun h _ => ?_) (budget i)
    simpa only [Nat.lt_succ_iff,Fin.le_def,width,Nat.succ_ne_zero,if_false] using
      (prefixBound i w hw cw (h.val+1) h.isLt).1
  have retention (i w) (hw : w ∈ nodes H) (cw : 0 < χ H w) (h : Fin H) :
      p (choices i w) h = u i (act i (path w (h.val+1))) := by
    simpa only [p,Nat.lt_succ_iff,Fin.le_def,mass,Nat.succ_ne_zero,if_false] using
      (prefixBound i w hw cw (h.val+1) h.isLt).2
  let allowed (E : ℕ) : Finset (Fin H → ℕ) :=
    (Fintype.piFinset (fun _ => range (E+1))).filter fun k => B k ≤ E
  have spec (k : Fin H → ℕ) (E : ℕ) : k ∈ allowed E ↔ B k ≤ E := by
    simp only [allowed, mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    intro j
    have e : (H-j.val)*k j ≤ B k := single_le_sum (f := fun z => (H-z.val)*k z)
      (fun z _ => Nat.zero_le _) (mem_univ j)
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left (k j) (Nat.sub_pos_of_lt j.isLt)).trans (e.trans h))
  have ne (E : ℕ) : (allowed E).Nonempty :=
    ⟨fun _ => 0,(spec _ _).mpr (by simp [B])⟩
  obtain ⟨⟨k,l⟩, hkl, best⟩ := exists_max_image ((allowed (extra false)) ×ˢ (allowed (extra true)))
    (fun z => R z.1 z.2) ((ne (extra false)).product (ne (extra true)))
  have hk := (spec k (extra false)).mp (mem_product.mp hkl).1
  have hl := (spec l (extra true)).mp (mem_product.mp hkl).2
  have maxR (u v : Fin H → ℕ) (hu : B u ≤ (extra false)) (hv : B v ≤ (extra true)) : R u v ≤ R k l :=
    best (u,v) (mem_product.mpr ⟨(spec _ _).mpr hu,(spec _ _).mpr hv⟩)
  refine ⟨k,l,hk,hl,maxR,u,hu,huπ,?_⟩
  intro q hq
  let swap := fun i => Function.update q i (u i)
  have feasible (i j) : swap i j ∈ Q j := by
    by_cases eq : j = i
    · subst j
      simpa [swap] using hu i
    · simpa [swap,eq] using hq j
  -- In the law with player i uniform, the common mass retained from q
  -- dominates the original law times the uniform realization coordinate.
  have dominate (i) (t : ℕ) (ht : t < H) (z) (hz : z ∈ nodes (t+1)) :
      law q (t+1) z * u i (act i z) ≤ law (swap i) (t+1) z := by
    have le : q i (act i z) ≤ 1 := massLE i _ (hq i) (t+1) ht z hz
    have hn := lawNN _ (feasible i) (t+1) ht z hz
    calc
      _ = law (swap i) (t+1) z * q i (act i z) := by
        rw [factor q hq _ ht z hz,factor _ (feasible i) _ ht z hz]
        cases i <;> simp [swap,mass] <;> ring
      _ ≤ _ := mul_le_of_le_one_right hn le
  let keep := fun z => min (u false (act false z)) (u true (act true z))
  have stage (h : Fin H) :
      (∑ z ∈ nodes (h.val+1), law (swap true) (h.val+1) z * reward z) -
      (∑ z ∈ nodes (h.val+1), law (swap false) (h.val+1) z * reward z) ≤
      ∑ w ∈ nodes H, law q H w * (1 - keep (path w (h.val+1))) := by
    have marginal := mapPrefix q hq (h.val+1) h.isLt (fun z => 1 - keep z)
    refine le_trans ?_ marginal.ge
    let t := h.val+1
    have point (z) (hz : z ∈ nodes t) :
        law q t z * keep z ≤ law (swap true) t z * (1 - reward z) +
          law (swap false) t z * reward z := by
      have lo := lawNN q hq t h.isLt z hz
      have hx := (mul_le_mul_of_nonneg_left (min_le_left (u false (act false z))
        (u true (act true z))) lo).trans (dominate false h.val h.isLt z hz)
      have hy := (mul_le_mul_of_nonneg_left (min_le_right (u false (act false z))
        (u true (act true z))) lo).trans (dominate true h.val h.isLt z hz)
      calc
        _ = law q t z * keep z * (1 - reward z) + law q t z * keep z * reward z := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (hr z).2))
          (mul_le_mul_of_nonneg_right hx (hr z).1)
    have bound := sum_le_sum point
    simp only [mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,
      norm _ (feasible true) t h.isLt] at bound
    simp only [mul_sub,mul_one,sum_sub_distrib,norm q hq (h.val+1) h.isLt]
    dsimp only [t] at bound
    linarith only [bound]
  unfold J
  rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum (fun h _ => stage h)) ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ w ∈ nodes H, law q H w * R k l := by
      refine sum_le_sum fun w hw => ?_
      rw [← mul_sum]
      by_cases cw : 0 < χ H w
      · apply mul_le_mul_of_nonneg_left _ (lawNN q hq H le_rfl w hw)
        refine le_trans (le_of_eq ?_) (maxR _ _ (cost false w hw cw) (cost true w hw cw))
        unfold R
        refine sum_congr rfl fun h _ => ?_
        rw [retention false w hw cw h,retention true w hw cw h]
      · have null := le_antisymm (le_of_not_gt cw) (cn H w)
        rw [factor q hq H le_rfl w hw,null,zero_mul,zero_mul,zero_mul,zero_mul]
    _ = _ := by rw [← sum_mul,norm q hq H le_rfl,one_mul]

open MeasureTheory

/- The training criterion at the end of Appendix F. G indexes games.
   The expectation lower bound may hold for just one fixed game. -/
theorem result {G Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H ε δ R : ℝ) (he : ε ≤ H)
    (gap : G → Ω → ℝ) (hm : ∀ g, Measurable (gap g))
    (hb : ∀ g w, gap g w ∈ Set.Icc (0:ℝ) H)
    (hard : ∃ g, R ≤ ∫ w, gap g w ∂μ)
    (good : ∀ g, 1 - δ ≤ μ.real {w | gap g w ≤ ε}) :
    R ≤ ε + (H - ε) * δ := by
  obtain ⟨g,hg⟩ := hard
  let S := {w | gap g w ≤ ε}
  have hs : MeasurableSet S := measurableSet_le (hm g) measurable_const
  have fail : μ.real Sᶜ ≤ δ := by
    rw [probReal_compl_eq_one_sub hs]
    have p : 1 - δ ≤ μ.real S := good g
    linarith only [p]
  have hi : Integrable (gap g) μ := by
    apply Integrable.of_bound (hm g).aestronglyMeasurable H
    exact ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hb g w).1]; exact (hb g w).2
  have hc : Integrable (fun _ : Ω => ε) μ := integrable_const _
  have hf : Integrable (Sᶜ.indicator (fun _ : Ω => H - ε)) μ :=
    (integrable_const _).indicator hs.compl
  refine hg.trans ?_
  calc
    _ ≤ ∫ w, ε + Sᶜ.indicator (fun _ => H - ε) w ∂μ := by
      apply integral_mono hi (hc.add hf)
      intro w
      change gap g w ≤ ε + Sᶜ.indicator (fun _ => H - ε) w
      by_cases hw : w ∈ S
      · rw [Set.indicator_of_notMem (show w ∉ Sᶜ from fun h => h hw),add_zero]
        exact hw
      · rw [Set.indicator_of_mem (show w ∈ Sᶜ from hw),add_comm ε,sub_add_cancel]
        exact (hb g w).2
    _ = ε + (H - ε) * μ.real Sᶜ := by
      rw [integral_add hc hf,integral_const,probReal_univ,one_smul,
        integral_indicator_const _ hs.compl,smul_eq_mul,mul_comm]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left fail (sub_nonneg.mpr he))

end AdaptiveFTRL.Foundations.RadiusUpper
