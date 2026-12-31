import Mathlib

namespace AdaptiveFTRL.Foundations.RadiusJoint
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 12000
open Finset MeasureTheory
open scoped Classical

/- Theorem 24. A single rule receives a seed, the player, a private
   record, and the number of actions currently available. It returns
   the probabilities in the displayed order. The record has an arbitrary
   information-set tag and space for earlier menu sizes and choices.
   One rule is used for both presentations of a game below.

   trees uses arbitrary finite chance trees with perfect recall. A best
   response may use any feasible realization plan. The other player
   uses the actual behavioral probabilities returned by the rule.
   chains uses the private histories and realization flows of the hidden
   sequences. An unplayed suffix of a sampled tape has no effect after
   the first departure. PrivateTape proves the prefix transition law.
   No stage reward is seen before the end of the episode.

   We take the infimum of all attainable common upper bounds, so no
   boundedness convention for a supremum over an empty class is needed.
   The two presentations are quantified separately. The statement does
   not identify their underlying dependent types. -/
theorem result (H X Y : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    let Record := ℕ × (Fin H → ℕ × ℕ)
    let Rule := Bool → Ω → Record → ℕ → ℕ → ℝ
    let valid := fun d : Rule => ∀ i w h n,
      (∀ a : Fin (n+1), 0 ≤ d i w h (n+1) a.val) ∧
      (∑ a : Fin (n+1), d i w h (n+1) a.val) = 1
    let unif : Rule := fun _ _ _ n _ => 1 / (n:ℝ)
    let B := fun k : Fin H → ℕ => ∑ j, (H-j.val)*k j
    let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
    let p := fun (k : Fin H → ℕ) (h : Fin H) =>
      ∏ j : Fin H, if j ≤ h then 1 / ((k j : ℝ)+1) else 1
    let R := fun k l => ∑ h : Fin H, (1 - min (p k h) (p l h))
    let cut := fun (u : Fin H → ℕ) (n : ℕ) (x : P u) (j : Fin H) =>
      if j.val < n then x j else 0
    let menu := fun (u : Fin H → ℕ) (s x : P u) (j : Fin H) =>
      if cut u j.val x = cut u j.val s then (univ : Finset (Fin (u j+1))) else {0}
    let play := fun (u : Fin H → ℕ) (s x : P u) (j : Fin H) =>
      if cut u j.val x = cut u j.val s then x j else 0
    let paths := fun (u : Fin H → ℕ) (s : P u) (n : ℕ) =>
      univ.image (fun x => cut u n (play u s x))
    let Q := fun u => {d : P u → ℝ | (∀ x, 0 ≤ d x) ∧ (∑ x, d x) = 1}
    let realPlan := fun u (s : P u) (d : P u → ℝ) (n : ℕ) (z : P u) =>
      ∑ x, if cut u n (play u s x) = z then d x else 0
    let flows := fun u (s : P u) => {q : ℕ → P u → ℝ |
      q 0 (cut u 0 s) = 1 ∧
      (∀ n ≤ H, ∀ z, 0 ≤ q n z) ∧
      (∀ n ≤ H, ∀ z, z ∉ paths u s n → q n z = 0) ∧
      (∀ n < H, ∀ z, q n z = ∑ y, if cut u n y = z then q (n+1) y else 0)}
    let beh := fun (u : Fin H → ℕ) (q : (j : Fin H) → P u → Fin (u j+1) → ℝ) (x : P u) =>
      ∏ j, q j (cut u j.val x) (x j)
    let hit := fun u (s x : P u) (h : Fin H) =>
      if cut u (h.val+1) (play u s x) = cut u (h.val+1) s then (1:ℝ) else 0
    let reward := fun k l (s : P k) (t : P l) (x : P k) (y : P l) (h : Fin H) =>
      if p k h ≤ p l h then hit k s x h else 1 - hit l t y h
    let J := fun k l s t (a : P k → ℝ) (b : P l → ℝ) =>
      ∑ h, ∑ x, a x * ∑ y, b y * reward k l s t x y h
    let gap := fun k l s t a b =>
      sSup ((fun c => J k l s t c b) '' Q k) - sInf (J k l s t a '' Q l)
    let Jf := fun k l (s : P k) (t : P l) (q : ℕ → P k → ℝ) (r : ℕ → P l → ℝ) =>
      ∑ h : Fin H, if p k h ≤ p l h then q (h.val+1) (cut k (h.val+1) s)
        else 1 - r (h.val+1) (cut l (h.val+1) t)
    let record := fun (u : Fin H → ℕ) (j : Fin H) (z : P u) =>
      ((0:ℕ), fun i : Fin H => if i.val < j.val then (u i+1, (z i).val) else (0,0))
    let seen := fun u (s : P u) (j : Fin H) (z : P u) =>
      ((0:ℕ), fun i : Fin H => if i.val < j.val then ((menu u s z i).card, (z i).val) else (0,0))
    let full := fun (d : Rule) (i : Bool) w (u : Fin H → ℕ) (j : Fin H) (z : P u)
        (a : Fin (u j+1)) => d i w (record u j z) (u j+1) a.val
    let tape := fun d i w u => beh u (full d i w u)
    let actual := fun d u v s t w =>
      sSup ((fun q => Jf u v s t q (realPlan v t (tape d true w v))) '' flows u s) -
      sInf (Jf u v s t (realPlan u s (tape d false w u)) '' flows v t)
    let chains := fun d r => ∀ u v, B u ≤ X → B v ≤ Y → ∀ s t,
      Integrable (actual d u v s t) μ ∧ (∫ w, actual d u v s t w ∂μ) ≤ r
    let ext := fun i : Bool => if i then Y else X
    let trees := fun (d : Rule) (r : ℝ) =>
      ∀ {Z : Type} (nodes : ℕ → Finset Z) (up : Z → Z)
    (Obs E : Bool → Type) (ft : ∀ i, Fintype (E i))
    (own : ∀ i, E i → Obs i) (obs : ∀ i, Z → Obs i) (act : ∀ i, Z → E i)
    (par : ∀ i, Obs i → Option (E i)) (dep : ∀ i, Obs i → ℕ)
    (_hmenu : ∀ i x, ∃ e, own i e = x)
    (_hdep : ∀ i x, dep i x < H)
    (_hpar : ∀ i x e, par i x = some e → dep i (own i e) < dep i x)
    (_hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
    (_hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z))
    (_hrec : ∀ t < H, ∀ z ∈ nodes t, ∀ i,
        par i (obs i z) = if t=0 then none else some (act i z))
    (c : Z → ℝ) (_hc : ∀ z, 0 ≤ c z) (_init : ∑ z ∈ nodes 0, c z = 1)
    (_kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
    (reward : Z → ℝ) (_hr : ∀ z, reward z ∈ Set.Icc (0:ℝ) 1),
    letI : ∀ i, Fintype (E i) := ft
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let m := fun i (u : E i → ℝ) x => (par i x).elim (1:ℝ) u
    let Q := fun i => {u : E i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = m i u x}
    let π := fun i (u : E i → ℝ) e =>
      if m i u (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ)
      else u e / m i u (own i e)
    let χ : ℕ → Z → ℝ := Nat.rec (motive := fun _ => Z → ℝ) c
      (fun _ prev z => prev (up z) * c z)
    let A := fun i t => ((nodes t).filter fun z => 0 < χ t z).image (act i)
    (∀ i, (∑ h : Fin H, (A i (h.val+1)).card) ≤ H + ext i) →
    ∀ (code : ∀ i, Obs i → Record) (num : ∀ i, E i → ℕ),
    (∀ i x, Set.BijOn (num i) (menu i x : Set (E i)) (Set.Iio (menu i x).card)) →
    let playProb := fun i w e => d i w (code i (own i e)) (menu i (own i e)).card (num i e)
    let payoff := fun (f : E false → ℝ) (g : E true → ℝ) =>
      let law := Nat.rec (motive := fun _ => Z → ℝ) c (fun _ prev z =>
        prev (up z) * f (act false z) * g (act true z) * c z)
      ∑ h : Fin H, ∑ z ∈ nodes (h.val+1), law (h.val+1) z * reward z
    let regret := fun w =>
      sSup ((fun x => payoff (π false x) (playProb true w)) '' Q false) -
      sInf ((fun y => payoff (playProb false w) (π true y)) '' Q true)
    Integrable regret μ ∧ (∫ w, regret w ∂μ) ≤ r
    let possible := {r : ℝ | ∃ d : Rule, valid d ∧ trees d r ∧ chains d r}
    ∃ k l, B k ≤ X ∧ B l ≤ Y ∧
      (∀ u v, B u ≤ X → B v ≤ Y → R u v ≤ R k l) ∧
      valid unif ∧ trees unif (R k l) ∧ chains unif (R k l) ∧
      (∀ d, valid d → ∀ i w u s,
        realPlan u s (tape d i w u) 0 (cut u 0 s) = 1 ∧
        ∀ x (j : Fin H),
          let y := play u s x
          realPlan u s (tape d i w u) (j.val+1) (cut u (j.val+1) y) =
            realPlan u s (tape d i w u) j.val (cut u j.val y) *
              d i w (seen u s j y) (menu u s y j).card (y j).val) ∧
      (∀ d, valid d → ∀ u v s t w, actual d u v s t w =
        gap u v s t (tape d false w u) (tape d true w v)) ∧
      (∀ d, valid d → (∀ u v, B u ≤ X → B v ≤ Y → ∀ s t, Integrable (actual d u v s t) μ) →
        ∃ s t, R k l ≤ ∫ w, actual d k l s t w ∂μ) ∧
      IsLeast possible (R k l) ∧ sInf possible = R k l := by
  have general {Z : Type} (H : ℕ) (nodes : ℕ → Finset Z) (up : Z → Z)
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
      let mass := fun i (u : E i → ℝ) (t : ℕ) z => if t=0 then 1 else u (act i z)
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
  have extrema (E : Bool → Type) (Q : ∀ i, Set (E i → ℝ)) (u : ∀ i, E i → ℝ)
      (hu : ∀ i, u i ∈ Q i) (J : (∀ i, E i → ℝ) → ℝ) (R : ℝ)
      (dev : ∀ q : ∀ i, E i → ℝ, (∀ i, q i ∈ Q i) →
        J (Function.update q true (u true)) - J (Function.update q false (u false)) ≤ R) :
      let row := fun a => J (Function.update u false a)
      let col := fun b => J (Function.update u true b)
      let gap := sSup (row '' Q false) - sInf (col '' Q true)
      0 ≤ gap ∧ gap ≤ R := by
    intro row col gap
    have pair (x) (hx : x ∈ row '' Q false) (y) (hy : y ∈ col '' Q true) :
        x - y ≤ R := by
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      let q := Function.update (Function.update u false a) true b
      have hq : ∀ i, q i ∈ Q i := by
        intro i
        cases i
        · simpa [q] using ha
        · simpa [q] using hb
      have xeq : Function.update q true (u true) = Function.update u false a := by
        funext i
        cases i <;> simp [q]
      have yeq : Function.update q false (u false) = Function.update u true b := by
        funext i
        cases i <;> simp [q]
      have bound := dev q hq
      rw [xeq,yeq] at bound
      exact bound
    have xr : J u ∈ row '' Q false := ⟨u false,hu false,by simp [row]⟩
    have yc : J u ∈ col '' Q true := ⟨u true,hu true,by simp [col]⟩
    constructor
    · have upper : BddAbove (row '' Q false) :=
        ⟨R + J u,fun x hx => sub_le_iff_le_add.mp (pair x hx _ yc)⟩
      have lower : BddBelow (col '' Q true) := by
        refine ⟨J u - R,fun y hy => ?_⟩
        linarith only [pair _ xr y hy]
      exact sub_nonneg.mpr ((csInf_le lower yc).trans (le_csSup upper xr))
    · apply sub_le_iff_le_add.mpr
      refine csSup_le ⟨_,xr⟩ (fun x hx => ?_)
      have bound : x - R ≤ sInf (col '' Q true) := by
        refine le_csInf ⟨_,yc⟩ (fun y hy => ?_)
        linarith only [pair x hx y hy]
      linarith only [bound]
  have hidden (H X Y : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] :
      let B := fun k : Fin H → ℕ => ∑ j, (H-j.val)*k j
      let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
      let p := fun (k : Fin H → ℕ) (h : Fin H) =>
        ∏ j : Fin H, if j ≤ h then 1 / ((k j : ℝ)+1) else 1
      let R := fun k l => ∑ h : Fin H, (1 - min (p k h) (p l h))
      let cut := fun (u : Fin H → ℕ) (n : ℕ) (x : P u) (j : Fin H) =>
        if j.val < n then x j else 0
      let menu := fun (u : Fin H → ℕ) (s x : P u) (j : Fin H) =>
        if cut u j.val x = cut u j.val s then (univ : Finset (Fin (u j+1))) else {0}
      let play := fun (u : Fin H → ℕ) (s x : P u) (j : Fin H) =>
        if cut u j.val x = cut u j.val s then x j else 0
      let paths := fun (u : Fin H → ℕ) (s : P u) (n : ℕ) =>
        univ.image (fun x => cut u n (play u s x))
      let Q := fun u => {d : P u → ℝ | (∀ x, 0 ≤ d x) ∧ (∑ x, d x) = 1}
      let realPlan := fun u (s : P u) (d : P u → ℝ) (n : ℕ) (z : P u) =>
        ∑ x, if cut u n (play u s x) = z then d x else 0
      let flows := fun u (s : P u) => {q : ℕ → P u → ℝ |
        q 0 (cut u 0 s) = 1 ∧
        (∀ n ≤ H, ∀ z, 0 ≤ q n z) ∧
        (∀ n ≤ H, ∀ z, z ∉ paths u s n → q n z = 0) ∧
        (∀ n < H, ∀ z, q n z = ∑ y, if cut u n y = z then q (n+1) y else 0)}
      let beh := fun (u : Fin H → ℕ) (q : (j : Fin H) → P u → Fin (u j+1) → ℝ) (x : P u) =>
        ∏ j, q j (cut u j.val x) (x j)
      let hit := fun u (s x : P u) (h : Fin H) =>
        if cut u (h.val+1) (play u s x) = cut u (h.val+1) s then (1:ℝ) else 0
      let reward := fun k l (s : P k) (t : P l) (x : P k) (y : P l) (h : Fin H) =>
        if p k h ≤ p l h then hit k s x h else 1 - hit l t y h
      let J := fun k l s t (a : P k → ℝ) (b : P l → ℝ) =>
        ∑ h, ∑ x, a x * ∑ y, b y * reward k l s t x y h
      let gap := fun k l s t a b =>
        sSup ((fun c => J k l s t c b) '' Q k) - sInf (J k l s t a '' Q l)
      let Jf := fun k l (s : P k) (t : P l) (q : ℕ → P k → ℝ) (r : ℕ → P l → ℝ) =>
        ∑ h : Fin H, if p k h ≤ p l h then q (h.val+1) (cut k (h.val+1) s)
          else 1 - r (h.val+1) (cut l (h.val+1) t)
      let Tx := (u : Fin H → ℕ) → (Fin H → ℕ) → Ω → P u → ℝ
      let Ty := (Fin H → ℕ) → (v : Fin H → ℕ) → Ω → P v → ℝ
      let U := fun u (_ : P u) => 1 / (Fintype.card (P u) : ℝ)
      let ux : Tx := fun u _ _ => U u
      let uy : Ty := fun _ v _ => U v
      let admissible := fun (a : Tx) (b : Ty) =>
        ∀ u v, B u ≤ X → B v ≤ Y →
          (∀ w, a u v w ∈ Q u) ∧ (∀ w, b u v w ∈ Q v) ∧
          ∀ s t, Integrable (fun w => gap u v s t (a u v w) (b u v w)) μ
      let risks := fun (a : Tx) (b : Ty) => {z : ℝ |
        ∃ u v, B u ≤ X ∧ B v ≤ Y ∧ ∃ s t,
          (∫ w, gap u v s t (a u v w) (b u v w) ∂μ) = z}
      let scores := {z : ℝ | ∃ a b, admissible a b ∧ sSup (risks a b) = z}
      (∀ u (s : P u),
        (∀ x j, play u s x j ∈ menu u s (play u s x) j) ∧
        (∀ x, (∀ j, x j ∈ menu u s x j) → play u s x = x) ∧
        (∀ n, n ≤ H → (paths u s n).card =
           1 + ∑ j : Fin H, if j.val < n then u j else 0) ∧
        (∑ h : Fin H, (paths u s (h.val+1)).card) = H + B u) ∧
      (∀ u s q, q ∈ flows u s ↔ ∃ d ∈ Q u, ∀ n ≤ H, q n = realPlan u s d n) ∧
      (∀ u (q : (j : Fin H) → P u → Fin (u j+1) → ℝ),
        (∀ j z a, 0 ≤ q j z a) → (∀ j z, ∑ a, q j z a = 1) →
        beh u q ∈ Q u ∧
        ∀ j (s : P u),
          (∑ x, beh u q x * hit u s x j) =
          (∑ x, beh u q x * if cut u j.val x = cut u j.val s then (1:ℝ) else 0) *
            q j (cut u j.val s) (s j)) ∧
      (∀ k l s t x y h, reward k l s t x y h ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ k l s t d e, d ∈ Q k → e ∈ Q l →
        gap k l s t d e =
          sSup ((fun q => Jf k l s t q (realPlan l t e)) '' flows k s) -
          sInf (Jf k l s t (realPlan k s d) '' flows l t)) ∧
      (∀ u, U u = beh u (fun j _ _ => 1 / ((u j : ℝ)+1))) ∧
      (∀ u v s t, gap u v s t (U u) (U v) = R u v) ∧
      admissible ux uy ∧
      (∀ a b, admissible a b → IsGreatest (risks a b) (sSup (risks a b))) ∧
      ∃ k l, B k ≤ X ∧ B l ≤ Y ∧
        (∀ u v, B u ≤ X → B v ≤ Y → R u v ≤ R k l) ∧
        (∀ a b, admissible a b → ∃ s t,
          R k l ≤ ∫ w, gap k l s t (a k l w) (b k l w) ∂μ) ∧
        IsGreatest (risks ux uy) (R k l) ∧
        IsLeast scores (R k l) ∧ sInf scores = R k l := by
    intro B P p R cut menu play paths Q realPlan flows beh hit reward J gap Jf
      Tx Ty U ux uy admissible risks scores
    have eqcut (u : Fin H → ℕ) (n : ℕ) (x s : P u) :
        cut u n x = cut u n s ↔ ∀ i : Fin H, i.val < n → x i = s i := by
      constructor
      · intro he i hi
        simpa only [cut, hi, if_true] using congrFun he i
      · intro he
        funext i
        by_cases hi : i.val < n
        · simp [cut, hi, he i hi]
        · simp [cut, hi]
    have next (u : Fin H → ℕ) (j : Fin H) (x s : P u) :
        cut u (j.val+1) x = cut u (j.val+1) s ↔
        cut u j.val x = cut u j.val s ∧ x j = s j := by
      rw [eqcut, eqcut]
      refine ⟨fun h => ⟨fun i hi => h i (by omega), h j (by omega)⟩, ?_⟩
      rintro ⟨h,hj⟩ i hi
      by_cases e : i = j
      · exact e.symm ▸ hj
      · have hne : i.val ≠ j.val := fun he => e (Fin.ext he)
        exact h i (by omega)
    have match_play (u : Fin H → ℕ) (s x : P u) (n : ℕ) (hn : n ≤ H) :
        cut u n (play u s x) = cut u n s ↔ cut u n x = cut u n s := by
      induction n with
      | zero => simp [cut]
      | succ n ih =>
        let j : Fin H := ⟨n,hn⟩
        change cut u (j.val+1) _ = cut u (j.val+1) _ ↔ cut u (j.val+1) _ = cut u (j.val+1) _
        rw [next,next,ih (by omega)]
        by_cases e : cut u j.val x = cut u j.val s
        · have en : cut u n x = cut u n s := e
          simp [play,e,en]
        · have en : cut u n x ≠ cut u n s := e
          simp [e,en]
    have legal (u : Fin H → ℕ) (s x : P u) (j : Fin H) :
        play u s x j ∈ menu u s (play u s x) j := by
      simp only [menu, match_play u s x j.val j.isLt.le]
      split
      · exact mem_univ _
      · rename_i h
        simp [play,h]
    have fixed (u : Fin H → ℕ) (s x : P u) (hx : ∀ j, x j ∈ menu u s x j) :
        play u s x = x := by
      funext j
      by_cases he : cut u j.val x = cut u j.val s
      · simp [play,he]
      · have hz : x j = 0 := by simpa [menu,he] using hx j
        simp [play,he,hz]
    have self (u : Fin H → ℕ) (s : P u) : play u s s = s := by
      funext j
      simp [play]
    have old (u : Fin H → ℕ) (x : P u) (j : Fin H) (b : Fin (u j + 1))
        (n : ℕ) (hn : n ≤ j.val) :
        cut u n (Function.update x j b) = cut u n x := by
      apply (eqcut _ _ _ _).mpr
      intro i hi
      exact Function.update_of_ne (by intro h; subst i; omega) _ _
    have extend (u : Fin H → ℕ) (x : P u) (j : Fin H) :
        cut u (j.val+1) x = Function.update (cut u j.val x) j (x j) := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [cut]
      · have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rw [Function.update_of_ne hij]
        simp only [cut, show i.val < j.val+1 ↔ i.val < j.val by omega]
    have past_play (u : Fin H → ℕ) (s x : P u) (n : ℕ) (he : cut u n x = cut u n s) :
        cut u n (play u s x) = cut u n s := by
      apply (eqcut _ _ _ _).mpr
      intro i hi
      have eq := (eqcut _ _ _ _).mp he
      have earlier : cut u i.val x = cut u i.val s :=
        (eqcut _ _ _ _).mpr (fun r hr => eq r (lt_trans hr hi))
      simp [play,earlier,eq i hi]
    have width (u : Fin H → ℕ) (s : P u) (n : ℕ) (hn : n ≤ H) :
        (paths u s n).card = 1 + ∑ j : Fin H, if j.val < n then u j else 0 := by
      have onpath (m : ℕ) : cut u m s ∈ paths u s m :=
        mem_image.mpr ⟨s,mem_univ _,by rw [self]⟩
      induction n with
      | zero =>
        have e : paths u s 0 = {cut u 0 s} := by
          ext x
          constructor
          · intro hx
            obtain ⟨z,_,rfl⟩ := mem_image.mp hx
            simp [cut]
          · intro hx
            rw [mem_singleton.mp hx]
            exact onpath _
        simp [e]
      | succ n ih =>
        let j : Fin H := ⟨n,hn⟩
        let g := fun b : Fin (u j + 1) => Function.update (cut u j.val s) j b
        let A := (paths u s j.val).erase (cut u j.val s)
        let C := univ.image g
        have unchanged (x : P u) (hx : cut u j.val x ≠ cut u j.val s) :
            cut u (j.val+1) (play u s x) = cut u j.val (play u s x) := by
          rw [extend]
          have e : play u s x j = cut u j.val (play u s x) j := by
            have he : play u s x j = 0 := by simp [play,hx]
            rw [he]
            simp [cut]
          rw [e, Function.update_eq_self]
        have decomposition : paths u s (j.val+1) = A ∪ C := by
          ext y
          rw [mem_union]
          constructor
          · intro hy
            obtain ⟨x,_,rfl⟩ := mem_image.mp hy
            by_cases h : cut u j.val x = cut u j.val s
            · right
              refine mem_image.mpr ⟨play u s x j,mem_univ _,?_⟩
              rw [extend, past_play u s x j.val h]
            · left
              rw [unchanged x h]
              exact mem_erase.mpr ⟨mt (match_play u s x _ j.isLt.le).mp h,
                mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
          · rintro (ha|hc)
            · obtain ⟨hne,hmem⟩ := mem_erase.mp ha
              obtain ⟨x,_,rfl⟩ := mem_image.mp hmem
              exact mem_image.mpr ⟨x,mem_univ _,unchanged x (mt (past_play u s x _) hne)⟩
            · obtain ⟨b,_,rfl⟩ := mem_image.mp hc
              let x := Function.update s j b
              have he : cut u j.val x = cut u j.val s := old u s j b _ le_rfl
              have hj : play u s x j = b := by
                simp only [play,he,if_true]
                exact Function.update_self j b s
              refine mem_image.mpr ⟨x,mem_univ _,?_⟩
              rw [extend,past_play u s x _ he,hj]
        have disj : Disjoint A C := by
          apply disjoint_left.mpr
          intro y ha hc
          obtain ⟨b,_,rfl⟩ := mem_image.mp hc
          obtain ⟨hne,hmem⟩ := mem_erase.mp ha
          obtain ⟨x,_,hx⟩ := mem_image.mp hmem
          apply hne
          rw [← hx]
          apply (eqcut _ _ _ _).mpr
          intro i hi
          have ne : i ≠ j := by intro h; subst i; omega
          simpa only [cut,g,hi,if_true,Function.update_of_ne ne] using congrFun hx i
        have ca : A.card = (paths u s j.val).card - 1 := card_erase_of_mem (onpath _)
        have cc : C.card = u j + 1 := by
          have inj : Function.Injective g := by
            intro b c e
            simpa [g] using congrFun e j
          simp [C,card_image_of_injective _ inj]
        have step : (∑ i : Fin H, if i.val < j.val+1 then u i else 0) =
            (∑ i : Fin H, if i.val < j.val then u i else 0) + u j := by
          have single : (∑ i : Fin H, if i = j then u i else 0) = u j := by simp
          conv_rhs => rhs; rw [← single]
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          by_cases hij : i = j
          · subst i
            simp
          · have hn' : i.val ≠ j.val := fun e => hij (Fin.ext e)
            simp [hij,show i.val < j.val+1 ↔ i.val < j.val by omega]
        change (paths u s (j.val+1)).card = 1 + ∑ i : Fin H, if i.val < j.val+1 then u i else 0
        rw [decomposition,card_union_of_disjoint disj,ca,cc,step,ih (by omega)]
        simp only [j]
        omega
    have cost (u : Fin H → ℕ) (s : P u) :
        (∑ h : Fin H, (paths u s (h.val+1)).card) = H + B u := by
      simp_rw [fun h : Fin H => width u s (h.val+1) h.isLt]
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_comm]
      unfold B
      congr 1
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      have eq : univ.filter (fun h : Fin H => j.val < h.val+1) = Ici j := by
        ext h
        simp
      rw [eq,sum_const,Fin.card_Ici,smul_eq_mul]
    have correspondence (u : Fin H → ℕ) (s : P u) (q : ℕ → P u → ℝ) :
        q ∈ flows u s ↔ ∃ d ∈ Q u, ∀ n ≤ H, q n = realPlan u s d n := by
      have root (d : P u → ℝ) : realPlan u s d 0 (cut u 0 s) = ∑ x, d x := by
        unfold realPlan
        apply sum_congr rfl
        intro x _
        simp [cut]
      have parent (n : ℕ) (x : P u) : cut u n (cut u (n+1) x) = cut u n x := by
        apply (eqcut _ _ _ _).mpr
        intro j hj
        simp only [cut, show j.val < n+1 by omega, if_true]
      have flow (d : P u → ℝ) (n : ℕ) (z : P u) :
          realPlan u s d n z =
          ∑ y, if cut u n y = z then realPlan u s d (n+1) y else 0 := by
        let f (y x : P u) :=
          if cut u n y = z then (if cut u (n+1) (play u s x) = y then d x else 0) else 0
        have expand (y : P u) : (if cut u n y = z then realPlan u s d (n+1) y else 0) =
            ∑ x, f y x := by
          by_cases hy : cut u n y = z
          · simp only [hy,if_true,f,realPlan]
          · simp [f,hy]
        simp_rw [expand]
        rw [sum_comm]
        unfold realPlan
        apply sum_congr rfl
        intro x _
        rw [sum_eq_single (cut u (n+1) (play u s x))]
        · simp only [f,parent,if_true]
        · intro y _ hne
          simp [f,Ne.symm hne]
        · simp
      constructor
      · rintro ⟨unit,nonneg,supp,cons⟩
        have full (x : P u) : cut u H x = x := by
          funext j
          simp only [cut,Fin.isLt,if_true]
        have rep (n : ℕ) (hn : n ≤ H) : q n = realPlan u s (q H) n := by
          induction hn using Nat.decreasingInduction with
          | self =>
            funext z
            have each (x : P u) :
                (if cut u H (play u s x) = z then q H x else 0) =
                (if x = z then q H x else 0) := by
              by_cases hx : x ∈ paths u s H
              · obtain ⟨y,_,rfl⟩ := mem_image.mp hx
                rw [full,full,fixed u s _ (legal u s y)]
              · simp [supp H le_rfl _ hx]
            unfold realPlan
            simp_rw [each]
            rw [sum_eq_single z]
            · simp
            · intro x _ hne
              simp [hne]
            · simp
          | of_succ n hn ih =>
            funext z
            rw [cons n hn z,flow,ih]
        have total : (∑ x, q H x) = 1 := by
          rw [← root,← rep 0 (by omega),unit]
        exact ⟨q H,⟨nonneg H le_rfl,total⟩,rep⟩
      · rintro ⟨d,hd,rep⟩
        refine ⟨by rw [rep 0 (by omega),root,hd.2],?_,?_,?_⟩
        · intro n hn z
          rw [rep n hn]
          apply sum_nonneg
          intro x _
          split
          · exact hd.1 _
          · exact le_rfl
        · intro n hn z hz
          rw [rep n hn]
          apply sum_eq_zero
          intro x _
          exact if_neg (fun e => hz (mem_image.mpr ⟨x,mem_univ _,e⟩))
        · intro n hn z
          rw [rep n hn.le,rep (n+1) hn,flow]
    refine ⟨fun u s => ⟨legal u s, fixed u s, width u s, cost u s⟩,correspondence,?_,?_⟩
    · intro u q hn hq
      let C (j : Fin H) := (u j : ℝ) + 1
      have cp (j : Fin H) : 0 < C j := by unfold C; positivity
      let wt (n : ℕ) (x : P u) :=
        ∏ i : Fin H, if i.val < n then q i (cut u i.val x) (x i) else 1 / C i
      have initial : (∑ x : P u, wt 0 x) = 1 := by
        simp only [wt,Nat.not_lt_zero,if_false,sum_const,card_univ,nsmul_eq_mul]
        change (Fintype.card ((j : Fin H) → Fin (u j + 1)) : ℝ) * _ = _
        rw [Fintype.card_pi,Nat.cast_prod,← prod_mul_distrib]
        apply prod_eq_one
        intro i _
        simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
        exact mul_one_div_cancel (cp i).ne'
      have terminal : beh u q = wt H := by
        funext x
        simp only [wt,beh,Fin.isLt,if_true]
      have upd (j : Fin H) (x : P u) :
          wt (j.val+1) x = wt j.val x * (C j * q j (cut u j.val x) (x j)) := by
        have prod : C j * q j (cut u j.val x) (x j) =
            ∏ i : Fin H, if i = j then C j * q j (cut u j.val x) (x j) else 1 := by simp
        rw [prod]
        unfold wt
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        by_cases e : i = j
        · subst i
          simp only [Nat.lt_add_one,if_true,lt_self_iff_false,if_false,← mul_assoc]
          rw [one_div,inv_mul_cancel₀ (cp j).ne',one_mul]
        · have ine : i.val ≠ j.val := fun h => e (Fin.ext h)
          simp [e,show i.val < j.val+1 ↔ i.val < j.val by omega]
      have frozen (j : Fin H) (x : P u) (b : Fin (u j+1)) :
          wt j.val (Function.update x j b) = wt j.val x := by
        apply prod_congr rfl
        intro i _
        by_cases h : i.val < j.val
        · have ne : i ≠ j := by intro e; subst i; omega
          simp only [h, if_true, old u x j b _ h.le, Function.update_of_ne ne]
        · simp only [h,if_false]
      have exchange (j : Fin H) (f : P u → ℝ) :
          C j * ∑ x, f x = ∑ x, ∑ b : Fin (u j + 1), f (Function.update x j b) := by
        let g := fun z : P u × Fin (u j+1) => (Function.update z.1 j z.2, z.1 j)
        have inv : Function.Involutive g := by
          rintro ⟨x,b⟩
          simp [g]
        have eq := Fintype.sum_equiv (inv.toPerm g) (fun z => f (Function.update z.1 j z.2))
          (fun z => f z.1) (fun _ => rfl)
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
        simpa only [C,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
          Fintype.card_fin,Nat.cast_add,Nat.cast_one] using eq.symm
      have advance (j : Fin H) (f : P u → ℝ) :
          (∑ x, wt (j.val+1) x * f x) =
          ∑ x, wt j.val x * ∑ b, q j (cut u j.val x) b * f (Function.update x j b) := by
        apply mul_left_cancel₀ (cp j).ne'
        rw [exchange j,mul_sum]
        apply sum_congr rfl
        intro x _
        rw [mul_sum,mul_sum]
        apply sum_congr rfl
        intro b _
        rw [upd,frozen,old u x j b _ le_rfl,Function.update_self]
        ring
      have preserve (n m : ℕ) (nm : n ≤ m) (mh : m ≤ H) (f : P u → ℝ)
          (hp : ∀ j : Fin H, n ≤ j.val → ∀ x b, f (Function.update x j b) = f x) :
          (∑ x, wt m x * f x) = ∑ x, wt n x * f x := by
        induction m, nm using Nat.le_induction with
        | base => rfl
        | succ m hm ih =>
          let j : Fin H := ⟨m,mh⟩
          rw [advance j,← ih (by omega)]
          apply sum_congr rfl
          intro x _
          simp only [hp j hm,← sum_mul,hq,one_mul]
          rfl
      have norm := preserve 0 H (by omega) le_rfl (fun _ => 1) (fun _ _ _ _ => rfl)
      simp only [mul_one,initial] at norm
      refine ⟨⟨fun x => prod_nonneg (fun _ _ => hn _ _ _), by rw [terminal]; exact norm⟩,?_⟩
      intro j s
      let test (n : ℕ) (x : P u) := if cut u n x = cut u n s then (1:ℝ) else 0
      have project (n : ℕ) (nh : n ≤ H) :
          (∑ x, beh u q x * test n x) = ∑ x, wt n x * test n x := by
        rw [terminal]
        apply preserve n H nh le_rfl
        intro i hi x b
        simp only [test,old u x i b n hi]
      have he : hit u s = fun x h => test (h.val+1) x := by
        funext x h
        simp only [hit,match_play u s x _ h.isLt,test]
      rw [he]
      change (∑ x, beh u q x * test (j.val+1) x) =
        (∑ x, beh u q x * test j.val x) * q j (cut u j.val s) (s j)
      rw [project _ j.isLt,project _ j.isLt.le,advance j,sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases h : cut u j.val x = cut u j.val s
      · simp [test,next,old u x j _ _ le_rfl,h]
      · simp [test,next,old u x j _ _ le_rfl,h]
    · let allowed (E : ℕ) : Finset (Fin H → ℕ) :=
        (Fintype.piFinset (fun _ => range (E+1))).filter fun k => B k ≤ E
      have spec (k : Fin H → ℕ) (E : ℕ) : k ∈ allowed E ↔ B k ≤ E := by
        simp only [allowed, mem_filter, Fintype.mem_piFinset, mem_range]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        intro j
        have e : (H-j.val)*k j ≤ B k := single_le_sum (f := fun z => (H-z.val)*k z)
          (fun z _ => Nat.zero_le _) (mem_univ j)
        exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left (k j)
          (Nat.sub_pos_of_lt j.isLt)).trans (e.trans h))
      have ne (E : ℕ) : (allowed E).Nonempty :=
        ⟨fun _ => 0,(spec _ _).mpr (by simp [B])⟩
      obtain ⟨⟨k,l⟩, hkl, best⟩ := exists_max_image ((allowed X) ×ˢ (allowed Y))
        (fun z => R z.1 z.2) ((ne X).product (ne Y))
      have hk := (spec k X).mp (mem_product.mp hkl).1
      have hl := (spec l Y).mp (mem_product.mp hkl).2
      have maxR (u v : Fin H → ℕ) (hu : B u ≤ X) (hv : B v ≤ Y) : R u v ≤ R k l :=
        best (u,v) (mem_product.mpr ⟨(spec _ _).mpr hu,(spec _ _).mpr hv⟩)
      have bounded (u v : Fin H → ℕ) (s : P u) (t : P v) (x : P u) (y : P v) (h : Fin H) :
          reward u v s t x y h ∈ Set.Icc (0:ℝ) 1 := by
        unfold reward hit
        split_ifs <;> simp
      let track (u : Fin H → ℕ) (s : P u) (d : P u → ℝ) (h : Fin H) :=
        ∑ x, d x * hit u s x h
      let pureD (u : Fin H → ℕ) (s : P u) (x : P u) := if x = s then (1:ℝ) else 0
      have valid (u : Fin H → ℕ) (s : P u) : pureD u s ∈ Q u := by
        constructor
        · intro x
          unfold pureD
          split <;> simp
        · rw [sum_eq_single s]
          · simp [pureD]
          · intro z _ hne
            simp [pureD,hne]
          · simp
      have sure (u : Fin H → ℕ) (s : P u) (h : Fin H) : track u s (pureD u s) h = 1 := by
        unfold track
        rw [sum_eq_single s]
        · simp [pureD,hit,self]
        · intro z _ hne
          simp [pureD,hne]
        · simp
      have cap (u : Fin H → ℕ) (s : P u) (d : P u → ℝ) (hd : d ∈ Q u) (h : Fin H) :
          track u s d h ≤ 1 := by
        apply le_trans _ hd.2.le
        apply sum_le_sum
        intro x _
        unfold hit
        split <;> simp [hd.1]
      have evals (k l : Fin H → ℕ) :
          (∀ s t d e, d ∈ Q k → e ∈ Q l →
            gap k l s t d e =
              sSup ((fun q => Jf k l s t q (realPlan l t e)) '' flows k s) -
              sInf (Jf k l s t (realPlan k s d) '' flows l t)) ∧
          (∀ s t d e, d ∈ Q k → e ∈ Q l → gap k l s t d e =
            ∑ h, (1 - if p k h ≤ p l h then track k s d h else track l t e h)) := by
        have value (s : P k) (t : P l) (d : P k → ℝ) (e : P l → ℝ)
            (hd : d ∈ Q k) (he : e ∈ Q l) :
            J k l s t d e =
            ∑ h, if p k h ≤ p l h then track k s d h else 1 - track l t e h := by
          apply sum_congr rfl
          intro h _
          by_cases test : p k h ≤ p l h
          · simp only [reward,test,if_true,← sum_mul,he.2,one_mul,track]
          · simp only [reward,test,if_false,← sum_mul,hd.2,one_mul]
            simp only [mul_sub,mul_one,sum_sub_distrib,he.2,track]
        have onflow (s : P k) (t : P l) (d : P k → ℝ) (e : P l → ℝ)
            (hd : d ∈ Q k) (he : e ∈ Q l) (q : ℕ → P k → ℝ) (r : ℕ → P l → ℝ)
            (hq : ∀ n ≤ H, q n = realPlan k s d n) (hr : ∀ n ≤ H, r n = realPlan l t e n) :
            J k l s t d e = Jf k l s t q r := by
          rw [value s t d e hd he]
          unfold Jf
          apply sum_congr rfl
          intro h _
          rw [hq _ h.isLt,hr _ h.isLt]
          simp only [track,hit,realPlan,mul_ite,mul_one,mul_zero]
        constructor
        · intro s t d e hd he
          have rows : ((fun c => J k l s t c e) '' Q k) =
              ((fun q => Jf k l s t q (realPlan l t e)) '' flows k s) := by
            ext z
            constructor
            · rintro ⟨c,hc,rfl⟩
              exact ⟨realPlan k s c,(correspondence _ _ _).mpr ⟨c,hc,fun _ _ => rfl⟩,
                (onflow s t c e hc he (realPlan k s c) (realPlan l t e)
                  (fun _ _ => rfl) (fun _ _ => rfl)).symm⟩
            · rintro ⟨q,hq,rfl⟩
              obtain ⟨c,hc,rep⟩ := (correspondence _ _ _).mp hq
              exact ⟨c,hc,onflow s t c e hc he q (realPlan l t e) rep (fun _ _ => rfl)⟩
          have cols : (J k l s t d '' Q l) =
              (Jf k l s t (realPlan k s d) '' flows l t) := by
            ext z
            constructor
            · rintro ⟨c,hc,rfl⟩
              exact ⟨realPlan l t c,(correspondence _ _ _).mpr ⟨c,hc,fun _ _ => rfl⟩,
                (onflow s t d c hd hc (realPlan k s d) (realPlan l t c)
                  (fun _ _ => rfl) (fun _ _ => rfl)).symm⟩
            · rintro ⟨r,hr,rfl⟩
              obtain ⟨c,hc,rep⟩ := (correspondence _ _ _).mp hr
              exact ⟨c,hc,onflow s t d c hd hc (realPlan k s d) r (fun _ _ => rfl) rep⟩
          unfold gap
          rw [rows,cols]
        intro s t a₀ b₀ ha hb
        have hi : IsGreatest ((fun d => J k l s t d b₀) '' Q k)
            (J k l s t (pureD k s) b₀) := by
          refine ⟨⟨_,valid k s,rfl⟩,?_⟩
          rintro _ ⟨d,hd,rfl⟩
          change J k l s t d b₀ ≤ _
          rw [value s t _ _ hd hb,value s t _ _ (valid k s) hb]
          apply sum_le_sum
          intro h _
          split
          · rw [sure]
            exact cap k s d hd h
          · exact le_rfl
        have lo : IsLeast (J k l s t a₀ '' Q l)
            (J k l s t a₀ (pureD l t)) := by
          refine ⟨⟨_,valid l t,rfl⟩,?_⟩
          rintro _ ⟨e,he,rfl⟩
          rw [value s t _ _ ha (valid l t),value s t _ _ ha he]
          apply sum_le_sum
          intro h _
          split
          · exact le_rfl
          · rw [sure]
            exact sub_le_sub_left (cap l t e he h) _
        unfold gap
        rw [hi.csSup_eq,lo.csInf_eq,value s t _ _ (valid k s) hb,
          value s t _ _ ha (valid l t),← sum_sub_distrib]
        apply sum_congr rfl
        intro h _
        split <;> simp [sure]
      let A (u : Fin H → ℕ) (f : P u → ℝ) := (∑ x, f x) / Fintype.card (P u)
      have size (u : Fin H → ℕ) : 0 < (Fintype.card (P u) : ℝ) := by
        have : Nonempty (P u) := ⟨fun _ => 0⟩
        exact_mod_cast Fintype.card_pos
      have avg_const (u : Fin H → ℕ) (c : ℝ) : A u (fun _ => c) = c := by
        unfold A
        rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (size u).ne']
      have avg_sub (u : Fin H → ℕ) (c : ℝ) (f : P u → ℝ) :
          A u (fun z => c - f z) = c - A u f := by
        unfold A
        rw [sum_sub_distrib,sub_div,show (∑ _z : P u, c) / (Fintype.card (P u) : ℝ) = c from avg_const u c]
      have exch {ι : Type} [Fintype ι] (u : Fin H → ℕ) (F : P u → ι → ℝ) :
          A u (fun z => ∑ i, F z i) = ∑ i, A u (fun z => F z i) := by
        unfold A
        rw [sum_comm, sum_div]
      have scale (u : Fin H → ℕ) (F : P u → ℝ) (c : ℝ) :
          A u (fun z => c * F z) = c * A u F := by
        unfold A
        rw [← mul_sum, mul_div_assoc]
      have mass (u : Fin H → ℕ) (x : P u) (h : Fin H) :
          A u (fun s => hit u s x h) = p u h := by
        let ch (j : Fin H) (a' : Fin (u j+1)) : ℝ := if j ≤ h → x j = a' then 1 else 0
        have obs (s : P u) : hit u s x h = ∏ j, ch j (s j) := by
          simp only [hit,match_play u s x _ h.isLt]
          simp only [eqcut]
          simp [ch,prod_ite_zero]
        have sumCh (j : Fin H) : (∑ z, ch j z) / (Fintype.card (Fin (u j+1)) : ℝ) =
            if j ≤ h then 1 / ((u j : ℝ) + 1) else 1 := by
          by_cases hj : j ≤ h
          · simp [ch,hj]
          · simp [ch,hj]; positivity
        unfold A
        simp_rw [obs]
        change (∑ s : ((j : Fin H) → Fin (u j+1)), ∏ j, ch j (s j)) /
          (Fintype.card ((j : Fin H) → Fin (u j+1)) : ℝ) = _
        rw [← Fintype.prod_sum ch, Fintype.card_pi, Nat.cast_prod, ← prod_div_distrib]
        exact prod_congr rfl (fun j _ => sumCh j)
      have avg_track (u : Fin H → ℕ) (d : P u → ℝ) (hd : d ∈ Q u) (h : Fin H) :
          A u (fun s => track u s d h) = p u h := by
        unfold track
        simp only [exch,scale,mass,← sum_mul,hd.2,one_mul]
      have uniformLaw (u : Fin H → ℕ) : U u ∈ Q u := by
        constructor
        · intro x
          exact (one_div_pos.mpr (size u)).le
        · unfold U
          rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div_cancel (size u).ne']
      have uniformBeh (u : Fin H → ℕ) : U u = beh u (fun j _ _ => 1 / ((u j : ℝ)+1)) := by
        funext x
        unfold U beh
        change 1 / (Fintype.card ((j : Fin H) → Fin (u j+1)) : ℝ) =
          ∏ j : Fin H, 1 / ((u j : ℝ)+1)
        rw [Fintype.card_pi,Nat.cast_prod,prod_div_distrib]
        simp only [prod_const_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
      have uniformTrack (u : Fin H → ℕ) (s : P u) (h : Fin H) :
          track u s (U u) h = p u h := by
        have symmHit (x : P u) : hit u s x h = hit u x s h := by
          simp only [hit,match_play u s x _ h.isLt,match_play u x s _ h.isLt]
          by_cases e : cut u (h.val+1) x = cut u (h.val+1) s
          · simp only [e]
          · simp only [e,Ne.symm e,if_false]
        rw [← mass u s h]
        unfold track U A
        rw [← mul_sum,one_div,inv_mul_eq_div]
        exact congrArg (fun z : ℝ => z / Fintype.card (P u))
          (sum_congr rfl (fun x _ => symmHit x))
      have exactU (u v : Fin H → ℕ) (s : P u) (t : P v) :
          gap u v s t (U u) (U v) = R u v := by
        rw [(evals u v).2 s t _ _ (uniformLaw u) (uniformLaw v)]
        apply sum_congr rfl
        intro h _
        rw [uniformTrack,uniformTrack]
        by_cases test : p u h ≤ p v h
        · rw [if_pos test,min_eq_left test]
        · rw [if_neg test,min_eq_right (le_of_not_ge test)]
      have ok : admissible ux uy := by
        intro u v _ _
        refine ⟨fun _ => uniformLaw u,fun _ => uniformLaw v,?_⟩
        intro s t
        change Integrable (fun _ : Ω => gap u v s t (U u) (U v)) μ
        exact integrable_const _
      have expectedU (u v : Fin H → ℕ) (s : P u) (t : P v) :
          (∫ w, gap u v s t (ux u v w) (uy u v w) ∂μ) = R u v := by
        change (∫ _w : Ω, gap u v s t (U u) (U v) ∂μ) = R u v
        rw [exactU]
        simp
      have upper : IsGreatest (risks ux uy) (R k l) := by
        refine ⟨⟨k,l,hk,hl,fun _ => 0,fun _ => 0,expectedU k l _ _⟩,?_⟩
        rintro _ ⟨u,v,hu,hv,s,t,rfl⟩
        rw [expectedU]
        exact maxR u v hu hv
      have worst (a : Tx) (b : Ty) : IsGreatest (risks a b) (sSup (risks a b)) := by
        let F := fun (u v : Fin H → ℕ) (s : P u) (t : P v) =>
          ∫ w, gap u v s t (a u v w) (b u v w) ∂μ
        have inner (u v : Fin H → ℕ) :
            ∃ (s : P u) (t : P v), ∀ x y, F u v x y ≤ F u v s t := by
          have : Nonempty (P u × P v) := ⟨⟨fun _ => 0,fun _ => 0⟩⟩
          obtain ⟨⟨s,t⟩,_,h⟩ := exists_max_image univ
            (fun z : P u × P v => F u v z.1 z.2) univ_nonempty
          exact ⟨s,t,fun x y => h (x,y) (mem_univ _)⟩
        choose s t innerMax using inner
        obtain ⟨⟨u,v⟩,mem,outerMax⟩ := exists_max_image ((allowed X) ×ˢ (allowed Y))
          (fun z => F z.1 z.2 (s z.1 z.2) (t z.1 z.2)) ((ne X).product (ne Y))
        have hu := (spec u X).mp (mem_product.mp mem).1
        have hv := (spec v Y).mp (mem_product.mp mem).2
        have top : IsGreatest (risks a b) (F u v (s u v) (t u v)) := by
          refine ⟨⟨u,v,hu,hv,s u v,t u v,rfl⟩,?_⟩
          rintro _ ⟨u',v',hu',hv',x,y,rfl⟩
          exact (innerMax u' v' x y).trans
            (outerMax (u',v') (mem_product.mpr ⟨(spec _ _).mpr hu',(spec _ _).mpr hv'⟩))
        rw [top.csSup_eq]
        exact top
      have lower (rowRule : Tx) (colRule : Ty) (law : admissible rowRule colRule) :
          ∃ s t, R k l ≤ ∫ w, gap k l s t (rowRule k l w) (colRule k l w) ∂μ := by
        let a := rowRule k l
        let b := colRule k l
        obtain ⟨ha,hb,measurable⟩ := law k l hk hl
        have gap_eq (s : P k) (t : P l) (w : Ω) :
            gap k l s t (a w) (b w) =
            ∑ h, (1 - if p k h ≤ p l h then track k s (a w) h else track l t (b w) h) :=
          (evals k l).2 s t _ _ (ha w) (hb w)
        have avg_gap (w : Ω) :
            A k (fun s => A l (fun t => gap k l s t (a w) (b w))) = R k l := by
          simp only [gap_eq,exch]
          apply sum_congr rfl
          intro h _
          by_cases test : p k h ≤ p l h
          · simp only [test,if_true,avg_const,avg_sub,avg_track k (a w) (ha w),min_eq_left test]
          · simp only [test,if_false,avg_const,avg_sub,avg_track l (b w) (hb w),
              min_eq_right (le_of_not_ge test)]
        let mix (s : P k) (t : P l) := ∫ w, gap k l s t (a w) (b w) ∂μ
        have all (w : Ω) : (∑ z : P k × P l, gap k l z.1 z.2 (a w) (b w)) =
            ∑ _z : P k × P l, R k l := by
          have e := avg_gap w
          unfold A at e
          rw [← sum_div,div_eq_iff (size k).ne',div_eq_iff (size l).ne'] at e
          rw [Fintype.sum_prod_type, e,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
          ring
        have total : (∑ z : P k × P l, mix z.1 z.2) = ∑ _z : P k × P l, R k l := by
          have int := integral_finsetSum (μ := μ) univ
            (f := fun (z : P k × P l) (w : Ω) => gap k l z.1 z.2 (a w) (b w))
            (fun z _ => measurable z.1 z.2)
          unfold mix
          rw [← int]
          simp_rw [all]
          simp
        have : Nonempty (P k × P l) := ⟨⟨fun _ => 0, fun _ => 0⟩⟩
        obtain ⟨⟨s,t⟩,_,h⟩ := exists_le_of_sum_le univ_nonempty total.ge
        exact ⟨s,t,h⟩
      have least : IsLeast scores (R k l) := by
        refine ⟨⟨ux,uy,ok,upper.csSup_eq⟩,?_⟩
        rintro _ ⟨a,b,law,rfl⟩
        obtain ⟨s,t,h⟩ := lower a b law
        exact h.trans ((worst a b).2 ⟨k,l,hk,hl,s,t,rfl⟩)
      exact ⟨bounded,fun u v => (evals u v).1,uniformBeh,exactU,ok,fun a b _ => worst a b,
        k,l,hk,hl,maxR,lower,upper,least,least.csInf_eq⟩
  have privateLaw (H : ℕ) :
      let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
      let cut := fun (u : Fin H → ℕ) (n : ℕ) (x : P u) (j : Fin H) =>
        if j.val < n then x j else 0
      let menu := fun (u : Fin H → ℕ) (s x : P u) (j : Fin H) =>
        if cut u j.val x = cut u j.val s then (univ : Finset (Fin (u j+1))) else {0}
      let play := fun (u : Fin H → ℕ) (s x : P u) (j : Fin H) =>
        if cut u j.val x = cut u j.val s then x j else 0
      let Q := fun u => {d : P u → ℝ | (∀ x, 0 ≤ d x) ∧ (∑ x, d x) = 1}
      let realPlan := fun u (s : P u) (d : P u → ℝ) (n : ℕ) (z : P u) =>
        ∑ x, if cut u n (play u s x) = z then d x else 0
      let beh := fun (u : Fin H → ℕ) (q : (j : Fin H) → P u → Fin (u j+1) → ℝ) (x : P u) =>
        ∏ j, q j (cut u j.val x) (x j)
      ∀ u (q : (j : Fin H) → P u → Fin (u j+1) → ℝ),
        (∀ j z a, 0 ≤ q j z a) → (∀ j z, ∑ a, q j z a = 1) →
        beh u q ∈ Q u ∧
        ∀ s, realPlan u s (beh u q) 0 (cut u 0 s) = 1 ∧
          (∀ x j, play u s x j ∈ menu u s (play u s x) j) ∧
          (∀ x, (∀ j, x j ∈ menu u s x j) → play u s x = x) ∧
          ∀ x (j : Fin H),
            realPlan u s (beh u q) (j.val+1) (cut u (j.val+1) (play u s x)) =
            realPlan u s (beh u q) j.val (cut u j.val (play u s x)) *
              (if cut u j.val (play u s x) = cut u j.val s
               then q j (cut u j.val (play u s x)) (play u s x j) else 1) := by
    intro P cut menu play Q realPlan beh
    have eqcut (u : Fin H → ℕ) (n : ℕ) (x s : P u) :
        cut u n x = cut u n s ↔ ∀ i : Fin H, i.val < n → x i = s i := by
      constructor
      · intro he i hi
        simpa only [cut, hi, if_true] using congrFun he i
      · intro he
        funext i
        by_cases hi : i.val < n
        · simp [cut, hi, he i hi]
        · simp [cut, hi]
    have next (u : Fin H → ℕ) (j : Fin H) (x s : P u) :
        cut u (j.val+1) x = cut u (j.val+1) s ↔
        cut u j.val x = cut u j.val s ∧ x j = s j := by
      rw [eqcut, eqcut]
      refine ⟨fun h => ⟨fun i hi => h i (by omega), h j (by omega)⟩, ?_⟩
      rintro ⟨h,hj⟩ i hi
      by_cases e : i = j
      · exact e.symm ▸ hj
      · have hne : i.val ≠ j.val := fun he => e (Fin.ext he)
        exact h i (by omega)
    have match_play (u : Fin H → ℕ) (s x : P u) (n : ℕ) (hn : n ≤ H) :
        cut u n (play u s x) = cut u n s ↔ cut u n x = cut u n s := by
      induction n with
      | zero => simp [cut]
      | succ n ih =>
        let j : Fin H := ⟨n,hn⟩
        change cut u (j.val+1) _ = cut u (j.val+1) _ ↔ cut u (j.val+1) _ = cut u (j.val+1) _
        rw [next,next,ih (by omega)]
        by_cases e : cut u j.val x = cut u j.val s
        · have en : cut u n x = cut u n s := e
          simp [play,e,en]
        · have en : cut u n x ≠ cut u n s := e
          simp [e,en]
    have legal (u : Fin H → ℕ) (s x : P u) (j : Fin H) :
        play u s x j ∈ menu u s (play u s x) j := by
      simp only [menu, match_play u s x j.val j.isLt.le]
      split
      · exact mem_univ _
      · rename_i h
        simp [play,h]
    have fixed (u : Fin H → ℕ) (s x : P u) (hx : ∀ j, x j ∈ menu u s x j) :
        play u s x = x := by
      funext j
      by_cases he : cut u j.val x = cut u j.val s
      · simp [play,he]
      · have hz : x j = 0 := by simpa [menu,he] using hx j
        simp [play,he,hz]
    have old (u : Fin H → ℕ) (x : P u) (j : Fin H) (b : Fin (u j + 1))
        (n : ℕ) (hn : n ≤ j.val) :
        cut u n (Function.update x j b) = cut u n x := by
      apply (eqcut _ _ _ _).mpr
      intro i hi
      exact Function.update_of_ne (by intro h; subst i; omega) _ _
    intro u q hn hq
    have tape :
        beh u q ∈ Q u ∧
        ∀ (j : Fin H) (s : P u),
          (∑ x, beh u q x * if cut u (j.val+1) x = cut u (j.val+1) s then (1:ℝ) else 0) =
          (∑ x, beh u q x * if cut u j.val x = cut u j.val s then (1:ℝ) else 0) *
            q j (cut u j.val s) (s j) := by
      let C (j : Fin H) := (u j : ℝ) + 1
      have cp (j : Fin H) : 0 < C j := by unfold C; positivity
      let wt (n : ℕ) (x : P u) :=
        ∏ i : Fin H, if i.val < n then q i (cut u i.val x) (x i) else 1 / C i
      have initial : (∑ x : P u, wt 0 x) = 1 := by
        simp only [wt,Nat.not_lt_zero,if_false,sum_const,card_univ,nsmul_eq_mul]
        change (Fintype.card ((j : Fin H) → Fin (u j + 1)) : ℝ) * _ = _
        rw [Fintype.card_pi,Nat.cast_prod,← prod_mul_distrib]
        apply prod_eq_one
        intro i _
        simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
        exact mul_one_div_cancel (cp i).ne'
      have terminal : beh u q = wt H := by
        funext x
        simp only [wt,beh,Fin.isLt,if_true]
      have upd (j : Fin H) (x : P u) :
          wt (j.val+1) x = wt j.val x * (C j * q j (cut u j.val x) (x j)) := by
        have prod : C j * q j (cut u j.val x) (x j) =
            ∏ i : Fin H, if i = j then C j * q j (cut u j.val x) (x j) else 1 := by simp
        rw [prod]
        unfold wt
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        by_cases e : i = j
        · subst i
          simp only [Nat.lt_add_one,if_true,lt_self_iff_false,if_false,← mul_assoc]
          rw [one_div,inv_mul_cancel₀ (cp j).ne',one_mul]
        · have ine : i.val ≠ j.val := fun h => e (Fin.ext h)
          simp [e,show i.val < j.val+1 ↔ i.val < j.val by omega]
      have frozen (j : Fin H) (x : P u) (b : Fin (u j+1)) :
          wt j.val (Function.update x j b) = wt j.val x := by
        apply prod_congr rfl
        intro i _
        by_cases h : i.val < j.val
        · have ne : i ≠ j := by intro e; subst i; omega
          simp only [h, if_true, old u x j b _ h.le, Function.update_of_ne ne]
        · simp only [h,if_false]
      have exchange (j : Fin H) (f : P u → ℝ) :
          C j * ∑ x, f x = ∑ x, ∑ b : Fin (u j + 1), f (Function.update x j b) := by
        let g := fun z : P u × Fin (u j+1) => (Function.update z.1 j z.2, z.1 j)
        have inv : Function.Involutive g := by
          rintro ⟨x,b⟩
          simp [g]
        have eq := Fintype.sum_equiv (inv.toPerm g) (fun z => f (Function.update z.1 j z.2))
          (fun z => f z.1) (fun _ => rfl)
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
        simpa only [C,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
          Fintype.card_fin,Nat.cast_add,Nat.cast_one] using eq.symm
      have advance (j : Fin H) (f : P u → ℝ) :
          (∑ x, wt (j.val+1) x * f x) =
          ∑ x, wt j.val x * ∑ b, q j (cut u j.val x) b * f (Function.update x j b) := by
        apply mul_left_cancel₀ (cp j).ne'
        rw [exchange j,mul_sum]
        apply sum_congr rfl
        intro x _
        rw [mul_sum,mul_sum]
        apply sum_congr rfl
        intro b _
        rw [upd,frozen,old u x j b _ le_rfl,Function.update_self]
        ring
      have preserve (n m : ℕ) (nm : n ≤ m) (mh : m ≤ H) (f : P u → ℝ)
          (hp : ∀ j : Fin H, n ≤ j.val → ∀ x b, f (Function.update x j b) = f x) :
          (∑ x, wt m x * f x) = ∑ x, wt n x * f x := by
        induction m, nm using Nat.le_induction with
        | base => rfl
        | succ m hm ih =>
          let j : Fin H := ⟨m,mh⟩
          rw [advance j,← ih (by omega)]
          apply sum_congr rfl
          intro x _
          simp only [hp j hm,← sum_mul,hq,one_mul]
          rfl
      have norm := preserve 0 H (by omega) le_rfl (fun _ => 1) (fun _ _ _ _ => rfl)
      simp only [mul_one,initial] at norm
      refine ⟨⟨fun x => prod_nonneg (fun _ _ => hn _ _ _), by rw [terminal]; exact norm⟩,?_⟩
      intro j s
      let test (n : ℕ) (x : P u) := if cut u n x = cut u n s then (1:ℝ) else 0
      have project (n : ℕ) (nh : n ≤ H) :
          (∑ x, beh u q x * test n x) = ∑ x, wt n x * test n x := by
        rw [terminal]
        apply preserve n H nh le_rfl
        intro i hi x b
        simp only [test,old u x i b n hi]
      change (∑ x, beh u q x * test (j.val+1) x) =
        (∑ x, beh u q x * test j.val x) * q j (cut u j.val s) (s j)
      rw [project _ j.isLt,project _ j.isLt.le,advance j,sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases h : cut u j.val x = cut u j.val s
      · simp [test,next,old u x j _ _ le_rfl,h]
      · simp [test,next,old u x j _ _ le_rfl,h]
    refine ⟨tape.1,?_⟩
    intro s
    have root : realPlan u s (beh u q) 0 (cut u 0 s) = 1 := by
      refine Eq.trans ?_ tape.1.2
      unfold realPlan
      apply sum_congr rfl
      intro x _
      simp [cut]
    refine ⟨root,legal u s,fixed u s,?_⟩
    intro x j
    by_cases full : cut u j.val (play u s x) = cut u j.val s
    · rw [if_pos full]
      have before (z : P u) :
          cut u j.val (play u s z) = cut u j.val (play u s x) ↔
          cut u j.val z = cut u j.val (play u s x) := by
        rw [full]
        exact match_play u s z _ j.isLt.le
      have after (z : P u) :
          cut u (j.val+1) (play u s z) = cut u (j.val+1) (play u s x) ↔
          cut u (j.val+1) z = cut u (j.val+1) (play u s x) := by
        rw [next,next,before,full]
        by_cases good : cut u j.val z = cut u j.val s
        · have take : play u s z j = z j := by simp [play,good]
          rw [take]
        · simp only [good,false_and]
      have eq := tape.2 j (play u s x)
      simp only [mul_ite,mul_one,mul_zero] at eq
      simp only [realPlan,after,before]
      exact eq
    · rw [if_neg full,mul_one]
      have forced (z : P u) (hz : cut u j.val (play u s z) = cut u j.val (play u s x)) :
          play u s z j = 0 := by
        have off : cut u j.val (play u s z) ≠ cut u j.val s := fun he => full (hz.symm.trans he)
        simpa only [menu,if_neg off,mem_singleton] using legal u s z j
      have after (z : P u) :
          cut u (j.val+1) (play u s z) = cut u (j.val+1) (play u s x) ↔
          cut u j.val (play u s z) = cut u j.val (play u s x) := by
        rw [next]
        exact ⟨And.left,fun hz => ⟨hz,(forced z hz).trans (forced x rfl).symm⟩⟩
      simp only [realPlan,after]
  intro Record Rule valid unif B P p R cut menu play paths Q realPlan flows beh hit reward
    J gap Jf record seen full tape actual chains ext trees possible
  obtain ⟨_,_,dist,_,flowGap,uform,exU,_,_,k,l,hk,hl,best,witness,_⟩ := hidden H X Y μ
  have legal : valid unif := by
    intro i w h n
    constructor
    · intro a
      unfold unif
      positivity
    · simp [unif]
      exact mul_inv_cancel₀ (by positivity)
  have mem (d : Rule) (hd : valid d) i w u : tape d i w u ∈ Q u := by
    exact (dist u (full d i w u) (fun j z => (hd i w (record u j z) (u j)).1)
      (fun j z => (hd i w (record u j z) (u j)).2)).1
  have transition (d : Rule) (hd : valid d) i w u s :
      realPlan u s (tape d i w u) 0 (cut u 0 s) = 1 ∧
      ∀ x (j : Fin H),
        let y := play u s x
        realPlan u s (tape d i w u) (j.val+1) (cut u (j.val+1) y) =
          realPlan u s (tape d i w u) j.val (cut u j.val y) *
            d i w (seen u s j y) (menu u s y j).card (y j).val := by
    obtain ⟨root,legalMove,_,recurrence⟩ :=
      (privateLaw H u (full d i w u) (fun j z => (hd i w (record u j z) (u j)).1)
        (fun j z => (hd i w (record u j z) (u j)).2)).2 s
    refine ⟨root,?_⟩
    intro x j y
    refine (recurrence x j).trans (congrArg (fun r : ℝ => realPlan u s (tape d i w u)
      j.val (cut u j.val y) * r) ?_)
    change (if cut u j.val y = cut u j.val s then full d i w u j (cut u j.val y) (y j)
      else 1) = _
    by_cases h : cut u j.val y = cut u j.val s
    · have eq : seen u s j y = record u j (cut u j.val y) := by
        unfold seen record
        congr 1
        funext a
        by_cases ha : a.val < j.val
        · have ea : cut u a.val y = cut u a.val s := by
            funext z
            by_cases hz : z.val < a.val
            · have old := congrFun h z
              simpa only [cut,hz,hz.trans ha,if_true] using old
            · simp [cut,hz]
          simp [ha,menu,ea]
          simp [cut,ha]
        · simp [ha]
      rw [if_pos h,eq]
      have size : (menu u s y j).card = u j + 1 := by simp [menu,h]
      rw [size]
    · have hj : y j ∈ menu u s y j := legalMove x j
      have forced : y j = 0 := by simpa [menu,h] using hj
      have one := (hd i w (seen u s j y) 0).2
      simpa [menu,h,forced] using one.symm
  have same (d : Rule) (hd : valid d) u v s t w :
      actual d u v s t w = gap u v s t (tape d false w u) (tape d true w v) :=
    (flowGap u v s t _ _ (mem d hd false w u) (mem d hd true w v)).symm
  have lower (d : Rule) (hd : valid d)
      (hint : ∀ u v, B u ≤ X → B v ≤ Y → ∀ s t, Integrable (actual d u v s t) μ) :
      ∃ s t, R k l ≤ ∫ w, actual d k l s t w ∂μ := by
    have eq (u v s t) : actual d u v s t =
        fun w => gap u v s t (tape d false w u) (tape d true w v) := funext (same d hd u v s t)
    have h := witness (fun u _ w => tape d false w u) (fun _ v w => tape d true w v)
      (fun u v hu hv => ⟨fun w => mem d hd false w u,fun w => mem d hd true w v,
        fun s t => (eq u v s t) ▸ hint u v hu hv s t⟩)
    obtain ⟨s,t,hr⟩ := h
    refine ⟨s,t,?_⟩
    rw [eq]
    exact hr
  have cu : chains unif (R k l) := by
    intro u v hu hv s t
    have eu (i w z) : tape unif i w z = fun _ => 1 / (Fintype.card (P z) : ℝ) := by
      change beh z (full unif i w z) = _
      have h : full unif i w z = fun j _ _ => 1 / ((z j : ℝ)+1) := by
        funext j x a
        simp [full,unif]
      rw [h]
      exact (uform z).symm
    have eq : actual unif u v s t = fun _ => R u v := by
      funext w
      rw [same unif legal u v s t w,eu false w u,eu true w v]
      exact exU u v s t
    rw [eq]
    refine ⟨integrable_const _,?_⟩
    simpa only [integral_const,probReal_univ,one_smul] using best u v hu hv
  have tu : trees unif (R k l) := by
    intro Z nodes up Obs E ft own obs act par dep hmenu hdep hpar hprev hlegal hrec
      c hc init kernel r hr M m S π χ A budget code num hnum playProb payoff regret
    let _ : ∀ i, Fintype (E i) := ft
    obtain ⟨_,a,b,ha,hb,_,u,hu,policy,deviate⟩ :=
      general H nodes up Obs E own obs act par dep hmenu hdep hpar hprev hlegal hrec
        c hc init kernel r hr ext budget
    let pay := fun q : ∀ i, E i → ℝ => payoff (π false (q false)) (π true (q true))
    let row := fun x => pay (Function.update u false x)
    let col := fun y => pay (Function.update u true y)
    let v := sSup (row '' S false) - sInf (col '' S true)
    have vb : v ≤ R a b := (extrema E S u hu pay (R a b) deviate).2
    have eq (i w) : playProb i w = π i (u i) := by
      funext e
      exact (policy i e).symm
    have samePay : regret = fun _ => v := by
      funext w
      unfold regret v
      rw [eq true w,eq false w]
      have erow : row = fun x => payoff (π false x) (π true (u true)) := by
        funext x
        simp [row,pay]
      have ecol : col = fun y => payoff (π false (u false)) (π true y) := by
        funext y
        simp [col,pay]
      rw [erow,ecol]
    rw [samePay]
    refine ⟨integrable_const _,?_⟩
    rw [integral_const,probReal_univ,one_smul]
    exact vb.trans (best a b ha hb)
  have least : IsLeast possible (R k l) := by
    refine ⟨⟨unif,legal,tu,cu⟩,?_⟩
    rintro r ⟨d,hd,_,bounded⟩
    obtain ⟨s,t,hw⟩ := lower d hd (fun u v hu hv s t => (bounded u v hu hv s t).1)
    exact hw.trans (bounded k l hk hl s t).2
  exact ⟨k,l,hk,hl,best,legal,tu,cu,transition,same,lower,least,least.csInf_eq⟩

end AdaptiveFTRL.Foundations.RadiusJoint
