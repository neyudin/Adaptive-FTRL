import Mathlib

namespace AdaptiveFTRL.Foundations.RadiusTrees
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
open Finset MeasureTheory
open scoped Classical

/- Theorem 24. Both sides quantify over the same finite chance trees.
   For each pair of hidden paths, the lower bound constructs an admissible
   tree. Its mean gap is bounded using precisely the general tree premise.
   The auxiliary hidden-path bound of RadiusJoint is unused. -/
theorem result (joint : ∀ (H X Y : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ],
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
      IsLeast possible (R k l) ∧ sInf possible = R k l)
    (average : ∀ (H _X _Y : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k l : Fin H → ℕ) (r : ℝ),
    let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
    let p := fun (k : Fin H → ℕ) (h : Fin H) =>
      ∏ j : Fin H, if j ≤ h then 1 / ((k j : ℝ)+1) else 1
    let R := fun k l => ∑ h : Fin H, (1 - min (p k h) (p l h))
    let cut := fun (u : Fin H → ℕ) (n : ℕ) (x : P u) (j : Fin H) =>
      if j.val < n then x j else 0
    (∀ (u : Fin H → ℕ) (q : (j : Fin H) → P u → Fin (u j+1) → ℝ),
      (∀ j z, ∑ a, q j z a = 1) → ∀ j : Fin H,
        (∑ s : P u, ∏ i : Fin H, if i ≤ j then q i (cut u i.val s) (s i) else 1) =
          Fintype.card (P u) * p u j) ∧
    ∀ (a : Ω → P k → Fin H → ℝ) (b : Ω → P l → Fin H → ℝ),
      (∀ w j, (∑ s, a w s j) = Fintype.card (P k) * p k j) →
      (∀ w j, (∑ t, b w t j) = Fintype.card (P l) * p l j) →
      (∀ s t, ∃ f : Ω → ℝ, Integrable f μ ∧ (∫ w, f w ∂μ) ≤ r ∧
        ∀ w, (∑ j, (1 - if p k j ≤ p l j then a w s j else b w t j)) ≤ f w) →
      R k l ≤ r)
    (path : ∀ (H : ℕ) (_hH : 0 < H),
    let Record := ℕ × (Fin H → ℕ × ℕ)
    let B := fun k : Fin H → ℕ => ∑ j, (H-j.val)*k j
    let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
    let cut := fun (u : Fin H → ℕ) (n : ℕ) (x : P u) (j : Fin H) =>
      if j.val < n then x j else 0
    let record := fun (u : Fin H → ℕ) (j : Fin H) (z : P u) =>
      ((0:ℕ), fun i : Fin H => if i.val < j.val then (u i+1, (z i).val) else (0,0))
    let PathData := fun (k : Fin H → ℕ) (s : P k)
        (O E : Type) (ft : Fintype E) (own : E → O) (par : O → Option E)
        (dep : O → ℕ) (level : ℕ → Finset E) (prev : E → E) (next : ℕ → E → O)
        (live : ℕ → E) (code : O → Record) (num : E → ℕ) =>
      letI : Fintype E := ft
      let menu := fun x => univ.filter (fun e => own e = x)
      (∀ x, ∃ e, own e = x) ∧
      (∀ x, dep x < H) ∧
      (∀ x e, par x = some e → dep (own e) < dep x) ∧
      level 0 = {live 0} ∧
      (∀ t ≤ H, live t ∈ level t) ∧
      (∀ t < H, prev (live (t+1)) = live t) ∧
      (∀ t < H, ∀ e ∈ level (t+1), prev e ∈ level t ∧ own e = next t (prev e)) ∧
      (∀ t < H, ∀ e ∈ level t, par (next t e) = if t=0 then none else some e) ∧
      (∀ t < H, ∀ e ∈ level t, ∀ a, own a = next t e → a ∈ level (t+1) ∧ prev a = e) ∧
      (∑ j : Fin H, (level (j.val+1)).card) ≤ H + B k ∧
      (∀ x, Set.BijOn num (menu x : Set E) (Set.Iio (menu x).card)) ∧
      (∀ j : Fin H, (menu (own (live (j.val+1)))).card = k j + 1 ∧
        code (own (live (j.val+1))) = record k j (cut k j.val s) ∧
        num (live (j.val+1)) = (s j).val)
    ∀ (k : Fin H → ℕ) (s : P k), ∃ (O E : Type) (ft : Fintype E), ∃ own par dep level prev next live code num,
      PathData k s O E ft own par dep level prev next live code num)
    (single : ∀ (H : ℕ) (_hH : 0 < H),
    let Record := ℕ × (Fin H → ℕ × ℕ)
    let B := fun k : Fin H → ℕ => ∑ j, (H-j.val)*k j
    let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
    let cut := fun (u : Fin H → ℕ) (n : ℕ) (x : P u) (j : Fin H) =>
      if j.val < n then x j else 0
    let record := fun (u : Fin H → ℕ) (j : Fin H) (z : P u) =>
      ((0:ℕ), fun i : Fin H => if i.val < j.val then (u i+1, (z i).val) else (0,0))
    let PathData := fun (k : Fin H → ℕ) (s : P k)
        (O E : Type) (ft : Fintype E) (own : E → O) (par : O → Option E)
        (dep : O → ℕ) (level : ℕ → Finset E) (prev : E → E) (next : ℕ → E → O)
        (live : ℕ → E) (code : O → Record) (num : E → ℕ) =>
      letI : Fintype E := ft
      let menu := fun x => univ.filter (fun e => own e = x)
      (∀ x, ∃ e, own e = x) ∧
      (∀ x, dep x < H) ∧
      (∀ x e, par x = some e → dep (own e) < dep x) ∧
      level 0 = {live 0} ∧
      (∀ t ≤ H, live t ∈ level t) ∧
      (∀ t < H, prev (live (t+1)) = live t) ∧
      (∀ t < H, ∀ e ∈ level (t+1), prev e ∈ level t ∧ own e = next t (prev e)) ∧
      (∀ t < H, ∀ e ∈ level t, par (next t e) = if t=0 then none else some e) ∧
      (∀ t < H, ∀ e ∈ level t, ∀ a, own a = next t e → a ∈ level (t+1) ∧ prev a = e) ∧
      (∑ j : Fin H, (level (j.val+1)).card) ≤ H + B k ∧
      (∀ x, Set.BijOn num (menu x : Set E) (Set.Iio (menu x).card)) ∧
      (∀ j : Fin H, (menu (own (live (j.val+1)))).card = k j + 1 ∧
        code (own (live (j.val+1))) = record k j (cut k j.val s) ∧
        num (live (j.val+1)) = (s j).val)
    ∀ (k : Fin H → ℕ) (s : P k)
        (O E : Type) (ft : Fintype E) (own : E → O) (par : O → Option E)
        (dep : O → ℕ) (level : ℕ → Finset E) (prev : E → E) (next : ℕ → E → O)
        (live : ℕ → E) (code : O → Record) (num : E → ℕ),
      PathData k s O E ft own par dep level prev next live code num →
      letI : Fintype E := ft
      let menu := fun x => univ.filter (fun e => own e = x)
      let m := fun (u : E → ℝ) x => (par x).elim (1:ℝ) u
      let Q := {u : E → ℝ | (∀ e, 0 ≤ u e) ∧ ∀ x, (∑ e ∈ menu x, u e) = m u x}
      let π := fun (u : E → ℝ) e =>
        if m u (own e) = 0 then 1 / ((menu (own e)).card:ℝ)
        else u e / m u (own e)
      let law := fun (f : E → ℝ) => Nat.rec (motive := fun _ => E → ℝ)
        (fun _ => 1) (fun _ prevLaw e => prevLaw (prev e) * f e)
      let ok := fun f => ∀ j : Fin H, (∑ e ∈ level (j.val+1), law f (j.val+1) e) = 1 ∧
        law f (j.val+1) (live (j.val+1)) ∈ Set.Icc (0:ℝ) 1
      (∀ u ∈ Q, ok (π u)) ∧
      (∃ u ∈ Q, ∀ j : Fin H, law (π u) (j.val+1) (live (j.val+1)) = 1) ∧
      (∀ d : Record → ℕ → ℕ → ℝ, (∀ h n, (∀ a : Fin (n+1), 0 ≤ d h (n+1) a.val) ∧
          (∑ a : Fin (n+1), d h (n+1) a.val) = 1) →
        let f := fun e => d (code (own e)) (menu (own e)).card (num e)
        ok f ∧ ∀ j : Fin H, law f (j.val+1) (live (j.val+1)) =
          ∏ i : Fin H, if i ≤ j then d (record k i (cut k i.val s)) (k i+1) (s i).val else 1))
    (paired : ∀ (H : ℕ) (_hH : 0 < H),
    ∀ (E : Bool → Type) (level : ∀ i, ℕ → Finset (E i)) (prev : ∀ i, E i → E i)
      (live : ∀ i, ℕ → E i) (Q : ∀ i, Set (E i → ℝ)) (π : ∀ i, (E i → ℝ) → E i → ℝ)
      (f : ∀ i, E i → ℝ) (row : Fin H → Prop),
    (∀ i t, t ≤ H → live i t ∈ level i t) →
    let law := fun i (g : E i → ℝ) => Nat.rec (motive := fun _ => E i → ℝ)
      (fun _ => 1) (fun _ prevLaw e => prevLaw (prev i e) * g e)
    let ok := fun i g => ∀ j : Fin H,
      (∑ e ∈ level i (j.val+1), law i g (j.val+1) e) = 1 ∧
      law i g (j.val+1) (live i (j.val+1)) ∈ Set.Icc (0:ℝ) 1
    (∀ i u, u ∈ Q i → ok i (π i u)) →
    (∀ i, ∃ u ∈ Q i, ∀ j : Fin H, law i (π i u) (j.val+1) (live i (j.val+1)) = 1) →
    (∀ i, ok i (f i)) →
    let Z := ℕ × E false × E true
    let nodes := fun t => ((level false t) ×ˢ (level true t)).image (fun x => (t,x))
    let up := fun z : Z => (z.1-1, prev false z.2.1, prev true z.2.2)
    let reward := fun z : Z =>
      if h : z.1 - 1 < H then
        if row ⟨z.1 - 1,h⟩ then if z.2.1 = live false z.1 then (1:ℝ) else 0
        else if z.2.2 = live true z.1 then 0 else 1
      else 0
    let payoff := fun (a : E false → ℝ) (b : E true → ℝ) =>
      let joint := Nat.rec (motive := fun _ => Z → ℝ) (fun _ => (1:ℝ)) (fun _ prevLaw z =>
        prevLaw (up z) * a z.2.1 * b z.2.2 * 1)
      ∑ h : Fin H, ∑ z ∈ nodes (h.val+1), joint (h.val+1) z * reward z
    (∑ j : Fin H, (1 - if row j then law false (f false) (j.val+1) (live false (j.val+1))
        else law true (f true) (j.val+1) (live true (j.val+1)))) ≤
      sSup ((fun x => payoff (π false x) (f true)) '' Q false) -
      sInf ((fun y => payoff (f false) (π true y)) '' Q true))
    (H X Y : ℕ) (hH : 0 < H) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    let Record := ℕ × (Fin H → ℕ × ℕ)
    let Rule := Bool → Ω → Record → ℕ → ℕ → ℝ
    let valid := fun d : Rule => ∀ i w h n,
      (∀ a : Fin (n+1), 0 ≤ d i w h (n+1) a.val) ∧
      (∑ a : Fin (n+1), d i w h (n+1) a.val) = 1
    let unif : Rule := fun _ _ _ n _ => 1 / (n:ℝ)
    let B := fun k : Fin H → ℕ => ∑ j, (H-j.val)*k j
    let p := fun (k : Fin H → ℕ) (h : Fin H) =>
      ∏ j : Fin H, if j ≤ h then 1 / ((k j : ℝ)+1) else 1
    let R := fun k l => ∑ h : Fin H, (1 - min (p k h) (p l h))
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
    let possible := {r : ℝ | ∃ d : Rule, valid d ∧ trees d r}
    ∃ k l, B k ≤ X ∧ B l ≤ Y ∧
      (∀ u v, B u ≤ X → B v ≤ Y → R u v ≤ R k l) ∧
      valid unif ∧ trees unif (R k l) ∧
      (∀ d, valid d → ∀ r, trees d r → R k l ≤ r) ∧
      IsLeast possible (R k l) ∧ sInf possible = R k l := by
  intro Record Rule valid unif B p R ext trees possible
  obtain ⟨k,l,hk,hl,best,hu,tu,_⟩ := joint H X Y μ
  refine ⟨k,l,hk,hl,best,hu,tu,?_⟩
  suffices lower : ∀ d, valid d → ∀ r, trees d r → R k l ≤ r by
    have least : IsLeast possible (R k l) := by
      refine ⟨⟨unif,hu,tu⟩,?_⟩
      rintro r ⟨d,hd,ht⟩
      exact lower d hd r ht
    exact ⟨lower,least,least.csInf_eq⟩
  intro d hd r ht
  let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
  let cut := fun (u : Fin H → ℕ) (n : ℕ) (x : P u) (j : Fin H) =>
    if j.val < n then x j else 0
  let record := fun (u : Fin H → ℕ) (j : Fin H) (z : P u) =>
    ((0:ℕ), fun i : Fin H => if i.val < j.val then (u i+1, (z i).val) else (0,0))
  let PathData := fun (k : Fin H → ℕ) (s : P k)
      (O E : Type) (ft : Fintype E) (own : E → O) (par : O → Option E)
      (dep : O → ℕ) (level : ℕ → Finset E) (prev : E → E) (next : ℕ → E → O)
      (live : ℕ → E) (code : O → Record) (num : E → ℕ) =>
    letI : Fintype E := ft
    let menu := fun x => univ.filter (fun e => own e = x)
    (∀ x, ∃ e, own e = x) ∧
    (∀ x, dep x < H) ∧
    (∀ x e, par x = some e → dep (own e) < dep x) ∧
    level 0 = {live 0} ∧
    (∀ t ≤ H, live t ∈ level t) ∧
    (∀ t < H, prev (live (t+1)) = live t) ∧
    (∀ t < H, ∀ e ∈ level (t+1), prev e ∈ level t ∧ own e = next t (prev e)) ∧
    (∀ t < H, ∀ e ∈ level t, par (next t e) = if t=0 then none else some e) ∧
    (∀ t < H, ∀ e ∈ level t, ∀ a, own a = next t e → a ∈ level (t+1) ∧ prev a = e) ∧
    (∑ j : Fin H, (level (j.val+1)).card) ≤ H + B k ∧
    (∀ x, Set.BijOn num (menu x : Set E) (Set.Iio (menu x).card)) ∧
    (∀ j : Fin H, (menu (own (live (j.val+1)))).card = k j + 1 ∧
      code (own (live (j.val+1))) = record k j (cut k j.val s) ∧
      num (live (j.val+1)) = (s j).val)

  let q := fun i w (u : Fin H → ℕ) (j : Fin H) (z : P u) (a : Fin (u j+1)) =>
    d i w (record u j z) (u j+1) a.val
  let hit := fun i w u (s : P u) (j : Fin H) =>
    ∏ a : Fin H, if a ≤ j then q i w u a (cut u a.val s) (s a) else 1
  obtain ⟨identity,bound⟩ := average H X Y μ k l r
  have mass (i : Bool) (w : Ω) (u : Fin H → ℕ) (j : Fin H) :
      (∑ s, hit i w u s j) = Fintype.card (P u) * p u j :=
    identity u (q i w u) (fun a z => (hd i w (record u a z) (u a)).2) j
  apply bound (fun w => hit false w k) (fun w => hit true w l)
    (fun w => mass false w k) (fun w => mass true w l)
  intro s t
  let u : Bool → Fin H → ℕ := fun i => if i then l else k
  let secret : ∀ i, P (u i) := fun i => Bool.rec (motive := fun b => P (u b)) s t i
  have ex (i : Bool) : ∃ (O E : Type) (ft : Fintype E), ∃ own par dep level prev next live code num,
      PathData (u i) (secret i) O E ft own par dep level prev next live code num :=
    path H hH (u i) (secret i)
  choose O E ft own par dep level prev next live code num spec using ex
  let : ∀ i, Fintype (E i) := ft
  let Z := ℕ × E false × E true
  let nodes := fun n => ((level false n) ×ˢ (level true n)).image (fun x => (n,x))
  let up := fun z : Z => (z.1-1, prev false z.2.1, prev true z.2.2)
  let act : ∀ i, Z → E i := fun i =>
    Bool.rec (motive := fun b => Z → E b) (fun z => z.2.1) (fun z => z.2.2) i
  let obs := fun i (z : Z) => next i z.1 (act i z)
  let row := fun j => p k j ≤ p l j
  let reward := fun z : Z =>
    if h : z.1 - 1 < H then
      if row ⟨z.1 - 1,h⟩ then if z.2.1 = live false z.1 then (1:ℝ) else 0
      else if z.2.2 = live true z.1 then 0 else 1
    else 0
  have mem (n : ℕ) (z : Z) :
      z ∈ nodes n ↔ z.1 = n ∧ z.2.1 ∈ level false n ∧ z.2.2 ∈ level true n := by
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact ⟨rfl, mem_product.mp hy⟩
    · rintro ⟨hn,hx,hy⟩
      exact mem_image.mpr ⟨z.2,mem_product.mpr ⟨hx,hy⟩,Prod.ext hn.symm rfl⟩
  have drop (n : ℕ) (hn : n < H) (z : Z) (hz : z ∈ nodes (n+1)) :
      up z ∈ nodes n ∧ ∀ i, own i (act i z) = obs i (up z) := by
    obtain ⟨h,a,b⟩ := (mem _ _).mp hz
    obtain ⟨fa,ga⟩ := (spec false).2.2.2.2.2.2.1 n hn _ a
    obtain ⟨fb,gb⟩ := (spec true).2.2.2.2.2.2.1 n hn _ b
    refine ⟨(mem _ _).mpr ⟨by simp [up,h],fa,fb⟩,?_⟩
    intro i
    cases i
    · simpa [act,obs,up,h] using ga
    · simpa [act,obs,up,h] using gb
  have remember (n : ℕ) (hn : n < H) (z : Z) (hz : z ∈ nodes n) (i : Bool) :
      par i (obs i z) = if n=0 then none else some (act i z) := by
    obtain ⟨h,a,b⟩ := (mem _ _).mp hz
    unfold obs
    rw [h]
    apply (spec i).2.2.2.2.2.2.2.1 n hn
    cases i
    · exact a
    · exact b
  let c := fun _ : Z => (1:ℝ)
  have init : ∑ z ∈ nodes 0, c z = 1 := by
    simp [nodes,c,(spec false).2.2.2.1,(spec true).2.2.2.1]
  have kernel (n : ℕ) (hn : n < H) (y : Z) (hy : y ∈ nodes n)
      (a : E false) (b : E true)
      (ha : own false a = obs false y) (hb : own true b = obs true y) :
      (∑ z ∈ nodes (n+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1 := by
    rcases y with ⟨j,x,v⟩
    obtain ⟨h,hx,hv⟩ := (mem _ _).mp hy
    change j = n at h
    subst j
    obtain ⟨fa,ga⟩ := (spec false).2.2.2.2.2.2.2.2.1 n hn x hx a ha
    obtain ⟨fb,gb⟩ := (spec true).2.2.2.2.2.2.2.2.1 n hn v hv b hb
    have fil : ((nodes (n+1)).filter fun z =>
        up z = (n,x,v) ∧ act false z = a ∧ act true z = b) = {(n+1,a,b)} := by
      ext z
      rw [mem_filter,mem,mem_singleton]
      constructor
      · rintro ⟨⟨hn',_⟩,_,ha',hb'⟩
        exact Prod.ext hn' (Prod.ext ha' hb')
      · rintro rfl
        exact ⟨⟨rfl,fa,fb⟩,by simp [up,ga,gb],rfl,rfl⟩
    rw [fil]
    simp [c]
  have pay01 (z : Z) : reward z ∈ Set.Icc (0:ℝ) 1 := by
    unfold reward
    split_ifs <;> simp
  have game := ht nodes up O E ft own obs act par dep
    (fun i => (spec i).1) (fun i => (spec i).2.1) (fun i => (spec i).2.2.1)
    (fun n hn z hz => (drop n hn z hz).1) (fun n hn z hz => (drop n hn z hz).2)
    remember c (fun _ => le_rfl.trans zero_le_one) init (by
      intro n hn y hy a b ha hb
      convert kernel n hn y hy a b ha hb using 1
      all_goals congr 1; ext z; simp only [mem_filter]) reward pay01
  let menu := fun i x => univ.filter (fun e => own i e = x)
  let m := fun i (a : E i → ℝ) x => (par i x).elim (1:ℝ) a
  let Q := fun i => {a : E i → ℝ | (∀ e, 0 ≤ a e) ∧
                           ∀ x, (∑ e ∈ menu i x, a e) = m i a x}
  let π := fun i (a : E i → ℝ) e =>
    if m i a (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ)
    else a e / m i a (own i e)
  let χ : ℕ → Z → ℝ := Nat.rec (motive := fun _ => Z → ℝ) c
    (fun _ prev z => prev (up z) * c z)
  let A := fun i n => ((nodes n).filter fun z => 0 < χ n z).image (act i)
  have budget (i : Bool) : (∑ j : Fin H, (A i (j.val+1)).card) ≤ H + ext i := by
    have cost : B (u i) ≤ ext i := by cases i; exact hk; exact hl
    refine le_trans ?_ (((spec i).2.2.2.2.2.2.2.2.2.1).trans (Nat.add_le_add_left cost H))
    apply sum_le_sum
    intro j _
    apply card_le_card
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨_,ha,hb⟩ := (mem _ _).mp (mem_filter.mp hz).1
    cases i
    · exact ha
    · exact hb
  have actual := game budget code num (fun i => (spec i).2.2.2.2.2.2.2.2.2.2.1)
  refine ⟨_,actual.1,actual.2,?_⟩
  intro w
  let f := fun i e => d i w (code i (own i e)) (menu i (own i e)).card (num i e)
  have one (i : Bool) := single H hH (u i) (secret i) (O i) (E i) (ft i) (own i)
    (par i) (dep i) (level i) (prev i) (next i) (live i) (code i) (num i) (spec i)
  have jointBound := paired H hH E level prev live Q π f row
    (fun i => (spec i).2.2.2.2.1) (fun i => (one i).1) (fun i => (one i).2.1)
    (fun i => ((one i).2.2 (d i w) (hd i w)).1)
  refine le_trans ?_ jointBound
  apply sum_le_sum
  intro j _
  apply le_of_eq
  congr 1
  split
  · exact (((one false).2.2 (d false w) (hd false w)).2 j).symm
  · exact (((one true).2.2 (d true w) (hd true w)).2 j).symm

end AdaptiveFTRL.Foundations.RadiusTrees
