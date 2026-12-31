import Mathlib

namespace AdaptiveFTRL.Foundations.RadiusValue
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open Finset MeasureTheory
open scoped Classical

/- Theorem 24, minimax value on the hidden-sequence family. Indices start at zero. A tape records the
   actions on a run in which every private menu is full. A fixed game
   has hidden tapes s and t. On the first departure the chosen action
   still counts. Every subsequent action of that player must be zero.
   cut pads a private action history with zeros. Its length is supplied
   separately. The next menu can be computed from that history in the
   fixed game, so the reached coordinates are the distinct cuts of play.

   Q allows arbitrary distributions on full-menu tapes. For a behavioral
   recommendation, q j z is the distribution at the full menu after z.
   The player sees only its own earlier full menus and actions until a
   departure. The law below is generated on such histories. We check its
   normalization and its conditional choice probabilities at each cut,
   including the multiplication rule when a history has mass zero.
   realPlan projects a tape law onto actual realization coordinates.
   The projection ranges over precisely the nonnegative unit flows on
   reached prefixes. Values outside depths 0 through H are ignored.
   J averages the actual two-player stage rewards over private draws.
   The gap equals the difference of the extrema over these flows.
   The seed determining the recommendation pair can have any joint law.
   Only integrability of the resulting gaps is required.

   Models range over every pair of menu vectors within the budgets and
   every pair of hidden tapes. The lower bound allows the recommendation
   to depend on both vectors, but never on either hidden tape. Uniform
   play attains the bound using only the menu currently displayed.
   risks contains all expected gaps of a fixed rule. scores contains
   the worst expected gap of each admissible rule. Both the inner
   maximum and the outer minimum are proved to be attained. -/
theorem result (H X Y : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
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

end AdaptiveFTRL.Foundations.RadiusValue
