import Mathlib

namespace AdaptiveFTRL.Foundations.IntegratedClock
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 7500
open Finset Real
open scoped Classical

/- Proposition 23 on arbitrary joint random seeds and infinite reward
streams. The fair law is the same in both fair games since no choice of
arm affects its rewards. The one-arm player can reconstruct its full
record from its seed and past rewards, as can the k-arm player by
successively applying request. Every test uses its own information.
All requests are defined on every prefix, including after stopping.

P none is the fair probability, P (some j) uses an improved arm j.
Only the elementary properties of probability on observable events
are needed. P can be outer probability on all other sets. addCell
is additivity for a disjoint union with a finite observation cylinder.
Each such cylinder fixes the finite table of seed-dependent decisions
through a chosen horizon and a reward prefix. sharedLaw is independence
of the seed law from the game. fair and biased are the one-draw Bernoulli
laws, with the appropriate choice of arm on each prefix. No likelihood
ratio formulas are assumed.

Agreement and accuracy concern the actual unbounded stopping times.
The expectation is defined by the supremum of finite tail sums in the
extended reals, allowing infinity. A finite partial sum already gives
the asserted bound. The proof constructs a finite partition, derives
the probability of every cell, and cancels all likelihood factors after
stopping by a change of one reward at a time. -/
theorem result {Z P₀ X Y : Type} (k : ℕ) (hk : 4 ≤ k)
    (ε δ : ℝ) (he : 0 < ε) (he' : ε ≤ 1 / 16)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (P : Option (Fin k) → Set (Z × (ℕ → Bool)) → ℝ)
    (empty : ∀ j, P j ∅ = 0) (whole : ∀ j, P j Set.univ = 1)
    (mono : ∀ j, Monotone (P j))
    (shared : Z → P₀) (privateX : Z → X) (privateY : Z → Y)
    (request : P₀ → X → List Bool → Fin k)
    (testX : ℕ → P₀ → X → List Bool → Bool)
    (testY : P₀ → Y → List Bool → Bool)
    (out : P₀ → X → List Bool → Fin k → ℝ)
    (nonneg : ∀ p x v j, 0 ≤ out p x v j) (valid : ∀ p x v, ∑ j, out p x v j = 1) :
    let entry := fun (a : Z) (v : List Bool) =>
      (request (shared a) (privateX a) v,
       testX 1 (shared a) (privateX a) v,
       testX k (shared a) (privateX a) v,
       testY (shared a) (privateY a) v,
       fun j => decide (ε < 4*ε*(1-out (shared a) (privateX a) v j)))
    let codes := fun (m : ℕ) a (t : Fin m) (b : Fin t.val → Bool) => entry a (List.ofFn b)
    let H := fun (x : Z × (ℕ → Bool)) (t : ℕ) => List.ofFn (fun i : Fin t => x.2 i.val)
    let pull := fun x t => request (shared x.1) (privateX x.1) (H x t)
    let tx := fun n x t => testX n (shared x.1) (privateX x.1) (H x t)
    let ty := fun x t => testY (shared x.1) (privateY x.1) (H x t)
    let waitX := fun n x t => ∀ s ≤ t, tx n x s ≠ true
    let waitY := fun x t => ∀ s ≤ t, ty x s ≠ true
    let error := fun j x => ∃ t, tx k x t = true ∧ (∀ s < t, tx k x s ≠ true) ∧
      ε < 4*ε*(1-out (shared x.1) (privateX x.1) (H x t) j)
    let cyl := fun m (t : ℕ) (x : Z × (ℕ → Bool)) =>
      {y : Z × (ℕ → Bool) | codes m y.1 = codes m x.1 ∧ ∀ s < t, y.2 s = x.2 s}
    let mean := fun m => ∑ t ∈ range m, P none {x | waitX 1 x t}
    let target := (k:ℝ) * log (1/δ) / (128*ε^2)
    (∀ j m x B, Disjoint (cyl m m x) B →
      P j (cyl m m x ∪ B) = P j (cyl m m x) + P j B) →
    (∀ j m x, P (some j) (cyl m 0 x) = P none (cyl m 0 x)) →
    (∀ m t, t < m → ∀ x, P none (cyl m (t+1) x) = P none (cyl m t x) / 2) →
    (∀ j m t, t < m → ∀ x, P (some j) (cyl m (t+1) x) =
        P (some j) (cyl m t x) *
          (if pull x t = j then (if x.2 t then 1/2+4*ε else 1/2-4*ε) else 1/2)) →
    (∀ n, n = 1 ∨ n = k → P none {x | ∃ t, ¬(waitX n x t ↔ waitY x t)} = 0) →
    (∀ j, P (some j) {x | error j x} ≤ δ) →
    target ≤ mean (⌈12*target⌉₊+1) ∧ (target : EReal) ≤ ⨆ m, (mean m : EReal) := by
  intro entry codes H pull tx ty waitX waitY error cyl mean target
    addCell sharedLaw fair biased agreement accuracy
  let T := ⌈12*target⌉₊ + 1
  have htime : 0 < T := Nat.succ_pos _
  let E := mean T
  suffices bound : target ≤ E from ⟨bound,le_iSup_of_le T (EReal.coe_le_coe bound)⟩
  by_contra no
  apply no
  have hcut : 12*E ≤ T := by
    have := Nat.le_ceil (12*target)
    unfold T
    push_cast
    linarith
  let code := codes T
  let Seed := ↥(Set.range code)
  let rep := fun c : Seed => c.property.choose
  let pub := fun c => shared (rep c)
  let row := fun c => privateX (rep c)
  let col := fun c => privateY (rep c)
  let Ω := Seed × (Fin T → Bool)
  let bit := fun t (ω : Ω) => if h : t < T then ω.2 ⟨t,h⟩ else false
  let run := fun (ω : Ω) => (rep ω.1,fun t => bit t ω)
  let cell := fun ω => cyl T T (run ω)
  let w := fun ω => P none (cell ω)
  let history := fun (t : ℕ) (ω : Ω) => List.ofFn (fun i : Fin t => bit i.val ω)
  let arm := fun t (ω : Ω) => request (pub ω.1) (row ω.1) (history t ω)
  let times := fun f : ℕ → Bool => insert T ((range T).filter (fun t => f t = true))
  let first := fun f => (times f).min' ⟨T, mem_insert_self _ _⟩
  let τX := fun n (ω : Ω) => first (fun t => testX n (pub ω.1) (row ω.1) (history t ω))
  let τY := fun ω : Ω => first (fun t => testY (pub ω.1) (col ω.1) (history t ω))
  let τ := τX k
  let ρ := fun ω : Ω => out (pub ω.1) (row ω.1) (history (τ ω) ω)
  let z := 8 * ε
  let r := fun j t ω => if arm t ω = j then
    (if t < τ ω then (if bit t ω then 1 + z else 1 - z) else 1) else 1
  let L := fun j n ω => ∏ t ∈ range n, r j t ω
  let fullR := fun j t ω => if arm t ω = j then
    (if bit t ω then 1 + z else 1 - z) else 1
  let fullL := fun j n ω => ∏ t ∈ range n, fullR j t ω
  have codeRep (c : Seed) : code (rep c) = c.val := c.property.choose_spec
  let index := fun x : Z × (ℕ → Bool) =>
    ((⟨code x.1,x.1,rfl⟩ : Seed), fun t : Fin T => x.2 t.val)
  have member (x : Z × (ℕ → Bool)) (ω : Ω) : x ∈ cell ω ↔ index x = ω := by
    change (code x.1 = code (rep ω.1) ∧ ∀ s < T, x.2 s = bit s ω) ↔ _
    rw [codeRep]
    constructor
    · rintro ⟨a,b⟩
      refine Prod.ext (Subtype.ext a) ?_
      funext i
      simpa only [bit,dif_pos i.isLt] using b i.val i.isLt
    · intro a
      subst ω
      exact ⟨rfl,fun s hs => by simp [bit,hs,index]⟩
  have unionMass (j : Option (Fin k)) (S : Finset Ω) :
      P j (⋃ ω ∈ S, cell ω) = ∑ ω ∈ S, P j (cell ω) := by
    induction S using Finset.induction_on with
    | empty => simp [empty]
    | @insert ω S h ih =>
      have dis : Disjoint (cell ω) (⋃ v ∈ S, cell v) := by
        apply Set.disjoint_left.mpr
        intro x hx h'
        obtain ⟨v,hv,hx'⟩ := Set.mem_iUnion₂.mp h'
        exact h (((member x v).mp hx' ▸ (member x ω).mp hx) ▸ hv)
      have union : (⋃ v ∈ insert ω S, cell v) = cell ω ∪ ⋃ v ∈ S, cell v := by
        ext x
        simp
      rw [union,addCell j T (run ω) _ dis,ih,sum_insert h]
  have sub (j : Option (Fin k)) (B : Set (Z × (ℕ → Bool))) (f : Ω → Prop)
      [DecidablePred f] (inc : ∀ ω, f ω → cell ω ⊆ B) :
      (∑ ω, if f ω then P j (cell ω) else 0) ≤ P j B := by
    rw [← sum_filter,← unionMass]
    apply mono
    exact Set.iUnion_subset fun ω => Set.iUnion_subset fun h => inc ω (mem_filter.mp h).2
  have hw (ω : Ω) : 0 ≤ w ω := (empty none).symm.le.trans (mono none (Set.empty_subset _))
  have hnorm : ∑ ω, w ω = 1 := by
    have cover : (⋃ ω ∈ (univ : Finset Ω), cell ω) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion,member,mem_univ,Set.mem_univ,iff_true]
      exact ⟨index x,trivial,rfl⟩
    unfold w
    rw [← unionMass,cover,whole]
  have sameSeed (ω η : Ω) (h : ω.1 = η.1) : w ω = w η := by
    have prefixMass (n : ℕ) (hn : n ≤ T) :
        P none (cyl T n (run ω)) = P none (cyl T n (run η)) := by
      induction n with
      | zero => simp [cyl,run,h]
      | succ t ih => rw [fair T t hn,fair T t hn,ih (Nat.le_of_succ_le hn)]
    exact prefixMass T le_rfl
  have likelihood (j : Fin k) (ω : Ω) (n : ℕ) (le : n ≤ T) :
      P (some j) (cyl T n (run ω)) = P none (cyl T n (run ω)) * fullL j n ω := by
    induction n with
    | zero => simp [sharedLaw,fullL]
    | succ t ih =>
      rw [fair T t le,biased j T t le,ih (Nat.le_of_succ_le le)]
      have lr : fullL j (t+1) ω = fullL j t ω * fullR j t ω := prod_range_succ _ _
      rw [lr]
      have armEq : pull (run ω) t = arm t ω := rfl
      have bitEq : (run ω).2 t = bit t ω := rfl
      rw [armEq,bitEq]
      unfold fullR z
      split_ifs <;> ring
  have live (s : ℕ) (slt : s < T) (f : ℕ → Bool) :
      s < first f ↔ ∀ r ≤ s, f r ≠ true := by
    constructor
    · intro lt r hrs pos
      have hh : r ∈ times f := mem_insert_of_mem (mem_filter.mpr
        ⟨mem_range.mpr (lt_of_le_of_lt hrs slt),pos⟩)
      exact (lt_of_le_of_lt hrs lt).not_ge (min'_le _ r hh)
    · intro before'
      change s+1 ≤ (times f).min' ⟨T, mem_insert_self _ _⟩
      apply Finset.le_min'
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact slt
      · exact lt_of_not_ge (fun h => before' r h (mem_filter.mp hr).2)
  have entries (ω : Ω) (x) (hx : x ∈ cell ω) (t : ℕ) (ht : t < T) :
      entry x.1 (H x t) = entry (rep ω.1) (history t ω) := by
    change code x.1 = code (rep ω.1) ∧ (∀ s < T, x.2 s = bit s ω) at hx
    have hist : H x t = history t ω := by
      unfold H history
      apply congrArg List.ofFn
      exact funext fun i => hx.2 i.val (lt_trans i.isLt ht)
    rw [hist]
    exact congrFun (congrFun hx.1 (⟨t,ht⟩ : Fin T)) (fun i => bit i.val ω)
  have rowKey (n) (hn : n = 1 ∨ n = k) (ω : Ω) (x) (hx : x ∈ cell ω)
      (t : ℕ) (ht : t < T) :
      tx n x t = testX n (pub ω.1) (row ω.1) (history t ω) := by
    have a := entries ω x hx t ht
    rcases hn with rfl | rfl
    · exact congrArg (fun y => y.2.1) a
    · exact congrArg (fun y => y.2.2.1) a
  have waitRow (n) (hn : n = 1 ∨ n = k) (ω : Ω) (x) (hx : x ∈ cell ω)
      (s : ℕ) (hs : s < T) : waitX n x s ↔ s < τX n ω := by
    unfold τX
    rw [live s hs]
    refine forall_congr' fun r => forall_congr' fun hrs => ?_
    rw [rowKey n hn ω x hx r (lt_of_le_of_lt hrs hs)]
  have waitCol (ω : Ω) (x) (hx : x ∈ cell ω) (s : ℕ) (hs : s < T) :
      waitY x s ↔ s < τY ω := by
    unfold τY
    rw [live s hs]
    refine forall_congr' fun r => forall_congr' fun hrs => ?_
    have a := entries ω x hx r (lt_of_le_of_lt hrs hs)
    have b : ty x r = testY (pub ω.1) (col ω.1) (history r ω) :=
      congrArg (fun y => y.2.2.2.1) a
    rw [b]
  have xmax (n) (ω : Ω) : τX n ω ≤ T := Finset.min'_le _ T (mem_insert_self _ _)
  have ymax (ω : Ω) : τY ω ≤ T := Finset.min'_le _ T (mem_insert_self _ _)
  have agree (n) (hn : n = 1 ∨ n = k) : (∑ ω, if τX n ω = τY ω then 0 else w ω) = 0 := by
    apply le_antisymm
    · have h := sub none {x | ∃ t, ¬(waitX n x t ↔ waitY x t)} (fun ω => τX n ω ≠ τY ω)
      rw [agreement n hn] at h
      simp only [ne_eq,ite_not] at h
      apply h
      intro ω hnq x hx
      rcases lt_or_gt_of_ne hnq with lt|lt
      · have ht := lt_of_lt_of_le lt (ymax ω)
        refine ⟨τX n ω,?_⟩
        rw [waitRow n hn ω x hx _ ht,waitCol ω x hx _ ht]
        simp [lt]
      · have ht := lt_of_lt_of_le lt (xmax n ω)
        refine ⟨τY ω,?_⟩
        rw [waitRow n hn ω x hx _ ht,waitCol ω x hx _ ht]
        simp [lt]
    · apply sum_nonneg
      intro ω _
      split <;> first | exact hw ω | exact le_rfl
  have capMean : ∑ ω, w ω * (τX 1 ω : ℝ) ≤ E := by
    have eq (ω : Ω) : w ω * (τX 1 ω : ℝ) =
        ∑ t ∈ range T, if t < τX 1 ω then w ω else 0 := by
      rw [← sum_filter, show (range T).filter (fun t => t < τX 1 ω) = range (τX 1 ω) by
           have hi := xmax 1 ω; ext t; simp; omega, sum_const, card_range, nsmul_eq_mul,mul_comm]
    simp_rw [eq]
    rw [sum_comm]
    apply sum_le_sum
    intro t ht
    exact sub none {x | waitX 1 x t} (fun ω => t < τX 1 ω)
      (fun ω hl x hx => (waitRow 1 (.inl rfl) ω x hx t (mem_range.mp ht)).mpr hl)
  let bad := fun j ω => τ ω < T ∧ ε < 4*ε*(1 - ρ ω j)
  have errorCell (j) (ω : Ω) (h : bad j ω) :
      cell ω ⊆ {x | error j x} := by
    intro x hx
    obtain ⟨ht,hl⟩ := h
    have selected : testX k (pub ω.1) (row ω.1) (history (τ ω) ω) = true := by
      have hh : τ ω ∈ times (fun t => testX k (pub ω.1) (row ω.1) (history t ω)) :=
        min'_mem _ _
      exact (mem_filter.mp ((mem_insert.mp hh).resolve_left ht.ne)).2
    have accurate := entries ω x hx (τ ω) ht
    have flag : decide (ε < 4*ε*(1-out (shared x.1) (privateX x.1) (H x (τ ω)) j)) =
        decide (ε < 4*ε*(1-ρ ω j)) := congrArg (fun y => y.2.2.2.2 j) accurate
    refine ⟨τ ω,?_,?_,of_decide_eq_true (flag.trans (decide_eq_true hl))⟩
    · rw [rowKey k (.inr rfl) ω x hx _ ht,selected]
    · intro s hs
      exact (waitRow k (.inr rfl) ω x hx s (lt_trans hs ht)).mpr hs s le_rfl
  have fullAcc (j) : (∑ ω, if bad j ω then w ω * fullL j T ω else 0) ≤ δ := by
    have m := (sub (some j) {x | error j x} (bad j) (errorCell j)).trans (accuracy j)
    have eq (ω : Ω) : P (some j) (cell ω) = w ω * fullL j T ω :=
      likelihood j ω T le_rfl
    simp_rw [eq] at m
    exact m
  have hn (ω : Ω) (j : Fin k) : 0 ≤ ρ ω j := nonneg _ _ _ _
  have hs (ω : Ω) : ∑ j, ρ ω j = 1 := valid _ _ _
  have sameClock (n : ℕ) (hn' : n = 1 ∨ n = k) (ω : Ω) (h : 0 < w ω) : τX n ω = τY ω := by
    by_contra no
    have d : (if τX n ω = τY ω then 0 else w ω) ≤
          ∑ a, if τX n a = τY a then 0 else w a := by
      apply single_le_sum _ (mem_univ ω)
      intro a _
      split <;> first | exact hw a | exact le_rfl
    rw [agree n hn', if_neg no] at d
    exact h.not_ge d
  have common (ω : Ω) (h : 0 < w ω) : τX 1 ω = τ ω :=
    (sameClock 1 (.inl rfl) ω h).trans (sameClock k (.inr rfl) ω h).symm
  have hE : ∑ ω, w ω * (τ ω:ℝ) ≤ E := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) capMean
    intro ω _
    rcases (hw ω).eq_or_lt with h | h
    · simp [← h]
    · rw [common ω h]
  have hτ (ω : Ω) : τ ω ≤ T := Finset.min'_le _ T (mem_insert_self _ _)
  let toggle := fun (t : ℕ) (ω : Ω) =>
    (ω.1,fun i : Fin T => if i.val = t then !(ω.2 i) else ω.2 i)
  have toggle2 (t : ℕ) : Function.Involutive (toggle t) := by
    intro ω
    apply Prod.ext
    · rfl
    funext i
    by_cases h : i.val = t <;> simp [toggle, h]
  let flip := fun t => Function.Involutive.toPerm (toggle t) (toggle2 t)
  have law (t : ℕ) (_ : t < T) (ω : Ω) : w (flip t ω) = w ω := sameSeed _ _ rfl
  have coin (t : ℕ) (ht : t < T) (ω : Ω) : bit t (flip t ω) = !(bit t ω) := by
    change bit t (toggle t ω) = _
    simp [bit,toggle,ht]
  have past (t : ℕ) (ht : t < T) (s : ℕ) (hst : s < t) (ω : Ω) :
      bit s (flip t ω) = bit s ω := by
    change bit s (toggle t ω) = _
    simp [bit,toggle,hst.trans ht,hst.ne]
  have before (t : ℕ) (ht : t < T) (s : ℕ) (hs' : s ≤ t) (ω : Ω) :
      history s (flip t ω) = history s ω := by
    unfold history
    apply congrArg List.ofFn
    funext i
    exact past t ht i.val (lt_of_lt_of_le i.isLt hs') ω
  have adapt (t : ℕ) (ht : t < T) (s : ℕ) (hs' : s ≤ t) (ω : Ω) :
      arm s (flip t ω) = arm s ω := by
    unfold arm
    rw [before t ht s hs' ω]
    rfl
  have predict (t : ℕ) (ht : t < T) (s : ℕ) (hs' : s ≤ t) (ω : Ω) :
      s < τ (flip t ω) ↔ s < τ ω := by
    unfold τ τX
    rw [live s (lt_of_le_of_lt hs' ht), live s (lt_of_le_of_lt hs' ht)]
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hrs
    rw [before t ht r (hrs.trans hs') ω]
    rfl
  -- The unbounded failure event under an alternative is evaluated on
  -- complete tapes. Once a test has stopped, reward flips preserve its
  -- decision. They cancel each extra one-step likelihood factor exactly.
  have hacc (j : Fin k) : (∑ ω, if bad j ω then w ω * L j T ω else 0) ≤ δ := by
    let Δ := fun n ω => if bad j ω then w ω * (fullL j n ω - L j n ω) else 0
    have zero (n : ℕ) (h : n ≤ T) : ∑ ω, Δ n ω = 0 := by
      induction n with
      | zero => simp [Δ,fullL,L]
      | succ t ih =>
        have ht : t < T := h
        have pair (ω : Ω) : Δ (t+1) (flip t ω) + Δ (t+1) ω = 2 * Δ t ω := by
          by_cases on : t < τ ω
          · have liveZero (a : Ω) (hl : t < τ a) (n) (hn : n ≤ t+1) : Δ n a = 0 := by
              have eq : fullL j n a = L j n a := by
                apply prod_congr rfl
                intro s hs
                have l : s < τ a := lt_of_lt_of_le (mem_range.mp hs) (hn.trans hl)
                simp only [fullR,r,if_pos l]
              simp [Δ,eq]
            rw [liveZero _ ((predict t ht t le_rfl ω).mpr on) _ le_rfl,
              liveZero ω on _ le_rfl, liveZero ω on _ (Nat.le_succ t)]
            ring
          · have st : τ ω ≤ t := le_of_not_gt on
            have eq : τ (flip t ω) = τ ω := by
              rcases lt_trichotomy (τ (flip t ω)) (τ ω) with lt|eq|gt
              · exact False.elim (lt_irrefl _ ((predict t ht _ (lt.le.trans st) ω).mpr lt))
              · exact eq
              · exact False.elim (lt_irrefl _ ((predict t ht _ st ω).mp gt))
            have output : ρ (flip t ω) = ρ ω := by
              unfold ρ
              rw [eq,before t ht _ st ω]
              rfl
            have badEq : bad j (flip t ω) ↔ bad j ω := by unfold bad; rw [eq,output]
            have pre : L j t (flip t ω) = L j t ω := by
              apply prod_congr rfl
              intro s hs
              have l := mem_range.mp hs
              simp only [r,adapt t ht s l.le ω,past t ht s l ω,eq]
            have preFull : fullL j t (flip t ω) = fullL j t ω := by
              apply prod_congr rfl
              intro s hs
              have l := mem_range.mp hs
              simp only [fullR,adapt t ht s l.le ω,past t ht s l ω]
            have now (a : Ω) (off : ¬ t < τ a) : L j (t+1) a = L j t a := by
              simp [L,prod_range_succ,r,off]
            have step (a : Ω) : fullL j (t+1) a = fullL j t a * fullR j t a := prod_range_succ _ _
            have off : ¬ t < τ (flip t ω) := by rwa [eq]
            have two : fullR j t (flip t ω) + fullR j t ω = 2 := by
              simp only [fullR,adapt t ht t le_rfl ω,coin t ht ω]
              cases bit t ω <;> by_cases hj : arm t ω = j <;> simp [hj] <;> ring
            simp only [Δ,badEq,law t ht,step,preFull,now _ off,now _ on,pre]
            by_cases fail : bad j ω
            · simp only [fail,if_true]
              rw [show fullR j t (flip t ω) = 2 - fullR j t ω by linarith only [two]]
              ring
            · simp [fail]
        have a := sum_congr (s₁ := univ) rfl (fun ω _ => pair ω)
        rw [sum_add_distrib,← mul_sum,ih ht.le,
          Equiv.sum_comp (flip t) (fun ω => Δ (t+1) ω)] at a
        linarith only [a]
    have eq (ω : Ω) : Δ T ω = (if bad j ω then w ω * fullL j T ω else 0) -
        (if bad j ω then w ω * L j T ω else 0) := by
      unfold Δ
      split <;> ring
    have h := zero T le_rfl
    simp_rw [eq] at h
    rw [sum_sub_distrib] at h
    exact (sub_eq_zero.mp h).ge.trans (fullAcc j)
  have zp : 0 < z := by dsimp [z]; positivity
  have zsmall : z ≤ 1 / 2 := by unfold z; linarith
  have rp (j : Fin k) (t : ℕ) (ω : Ω) : 0 < r j t ω := by
    unfold r
    split_ifs <;> linarith
  have lp (j : Fin k) (ω : Ω) : 0 < L j T ω :=
    Finset.prod_pos fun i _ => rp j i ω
  have norm (j : Fin k) (n : ℕ) (hnT : n ≤ T) : ∑ ω, w ω * L j n ω = 1 := by
    induction n with
    | zero => simpa [L] using hnorm
    | succ t ih =>
      have ht : t < T := hnT
      have pre (ω : Ω) : L j t (flip t ω) = L j t ω := by
        apply prod_congr rfl
        intro s hs'
        have hst := mem_range.mp hs'
        simp only [r, adapt t ht s hst.le ω, past t ht s hst ω, predict t ht s hst.le ω]
      have pair (ω : Ω) : r j t (flip t ω) + r j t ω = 2 := by
        simp only [r, adapt t ht t le_rfl ω, coin t ht ω,predict t ht t le_rfl ω]
        cases bit t ω <;> by_cases hj : arm t ω = j <;> by_cases on : t < τ ω <;> simp [hj,on] <;> ring
      have add (ω : Ω) :
          w (flip t ω) * L j (t+1) (flip t ω) + w ω * L j (t+1) ω =
          2 * (w ω * L j t ω) := by
        have step (a : Ω) : L j (t+1) a = L j t a * r j t a := prod_range_succ _ _
        rw [law t ht, step, step, pre, ← mul_add, ← mul_add, pair]
        ring
      have a := sum_congr (s₁ := univ) rfl (fun ω _ => add ω)
      rw [sum_add_distrib, ← mul_sum, ih ht.le,
        Equiv.sum_comp (flip t) (fun ω => w ω * L j (t+1) ω)] at a
      linarith
  -- Sum the log likelihoods over alternatives before averaging over tapes.
  let R := fun t ω => if t < τ ω then (if bit t ω then 1+z else 1-z) else 1
  have one (t : ℕ) (ω : Ω) : ∑ j : Fin k, log (r j t ω) = log (R t ω) := by
    have e (j : Fin k) : log (r j t ω) = if arm t ω = j then log (R t ω) else 0 := by
      by_cases hj : arm t ω = j <;> simp [r,R,hj]
    simp only [e, sum_ite_eq, mem_univ, if_true]
  have ltape (ω : Ω) : ∑ j : Fin k, log (L j T ω) = ∑ t ∈ range T, log (R t ω) := by
    have e (j : Fin k) : log (L j T ω) = ∑ t ∈ range T, log (r j t ω) :=
      Real.log_prod fun t _ => (rp j t ω).ne'
    simp only [e]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => one t ω
  have p1 : 0 < 1-z := by linarith
  have p2 : 0 < 1+z := by positivity
  let N := ∑ ω, w ω * (τ ω : ℝ)
  have nn : 0 ≤ N := sum_nonneg fun ω _ => mul_nonneg (hw ω) (Nat.cast_nonneg _)
  have flog (t : ℕ) (ht : t < T) :
      ∑ ω, w ω * log (R t ω) =
        ∑ ω, w ω * (if t < τ ω then log (1-z^2)/2 else 0) := by
    have pair (ω : Ω) :
        w (flip t ω) * log (R t (flip t ω)) + w ω * log (R t ω) =
        2 * (w ω * (if t < τ ω then log (1-z^2)/2 else 0)) := by
      rw [law t ht, show 1-z^2=(1-z)*(1+z) by ring, Real.log_mul p1.ne' p2.ne']
      simp only [R, coin t ht ω, predict t ht t le_rfl ω]
      cases bit t ω <;> by_cases on : t < τ ω <;> simp [on] <;> ring
    have a := sum_congr (s₁ := univ) rfl (fun ω _ => pair ω)
    rw [sum_add_distrib, ← mul_sum,
      Equiv.sum_comp (flip t) (fun ω => w ω * log (R t ω))] at a
    linarith
  let D := fun j => ∑ ω, w ω * log (L j T ω)
  have agg : ∑ j, D j = N * (log (1-z^2)/2) := by
    unfold D
    rw [sum_comm]
    simp only [← mul_sum, ltape]
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_congr rfl (fun t ht => flog t (mem_range.mp ht))).trans ?_
    unfold N
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro ω _
    rw [← mul_sum, mul_assoc]
    congr 1
    rw [← sum_filter, show (range T).filter (fun t => t < τ ω) = range (τ ω) by
        have hi := hτ ω; ext t; simp; omega, sum_const, card_range, nsmul_eq_mul]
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
  let score := fun j ω => if bad j ω then M else 0
  let B := fun j => ∑ ω, w ω * score j ω
  have test (j : Fin k) : D j + B j ≤ log 2 := by
    have point (ω : Ω) :
        w ω * log (L j T ω) + w ω * score j ω ≤
        w ω * log 2 + w ω * L j T ω / 2 +
          (if bad j ω then w ω * L j T ω else 0) / (2*δ) - w ω := by
      have l := lp j ω
      have h := hw ω
      by_cases fail : bad j ω
      · have a := Real.log_le_sub_one_of_pos
          (show 0 < L j T ω*(1/δ)/2 by positivity)
        rw [Real.log_div (by positivity) (by norm_num),Real.log_mul l.ne' plus.ne'] at a
        have aa := mul_le_mul_of_nonneg_left a h
        have b : w ω * (L j T ω*(1/δ)/2 - 1) = w ω * L j T ω / (2*δ) - w ω := by ring
        rw [b] at aa
        simp only [score,fail,if_true,M]
        linarith [mul_nonneg h l.le]
      · have a := Real.log_le_sub_one_of_pos (show 0 < L j T ω/2 by positivity)
        rw [Real.log_div l.ne' (by norm_num)] at a
        simp only [score,fail,if_false,mul_zero,zero_div]
        linarith [mul_le_mul_of_nonneg_left a h]
    have a := sum_le_sum (s := univ) (fun ω _ => point ω)
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul,
      hnorm,norm j T le_rfl] at a
    have b : (∑ ω, if bad j ω then w ω * L j T ω else 0) / (2*δ) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by rw [show (1:ℝ)/2*(2*δ) = δ by ring]; exact hacc j)
    unfold D B
    linarith
  -- At most one coordinate of the recommendation can carry mass ≥ 3/4.
  let ok := fun ω => if τ ω < T then (1:ℝ) else 0
  have count (ω : Ω) : ok ω * (((k:ℝ)-1) * M) ≤ ∑ j, score j ω := by
    by_cases cap : τ ω < T
    case neg =>
      simp only [ok,if_neg cap,zero_mul]
      exact sum_nonneg fun j _ => by unfold score; split <;> linarith
    simp only [ok,if_pos cap,one_mul]
    have low (j : Fin k) (h : ¬bad j ω) : 3/4 ≤ ρ ω j := by
      simp only [bad,cap,true_and] at h
      apply le_of_mul_le_mul_left _ he
      linarith
    by_cases heavy : ∃ j, ¬bad j ω
    · obtain ⟨i,hi⟩ := heavy
      have eval' (j : Fin k) : score j ω = M - (if i = j then M else 0) := by
        by_cases ij : i = j
        · subst j; simp [score,hi]
        have hj : bad j ω := by
          by_contra n
          have a : ∑ l ∈ ({i,j} : Finset (Fin k)), ρ ω l ≤ ∑ l, ρ ω l :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => hn ω l)
          rw [sum_pair ij, hs] at a
          linarith [low i hi,low j n]
        simp [score,ij,hj]
      simp only [eval',sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        sum_ite_eq,mem_univ,if_true]
      exact le_of_eq (by ring)
    · have a : ∀ j, bad j ω := by simpa using heavy
      simp only [score,a,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith
  have enough : 11/12 ≤ ∑ ω, w ω * ok ω := by
    have markov (ω : Ω) : w ω * (T:ℝ) ≤ w ω * (τ ω:ℝ) + (w ω * ok ω) * T := by
      by_cases c : τ ω < T
      · simp only [ok,if_pos c,mul_one]
        exact le_add_of_nonneg_left (mul_nonneg (hw ω) (Nat.cast_nonneg _))
      · have eq := le_antisymm (hτ ω) (le_of_not_gt c)
        simp only [ok, if_neg c, mul_zero, zero_mul, add_zero, eq,le_refl]
    have ma := sum_le_sum (s := univ) (fun ω _ => markov ω)
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, hnorm] at ma
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<T by exact_mod_cast htime)
    linarith only [ma,hE,hcut]
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have count' : (11/12) * (((k:ℝ)-1)*M) ≤ ∑ j, B j := by
    have a := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (count ω) (hw ω))
    unfold B
    rw [sum_comm]
    apply (mul_le_mul_of_nonneg_right enough (mul_nonneg (by linarith) hm)).trans
    simp only [sum_mul, mul_assoc]
    simpa only [mul_sum, mul_assoc] using a
  have sumtest := sum_le_sum (s := univ) (fun j _ => test j)
  rw [sum_add_distrib, agg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sumtest
  -- Exact numerical constants.
  have info : (k:ℝ) * M ≤ 3 * N * (-log (1-z^2)/2) := by
    linarith only [sumtest, count', mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg (sub_nonneg.mpr hk') hm, hm]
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
  apply le_trans _ hE
  rw [div_le_iff₀ (by positivity)]
  change (k:ℝ)*M ≤ N * (128*ε^2)
  unfold z at tot
  linarith only [tot]

end AdaptiveFTRL.Foundations.IntegratedClock
