import AdaptiveFTRL.ClockLaw

/-!
# Finite observations of the common stopping experiment

The seed can take uncountably many values. To analyze a transcript up to
time t, partition it by the answers to the finitely many queries of length
at most t and by the first t observed bits. The resulting integration
formula uses the original probability measures.
-/

namespace AdaptiveFTRL.ClockLaw

open Coins MeasureTheory Real Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Z : Type} [MeasurableSpace Z] {k : ℕ}
variable (r : Rule k Z) (ε : ℝ) (t : ℕ)

abbrev Observation (k t : ℕ) :=
  ((i : Fin (t+1)) → (Fin i.val → Bool) → Fin k × Bool × Bool × Bool × (Fin k → Bool)) ×
    (Fin t → Bool)

def key (x : Stream Z) : Observation k t := (codes r ε (t+1) x.1, fun i ↦ x.2 i.val)

abbrev Index := ↥(Set.range (key r ε t))

def rep (i : Index r ε t) : Stream Z := Classical.choose i.property

def cell (i : Index r ε t) := cyl r ε (t+1) t (rep r ε t i)

lemma mem_cell (x : Stream Z) (i : Index r ε t) :
    x ∈ cell r ε t i ↔ key r ε t x = i.val := by
  have e : key r ε t (rep r ε t i) = i.val := Classical.choose_spec i.property
  rw [← e]
  change (_ ∧ _) ↔ _
  simp [key,funext_iff, Fin.forall_iff]

lemma measurable_cell (i : Index r ε t) : MeasurableSet (cell r ε t i) :=
  measurable_cyl _ _ _ _ _

def Known {A : Type} (f : Stream Z → A) :=
  ∀ x y, y ∈ cyl r ε (t+1) t x → f y = f x

variable {r ε t}

lemma Known.measurable {A : Type} [MeasurableSpace A] {f : Stream Z → A}
    (h : Known r ε t f) : Measurable f := by
  let g := fun i : Index r ε t ↦ f (rep r ε t i)
  have he (x : Stream Z) : f x = g ⟨key r ε t x, Set.mem_range_self x⟩ := by
    apply h
    exact (mem_cell _ _ _ x _).mpr rfl
  have hk : Measurable (fun x ↦ (⟨key r ε t x, Set.mem_range_self x⟩ : Index r ε t)) := by
    have hc : Measurable (codes r ε (t+1)) :=
      measurable_pi_lambda _ fun _ ↦ measurable_pi_lambda _ fun b ↦
        measurable_entry r ε (List.ofFn b)
    have hq : Measurable (key r ε t) := (hc.comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun _ ↦ measurable_snd.eval)
    exact hq.subtype_mk
  rw [funext he]
  exact (Measurable.of_discrete (f := g)).comp hk

lemma Known.formula {f : Stream Z → ℝ} (h : Known r ε t f)
    (P : Measure (Stream Z)) [IsFiniteMeasure P] :
    Integrable f P ∧ ∫ x, f x ∂P =
      ∑ i : Index r ε t, P.real (cell r ε t i) * f (rep r ε t i) := by
  let g := fun i ↦ (cell r ε t i).indicator (fun _ ↦ f (rep r ε t i))
  have hg (i) : Integrable (g i) P :=
    (integrable_const _).indicator (measurable_cell r ε t i)
  have he : f = fun x ↦ ∑ i, g i x := by
    ext x
    let j : Index r ε t := ⟨key r ε t x,Set.mem_range_self x⟩
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · have hx : x ∈ cell r ε t j := (mem_cell _ _ _ _ j).mpr rfl
      rw [show g j x = f (rep r ε t j) from Set.indicator_of_mem hx _]
      exact h _ _ hx
    · intro i _ ne
      exact Set.indicator_of_notMem (fun hx ↦ ne (Subtype.ext ((mem_cell _ _ _ x i).mp hx).symm)) _
  constructor
  · rw [he]
    exact integrable_finsetSum _ fun i _ ↦ hg i
  · conv => lhs; rw [he]
    rw [integral_finsetSum _ fun i _ ↦ hg i]
    refine sum_congr rfl fun i _ ↦ ?_
    exact integral_indicator_const (f (rep r ε t i)) (measurable_cell r ε t i)

variable {x y : Stream Z}

lemma earlier {s : ℕ} (hs : s ≤ t) (h : y ∈ cyl r ε (t+1) t x) :
    y ∈ cyl r ε (s+1) s x := by
  refine ⟨?_, fun i hi ↦ h.2 i (hi.trans_le hs)⟩
  funext i b
  exact congrFun (congrFun h.1 ⟨i.val,by omega⟩) b

lemma Known.extend {s : ℕ} {A : Type} {f : Stream Z → A} (hf : Known r ε s f)
    (hs : s ≤ t) : Known r ε t f := fun _ _ h ↦ hf _ _ (earlier hs h)

lemma Known.event {f : Stream Z → Prop} (hf : Known r ε t f) :
    MeasurableSet {x | f x} := measurableSet_setOfPred.mpr hf.measurable

lemma Known.ind {A : Set (Stream Z)} {f : Stream Z → ℝ}
    (ha : Known r ε t fun x ↦ x ∈ A) (hf : Known r ε t f) :
    Known r ε t (A.indicator f) := by
  intro x y h
  by_cases hx : x ∈ A
  · have hy : y ∈ A := (ha x y h).mpr hx
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx, hf x y h]
  · have hy : y ∉ A := fun l ↦ hx ((ha x y h).mp l)
    rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hx]

lemma entry_eq {s : ℕ} (hs : s ≤ t) (h : y ∈ cyl r ε (t+1) t x) :
    entry r ε y.1 (history y s) = entry r ε x.1 (history x s) := by
  have u : history y s = history x s :=
    congrArg List.ofFn (funext fun i : Fin s ↦ h.2 i.val (i.isLt.trans_le hs))
  rw [u]
  exact congrFun (congrFun h.1 ⟨s,by omega⟩) (fun i ↦ x.2 i.val)

lemma test_eq {s : ℕ} (hs : s ≤ t) (h : y ∈ cyl r ε (t+1) t x) :
    r.testX k y.1 (history y s) = r.testX k x.1 (history x s) :=
  congrArg (fun z ↦ z.2.2.1) (entry_eq hs h)

lemma knows_wait : Known r ε t (fun x ↦ x ∈ waitX r k t) := by
  intro x y h
  apply propext
  constructor
  · intro hy i l
    rw [← test_eq l h]
    exact hy i l
  · intro hx i l
    rw [test_eq l h]
    exact hx i l

def drew (r : Rule k Z) (j : Fin k) (s : ℕ) :=
  {x : Stream Z | x ∈ waitX r k s ∧ pull r x s = j}

lemma knows_draw (j : Fin k) : Known r ε t (fun x ↦ x ∈ drew r j t) := by
  intro x y h
  have hp : pull r y t = pull r x t := congrArg Prod.fst (entry_eq le_rfl h)
  change (_ ∧ _) = (_ ∧ _)
  rw [hp,show (y ∈ waitX r k t) = (x ∈ waitX r k t) from knows_wait x y h]

def failAt (r : Rule k Z) (ε : ℝ) (j : Fin k) (t : ℕ) :=
  {x : Stream Z | r.testX k x.1 (history x t) = true ∧
    (∀ i < t, r.testX k x.1 (history x i) ≠ true) ∧
    ε < 4*ε*(1-r.out x.1 (history x t) j)}

lemma knows_failure (j : Fin k) : Known r ε t (fun x ↦ x ∈ failAt r ε j t) := by
  intro x y h
  have cmp := congrFun (congrArg (fun z ↦ z.2.2.2.2) (entry_eq le_rfl h)) j
  simp only [entry,decide_eq_decide] at cmp
  have ht : (∀ i < t, r.testX k y.1 (history y i) ≠ true) ↔
      (∀ i < t, r.testX k x.1 (history x i) ≠ true) := by
    constructor <;> intro a i hi
    · rw [← test_eq hi.le h]
      exact a i hi
    · rw [test_eq hi.le h]
      exact a i hi
  simp only [failAt,Set.mem_ofPred_eq,test_eq le_rfl h,ht,cmp]

def bit (Z : Type) (t : ℕ) (b : Bool) := {x : Stream Z | x.2 t = b}

lemma measurable_bit (b : Bool) : MeasurableSet (bit Z t b) :=
  (measurableSet_singleton b).preimage measurable_snd.eval

variable (μ : Measure Z) [IsProbabilityMeasure μ] (q : Chance)

omit [IsProbabilityMeasure μ] in
lemma fair_cell (i : Index r ε t) (b : Bool) :
    (law r μ q none).real (cell r ε t i ∩ bit Z t b) =
      (law r μ q none).real (cell r ε t i) / 2 := by
  let x := rep r ε t i
  let y : Stream Z := (x.1,Function.update x.2 t b)
  have eq (s : ℕ) (hs : s < t) : y.2 s = x.2 s := Function.update_of_ne hs.ne _ _
  have at_t : y.2 t = b := Function.update_self _ _ _
  have e : cell r ε t i = cyl r ε (t+1) t y := by
    ext z
    apply and_congr_right
    intro _
    exact forall_congr' fun s ↦ forall_congr' fun hs ↦ by rw [eq s hs]
  have f : cell r ε t i ∩ bit Z t b = cyl r ε (t+1) (t+1) y := by
    rw [e]
    ext z
    constructor
    · rintro ⟨⟨a,h⟩,l⟩
      refine ⟨a,fun s hs ↦ ?_⟩
      rcases (Nat.lt_succ_iff.mp hs).eq_or_lt with rfl|lt
      · exact (show z.2 _ = b from l).trans at_t.symm
      · exact h s lt
    · rintro ⟨a,h⟩
      exact ⟨⟨a,fun s hs ↦ h s (by omega)⟩,(h t (by omega)).trans at_t⟩
  rw [f,e,split_mass r ε μ q none (Nat.lt_succ_self t) y, if_neg (by simp)]
  ring

lemma fair_draw {A : Set (Stream Z)} (ha : Known r ε t (fun x ↦ x ∈ A)) (b : Bool) :
    (law r μ q none).real (A ∩ bit Z t b) = (law r μ q none).real A / 2 := by
  have hm : MeasurableSet A := ha.event
  have f := ha.ind (f := fun _ ↦ 1) (by intro _ _ _; rfl)
  have lawA (ν : Measure (Stream Z)) [IsFiniteMeasure ν] :
      ν.real A = ∑ i : Index r ε t, ν.real (cell r ε t i) *
        A.indicator (fun _ ↦ (1 : ℝ)) (rep r ε t i) := by
    have h := (f.formula ν).2
    rw [integral_indicator_const _ hm,smul_eq_mul,mul_one] at h
    exact h
  rw [← measureReal_restrict_apply hm,lawA,lawA (law r μ q none),sum_div]
  apply sum_congr rfl
  intro i _
  rw [measureReal_restrict_apply (measurable_cell _ _ _ _),fair_cell]
  ring

end
end AdaptiveFTRL.ClockLaw
