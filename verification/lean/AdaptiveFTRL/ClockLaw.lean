import AdaptiveFTRL.Coins
import AdaptiveFTRL.Foundations.IntegratedClock

/-!
# Adaptive Bernoulli observations in Proposition 23

The seed space can encode shared and private randomness. A rule that
uses only one component can ignore the others. The column player observes
the rewards but never receives the row player's arm count as an argument.
The null and alternative experiments use the same seed distribution.
For every episode we draw a fresh pair of coins. The rule sees just the
coordinate selected by the arm it requests from the preceding history.
-/

namespace AdaptiveFTRL.ClockLaw

open Coins MeasureTheory Finset Real
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

abbrev Stream (Z : Type) := Z × (ℕ → Bool)
abbrev Raw (Z : Type) := Z × (ℕ → Bool × Bool)

structure Rule (k : ℕ) (Z : Type) [MeasurableSpace Z] where
  request : Z → List Bool → Fin k
  testX : ℕ → Z → List Bool → Bool
  testY : Z → List Bool → Bool
  out : Z → List Bool → Fin k → ℝ
  nonneg : ∀ z v j, 0 ≤ out z v j
  valid : ∀ z v, ∑ j, out z v j = 1
  arm : ∀ v, Measurable fun z ↦ request z v
  row : ∀ n v, Measurable fun z ↦ testX n z v
  col : ∀ v, Measurable fun z ↦ testY z v
  policy : ∀ v j, Measurable fun z ↦ out z v j

variable {k : ℕ} {Z : Type} [MeasurableSpace Z]
variable (r : Rule k Z) (ε : ℝ)

def history (x : Stream Z) (t : ℕ) := List.ofFn (fun i : Fin t ↦ x.2 i.val)

def pull (x : Stream Z) (t : ℕ) := r.request x.1 (history x t)

def observe (j : Option (Fin k)) (a : Fin k) (u : Bool × Bool) :=
  if j = some a then u.2 else u.1

def reward (j : Option (Fin k)) (w : Raw Z) (t : ℕ) : Bool :=
  observe j (r.request w.1 (List.ofFn (fun i : Fin t ↦ reward j w i.val))) (w.2 t)
termination_by t
decreasing_by exact i.isLt

def trace (j : Option (Fin k)) (w : Raw Z) : Stream Z := (w.1, reward r j w)

lemma current (j : Option (Fin k)) (w : Raw Z) (t : ℕ) :
    (trace r j w).2 t = observe j (pull r (trace r j w) t) (w.2 t) := by
  change reward r j w t = _
  rw [reward]
  rfl

def entry (z : Z) (v : List Bool) :=
  (r.request z v, r.testX 1 z v, r.testX k z v, r.testY z v,
    fun j ↦ decide (ε < 4*ε*(1-r.out z v j)))

def codes (m : ℕ) (z : Z) (i : Fin m) (b : Fin i.val → Bool) :=
  entry r ε z (List.ofFn b)

def seedCell (m : ℕ) (x : Stream Z) := {z | codes r ε m z = codes r ε m x.1}

def cyl (m t : ℕ) (x : Stream Z) :=
  {y : Stream Z | codes r ε m y.1 = codes r ε m x.1 ∧ ∀ i < t, y.2 i = x.2 i}

def face (j : Option (Fin k)) (x : Stream Z) (i : ℕ) :=
  {u | observe j (pull r x i) u = x.2 i}

lemma measurable_entry (v : List Bool) : Measurable fun z ↦ entry r ε z v := by
  refine (r.arm v).prodMk ((r.row 1 v).prodMk ((r.row k v).prodMk ((r.col v).prodMk ?_)))
  apply measurable_pi_lambda
  intro j
  have hs : MeasurableSet {z | ε < 4*ε*(1-r.out z v j)} :=
    measurableSet_lt measurable_const (measurable_const.mul
      (measurable_const.sub (r.policy v j)))
  convert Measurable.ite hs (measurable_const (a := true)) (measurable_const (a := false)) using 1
  ext z
  by_cases h : ε < 4*ε*(1-r.out z v j) <;> simp [h]
  exact fun _ ↦ inferInstance

lemma measurable_seed (m) (x : Stream Z) : MeasurableSet (seedCell r ε m x) := by
  apply (measurableSet_singleton (codes r ε m x.1)).preimage (f := codes r ε m)
  exact measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun b ↦
    measurable_entry r ε (List.ofFn b)

/-- For a fixed transcript the arm at time i is fixed, even though
the original request was a function of all the preceding rewards. -/
lemma pull_eq {m t : ℕ} {y x : Stream Z} (ht : t < m)
    (hs : codes r ε m y.1 = codes r ε m x.1)
    (hh : ∀ i < t, y.2 i = x.2 i) : pull r y t = pull r x t := by
  have h : history y t = history x t :=
    congrArg List.ofFn (funext fun i : Fin t ↦ hh i.val i.isLt)
  unfold pull
  rw [h]
  exact congrArg Prod.fst (congrFun (congrFun hs ⟨t,ht⟩) (fun i ↦ x.2 i.val))

theorem preimage (j : Option (Fin k)) {m t : ℕ} (ht : t ≤ m) (x : Stream Z) :
    trace r j ⁻¹' cyl r ε m t x = box (seedCell r ε m x) (face r j x) t := by
  ext w
  rw [mem_box]
  change (codes r ε m w.1 = codes r ε m x.1 ∧ ∀ i < t, (trace r j w).2 i = x.2 i) ↔
    codes r ε m w.1 = codes r ε m x.1 ∧ ∀ i < t, observe j (pull r x i) (w.2 i) = x.2 i
  apply and_congr_right
  intro hs
  constructor
  · intro h i hi
    have ha := pull_eq r ε (y := trace r j w) (x := x) (hi.trans_le ht) hs
      (fun u hu ↦ h u (hu.trans hi))
    rw [← ha, ← current]
    exact h i hi
  · intro h i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have ha := pull_eq r ε (y := trace r j w) (x := x) (hi.trans_le ht) hs
        (fun u hu ↦ ih u hu (hu.trans hi))
      rw [current,ha]
      exact h i hi

lemma measurable_lookup {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {f : Z → List Bool → B} (hf : ∀ v, Measurable fun z ↦ f z v) {t : ℕ}
    {z : A → Z} {b : A → Fin t → Bool} (hz : Measurable z) (hb : Measurable b) :
    Measurable (fun a ↦ f (z a) (List.ofFn (b a))) := by
  let F := fun p : (Fin t → Bool) × Z ↦ f p.2 (List.ofFn p.1)
  have hF : Measurable F := measurable_from_prod_countable_right fun b ↦ hf (List.ofFn b)
  exact hF.comp (hb.prodMk hz)

lemma measurable_reward (j : Option (Fin k)) (t : ℕ) :
    Measurable (fun w ↦ reward r j w t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    let b := fun w (i : Fin t) ↦ reward r j w i.val
    have hb : Measurable b := measurable_pi_lambda _ fun i ↦ ih _ i.isLt
    have ha := measurable_lookup r.arm measurable_fst hb
    have ho : Measurable (fun p : Fin k × (Bool × Bool) ↦ observe j p.1 p.2) :=
      Measurable.of_discrete
    have hu : Measurable (fun w : Raw Z ↦ w.2 t) := measurable_snd.eval
    convert ho.comp (ha.prodMk hu) using 1
    ext w
    rw [reward]
    rfl

lemma measurable_trace (j : Option (Fin k)) : Measurable (trace r j) :=
  measurable_fst.prodMk (measurable_pi_lambda _ (measurable_reward r j))

lemma measurable_cyl (m t : ℕ) (x : Stream Z) : MeasurableSet (cyl r ε m t x) := by
  have h : cyl r ε m t x = box (seedCell r ε m x) (fun i ↦ {x.2 i}) t := by
    ext
    simp [mem_box,cyl,seedCell]
  rw [h]
  exact measurable_box _ (measurable_seed r ε m x) (fun _ ↦ MeasurableSet.of_discrete)

def fair : Chance := ⟨1/2, by norm_num, by norm_num⟩

def biased (he : 0 < ε) (he' : ε ≤ 1/16) : Chance :=
  ⟨1/2+4*ε, by positivity, by linarith⟩

def pair (q : Chance) := (coin fair).prod (coin q)

instance (q : Chance) : IsProbabilityMeasure (pair q) := by unfold pair; infer_instance

lemma value (q : Chance) (b : Bool) : (coin q).real {b} = if b then q.val else 1-q.val := by
  cases b <;> simp [Coins.hit,Coins.miss]

lemma face_mass (q : Chance) (j : Option (Fin k)) (x : Stream Z) (i : ℕ) :
    (pair q).real (face r j x i) =
      if j = some (pull r x i) then (if x.2 i then q.val else 1-q.val) else 1/2 := by
  by_cases h : j = some (pull r x i)
  · have eq : face r j x i = Set.univ ×ˢ {x.2 i} := by
      ext u
      simp [face, observe, h]
    rw [if_pos h,eq,pair,measureReal_prod_prod,probReal_univ,one_mul,value]
  · have eq : face r j x i = {x.2 i} ×ˢ Set.univ := by
      ext u
      simp [face, observe, h]
    rw [if_neg h,eq,pair,measureReal_prod_prod,probReal_univ,mul_one,value]
    split <;> norm_num [fair]

variable (μ : Measure Z) [IsProbabilityMeasure μ] (q : Chance)

def law (j : Option (Fin k)) : Measure (Stream Z) :=
  (iid μ (pair q)).map (trace r j)

instance (j : Option (Fin k)) : IsProbabilityMeasure (law r μ q j) :=
  Measure.isProbabilityMeasure_map (measurable_trace r j).aemeasurable

omit [IsProbabilityMeasure μ] in
lemma mass_eq (j : Option (Fin k)) {m t : ℕ} (ht : t ≤ m) (x : Stream Z) :
    (law r μ q j).real (cyl r ε m t x) =
      μ.real (seedCell r ε m x) * ∏ i ∈ range t, (pair q).real (face r j x i) := by
  rw [law,measureReal_def,Measure.map_apply (measurable_trace r j) (measurable_cyl r ε m t x),
    preimage r ε j ht x,← measureReal_def]
  exact mass _ _ _ _ _ fun _ ↦ MeasurableSet.of_discrete

omit [IsProbabilityMeasure μ] in
lemma seed_mass (j : Option (Fin k)) (m : ℕ) (x : Stream Z) :
    (law r μ q j).real (cyl r ε m 0 x) = μ.real (seedCell r ε m x) := by
  rw [mass_eq r ε μ q j (Nat.zero_le m)]
  simp

omit [IsProbabilityMeasure μ] in
lemma split_mass (j : Option (Fin k)) {m t : ℕ} (ht : t < m) (x : Stream Z) :
    (law r μ q j).real (cyl r ε m (t+1) x) = (law r μ q j).real (cyl r ε m t x) *
      (if j = some (pull r x t) then (if x.2 t then q.val else 1-q.val) else 1/2) := by
  rw [mass_eq r ε μ q j ht, mass_eq r ε μ q j ht.le,prod_range_succ,
    face_mass r q j x t, mul_assoc]

def waitX (n : ℕ) (t : ℕ) :=
  {x : Stream Z | ∀ s ≤ t, r.testX n x.1 (history x s) ≠ true}

def waitY (t : ℕ) :=
  {x : Stream Z | ∀ s ≤ t, r.testY x.1 (history x s) ≠ true}

def disagreement (n : ℕ) :=
  {x : Stream Z | ∃ t, ¬(x ∈ waitX r n t ↔ x ∈ waitY r t)}

def error (j : Fin k) :=
  {x : Stream Z | ∃ t, r.testX k x.1 (history x t) = true ∧
    (∀ s < t, r.testX k x.1 (history x s) ≠ true) ∧
    ε < 4*ε*(1-r.out x.1 (history x t) j)}

lemma measurable_at {B : Type} [MeasurableSpace B] {f : Z → List Bool → B}
    (hf : ∀ v, Measurable fun z ↦ f z v) (t : ℕ) :
    Measurable fun x : Stream Z ↦ f x.1 (history x t) :=
  measurable_lookup hf measurable_fst (b := fun x : Stream Z ↦ fun i : Fin t ↦ x.2 i.val)
    (measurable_pi_lambda _ fun _ ↦ measurable_snd.eval)

lemma measurable_wait (n t : ℕ) : MeasurableSet (waitX r n t) := by
  unfold waitX
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    ((measurableSet_singleton true).preimage (measurable_at (r.row n) i)).compl

lemma measurable_error (j : Fin k) : MeasurableSet (error r ε j) := by
  unfold error
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun t ↦ ?_
  simp only [Set.ofPred_and]
  apply MeasurableSet.inter ((measurableSet_singleton true).preimage (measurable_at (r.row k) t))
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      ((measurableSet_singleton true).preimage (measurable_at (r.row k) i)).compl
  · have ho := measurable_at (f := fun z v ↦ r.out z v j) (fun v ↦ r.policy v j) t
    exact measurableSet_lt measurable_const (measurable_const.mul (measurable_const.sub ho))

/-- Time of the first positive test, including a possible stop at time zero.
Every unit of waiting contributes one to the extended sum. -/
def time (n : ℕ) (x : Stream Z) : ℝ≥0∞ :=
  ∑' t, (waitX r n t).indicator (fun _ ↦ (1 : ℝ≥0∞)) x

lemma time_at_stop (n t : ℕ) (x : Stream Z)
    (yes : r.testX n x.1 (history x t) = true)
    (first : ∀ s < t, r.testX n x.1 (history x s) ≠ true) : time r n x = t := by
  unfold time
  rw [tsum_eq_sum (s := range t)]
  · calc
      _ = ∑ _ ∈ range t, (1 : ℝ≥0∞) := by
        apply sum_congr rfl
        intro i hi
        exact Set.indicator_of_mem (show x ∈ waitX r n i from
          fun s hs ↦ first s (hs.trans_lt (mem_range.mp hi))) _
      _ = _ := by simp
  · intro i hi
    have h : t ≤ i := le_of_not_gt fun l ↦ hi (mem_range.mpr l)
    exact Set.indicator_of_notMem (show x ∉ waitX r n i from fun a ↦ a t h yes) _

lemma time_never (n : ℕ) (x : Stream Z)
    (never : ∀ t, r.testX n x.1 (history x t) ≠ true) : time r n x = ∞ := by
  have h (t : ℕ) : x ∈ waitX r n t := fun i _ ↦ never i
  unfold time
  simp_rw [Set.indicator_of_mem (h _)]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

lemma tail_sum (ν : Measure (Stream Z)) (n : ℕ) :
    ∫⁻ x, time r n x ∂ν = ∑' t, ν (waitX r n t) := by
  let f := fun t ↦ (waitX r n t).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf (t) : AEMeasurable (f t) ν :=
    (measurable_const.indicator (measurable_wait r n t)).aemeasurable
  unfold time
  rw [lintegral_tsum hf]
  apply tsum_congr
  intro t
  rw [lintegral_indicator_const (measurable_wait r n t),one_mul]

lemma measurable_disagreement (n : ℕ) : MeasurableSet (disagreement r n) := by
  have hy (t) : MeasurableSet (waitY r t) := by
    unfold waitY
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      ((measurableSet_singleton true).preimage (measurable_at r.col i)).compl
  unfold disagreement
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun t ↦ ?_
  have h : {x | ¬(x ∈ waitX r n t ↔ x ∈ waitY r t)} =
      waitX r n t \ waitY r t ∪ waitY r t \ waitX r n t := by
    ext
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
    tauto
  rw [h]
  exact ((measurable_wait r n t).diff (hy t)).union ((hy t).diff (measurable_wait r n t))

/-- Proposition 23 under the pushforward laws of the adaptive experiment.
The two null games use the same distribution of observations. The row
player can distinguish those games by the private argument to its test. -/
theorem expected_cost (hk : 4 ≤ k) (δ : ℝ) (he : 0 < ε) (he' : ε ≤ 1/16)
    (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    let P := law r μ (biased ε he he')
    (∀ n, n = 1 ∨ n = k → (P none).real (disagreement r n) = 0) →
    (∀ j, (P (some j)).real (error r ε j) ≤ δ) →
    (((k:ℝ)*log (1/δ)/(128*ε^2) : ℝ) : EReal) ≤
      ((∫⁻ x, time r 1 x ∂P none) : EReal) := by
  intro P agree accuracy
  let b := biased ε he he'
  have add (j m x B) (hdj : Disjoint (cyl r ε m m x) B) :
      (P j).real (cyl r ε m m x ∪ B) = (P j).real (cyl r ε m m x) + (P j).real B := by
    rw [Set.union_comm,add_comm]
    exact measureReal_union hdj.symm (measurable_cyl r ε m m x)
  have shared (j m x) :
      (P (some j)).real (cyl r ε m 0 x) = (P none).real (cyl r ε m 0 x) :=
    (seed_mass r ε μ b (some j) m x).trans (seed_mass r ε μ b none m x).symm
  have null (m t : ℕ) (ht : t < m) (x) : (P none).real (cyl r ε m (t+1) x) =
      (P none).real (cyl r ε m t x) / 2 := by
    rw [split_mass r ε μ b none ht x, if_neg (by simp)]
    ring
  have alt (j) (m t : ℕ) (ht : t < m) (x) :
      (P (some j)).real (cyl r ε m (t+1) x) = (P (some j)).real (cyl r ε m t x) *
        (if pull r x t = j then (if x.2 t then 1/2+4*ε else 1/2-4*ε) else 1/2) := by
    rw [split_mass r ε μ b (some j) ht x]
    have hb : b.val = 1/2+4*ε := rfl
    have hn : 1 - b.val = 1/2-4*ε := by rw [hb]; ring
    rw [hn,hb]
    simp only [Option.some.injEq, eq_comm]
    rfl
  have bound := Foundations.IntegratedClock.result k hk ε δ he he' hd hd'
    (fun j ↦ (P j).real) (fun _ ↦ measureReal_empty) (fun _ ↦ probReal_univ)
    (fun _ _ _ s ↦ measureReal_mono s) (fun _ ↦ ()) id id (fun _ ↦ r.request)
    (fun n _ ↦ r.testX n) (fun _ ↦ r.testY) (fun _ ↦ r.out)
    (fun _ ↦ r.nonneg) (fun _ ↦ r.valid) add shared null alt agree accuracy
  refine (EReal.coe_le_coe bound.1).trans ?_
  apply real_le_integral
  rw [tail_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
  let N := ⌈12 * ((k:ℝ)*log (1/δ)/(128*ε^2))⌉₊ + 1
  refine le_trans ?_ (ENNReal.sum_le_tsum (range N))
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  exact ofReal_measureReal (measure_ne_top _ _)

end
end AdaptiveFTRL.ClockLaw
