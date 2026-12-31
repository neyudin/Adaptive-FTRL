import AdaptiveFTRL.ClockCells

/-!
# Likelihood ratios before and after stopping

For a finite prefix the full ratio is the product of the conditional
reward ratios. For a stopped transcript we replace all factors after
the test succeeds by one. The two ratios agree on a first stop at t
when the full one is evaluated at t and the stopped one at any later
horizon.
-/

namespace AdaptiveFTRL.ClockLaw

open Coins MeasureTheory Real Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Z : Type} [MeasurableSpace Z] {k : ℕ}
variable (r : Rule k Z) (ε : ℝ) (q : Chance) (j : Fin k)

def ratio (b : Bool) : ℝ := if b then 2*q.val else 2*(1-q.val)

def factor (s : ℕ) (x : Stream Z) : ℝ :=
  if pull r x s = j then ratio q (x.2 s) else 1

def density (t : ℕ) (x : Stream Z) : ℝ := ∏ s ∈ range t, factor r q j s x

def active (s : ℕ) (x : Stream Z) : ℝ :=
  if x ∈ waitX r k s then factor r q j s x else 1

def stopped (t : ℕ) (x : Stream Z) : ℝ := ∏ s ∈ range t, active r q j s x

lemma knows_factor {s t : ℕ} (hs : s < t) : Known r ε t (factor r q j s) := by
  intro x y h
  have hp : pull r y s = pull r x s := congrArg Prod.fst (entry_eq hs.le h)
  rw [factor,factor,hp,h.2 s hs]

lemma knows_active {s t : ℕ} (hs : s < t) : Known r ε t (active r q j s) := by
  intro x y h
  have hw : (y ∈ waitX r k s) = (x ∈ waitX r k s) := knows_wait x y (earlier hs.le h)
  have hf : factor r q j s y = factor r q j s x := knows_factor r ε q j hs x y h
  simp only [active,hw,hf]

lemma knows_density (t : ℕ) : Known r ε t (density r q j t) :=
  fun _ _ h ↦ prod_congr rfl fun _ hi ↦ knows_factor r ε q j (mem_range.mp hi) _ _ h

lemma knows_stopped (t : ℕ) : Known r ε t (stopped r q j t) :=
  fun _ _ h ↦ prod_congr rfl fun _ hi ↦ knows_active r ε q j (mem_range.mp hi) _ _ h

lemma active_positive (hq : 0 < q.val) (hq' : q.val < 1) (s : ℕ) (x : Stream Z) :
    0 < active r q j s x := by
  unfold active factor ratio
  split_ifs <;> positivity

lemma stopped_positive (hq : 0 < q.val) (hq' : q.val < 1) (t : ℕ) (x : Stream Z) :
    0 < stopped r q j t x :=
  prod_pos fun _ _ ↦ active_positive r q j hq hq' _ x

lemma agrees {t : ℕ} {x : Stream Z} (before : ∀ s < t, r.testX k x.1 (history x s) ≠ true) :
    stopped r q j t x = density r q j t x := by
  apply prod_congr rfl
  intro i hi
  exact if_pos (show x ∈ waitX r k i from fun s hs ↦ before _ (hs.trans_lt (mem_range.mp hi)))

lemma freezes {t : ℕ} {x : Stream Z} (hx : x ∈ failAt r ε j t) (m : ℕ) (hm : t ≤ m) :
    stopped r q j m x = density r q j t x := by
  induction m,hm using Nat.le_induction with
  | base => exact agrees r q j hx.2.1
  | succ m le ih =>
    have no : x ∉ waitX r k m := fun h ↦ h t le hx.1
    rw [stopped,prod_range_succ,active,if_neg no,mul_one]
    exact ih

variable (μ : Measure Z) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma density_cell (m t : ℕ) (x : Stream Z) (ht : t ≤ m) :
    (law r μ q (some j)).real (cyl r ε m t x) =
      (law r μ q none).real (cyl r ε m t x) * density r q j t x := by
  induction t with
  | zero => rw [seed_mass,seed_mass]; simp [density]
  | succ t ih =>
    have l : t < m := ht
    have hi := ih l.le
    unfold density at hi ⊢
    rw [split_mass r ε μ q (some j) l,split_mass r ε μ q none l,hi,prod_range_succ]
    simp only [factor,ratio,Option.some.injEq,reduceCtorEq,if_false,eq_comm]
    split_ifs <;> ring

theorem change_of_law {t : ℕ} {f : Stream Z → ℝ} (hf : Known r ε t f) :
    ∫ x, f x ∂law r μ q (some j) = ∫ x, density r q j t x * f x ∂law r μ q none := by
  have hg : Known r ε t (fun x ↦ density r q j t x * f x) :=
    fun _ _ h ↦ congrArg₂ (· * ·) (knows_density r ε q j t _ _ h) (hf _ _ h)
  rw [(hf.formula _).2,(hg.formula _).2]
  apply sum_congr rfl
  intro i _
  rw [cell,density_cell r ε q j μ _ _ _ (Nat.le_succ _),mul_assoc]

variable {r ε}

lemma event_mass {t : ℕ} {A : Set (Stream Z)}
    (ha : Known r ε t (fun x ↦ x ∈ A)) :
    ∫ x, A.indicator (density r q j t) x ∂law r μ q none = (law r μ q (some j)).real A := by
  have hi := ha.ind (f := fun _ ↦ 1) (by intro _ _ _; rfl)
  have hm : MeasurableSet A := ha.event
  have h := change_of_law r ε q j μ hi
  rw [integral_indicator_const _ hm,smul_eq_mul,mul_one] at h
  rw [h]
  congr 1
  funext x
  by_cases hx : x ∈ A <;> simp [hx]

variable (r)

theorem unit_mass (t : ℕ) :
    ∫ x, stopped r q j t x ∂law r μ q none = 1 := by
  induction t with
  | zero => simp [stopped]
  | succ t ih =>
    let P := law r μ q none
    let A := waitX r k t
    have ha : Known r 0 t (fun x ↦ x ∈ A) := knows_wait
    have hab := ha.extend (Nat.le_succ t)
    have hi (n : ℕ) : Integrable (stopped r q j n) P :=
      ((knows_stopped r 0 q j n).formula P).1
    have hj (n : ℕ) : Integrable (A.indicator (density r q j n)) P :=
      ((knows_density r 0 q j n).formula P).1.indicator (measurable_wait r k t)
    have e : stopped r q j (t+1) = fun x ↦ stopped r q j t x +
        A.indicator (density r q j (t+1)) x - A.indicator (density r q j t) x := by
      ext x
      by_cases h : x ∈ A
      · have hh := agrees r q j (x := x) (t := t+1) fun i hi ↦ h i (by omega)
        have hs := agrees r q j (x := x) (t := t) fun i hi ↦ h i hi.le
        rw [hh,hs,Set.indicator_of_mem h,Set.indicator_of_mem h]
        ring
      · simp only [Set.indicator_of_notMem h,add_zero,sub_zero]
        rw [stopped,prod_range_succ,active,if_neg h,mul_one]
        rfl
    have hsum : Integrable (fun x ↦ stopped r q j t x +
        A.indicator (density r q j (t+1)) x) (law r μ q none) := (hi t).add (hj _)
    simp only [e]
    rw [integral_sub hsum (hj t), integral_add (hi t) (hj (t+1)),
      ih, event_mass q j μ hab, event_mass q j μ ha]
    ring

theorem stopped_failure (m t : ℕ) (ht : t ≤ m) :
    ∫ x, (failAt r ε j t).indicator (stopped r q j m) x ∂law r μ q none =
      (law r μ q (some j)).real (failAt r ε j t) := by
  rw [← event_mass q j μ (knows_failure (r := r) (ε := ε) (t := t) j)]
  congr 1
  funext x
  by_cases h : x ∈ failAt r ε j t
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    exact freezes r ε q j h m ht
  · simp [h]

end
end AdaptiveFTRL.ClockLaw
