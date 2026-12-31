import Mathlib

/-!
# Independent randomization for stopping experiments

A seed carries all randomness of the decision rule. Each future draw has
a fixed distribution, independent of the seed and of all earlier draws.
The finite-cylinder formula below also applies when the seed space is
uncountable and the experiment has no deterministic time horizon.
-/

namespace AdaptiveFTRL.Coins

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

abbrev Chance := Set.Icc (0:ℝ) 1

def coin (p : Chance) : Measure Bool := bernoulliMeasure true false p

instance (p : Chance) : IsProbabilityMeasure (coin p) := by unfold coin; infer_instance

lemma hit (p : Chance) : (coin p).real {true} = p :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
    (by simp) (by simp)

lemma miss (p : Chance) : (coin p).real {false} = 1 - p.val :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
    (by simp) (by simp)

variable {Z A : Type} [MeasurableSpace Z] [MeasurableSpace A]
variable (μ : Measure Z) (ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def iid : Measure (Z × (ℕ → A)) :=
  μ.prod (Measure.infinitePi (fun _ : ℕ ↦ ν))

instance probability : IsProbabilityMeasure (iid μ ν) := by unfold iid; infer_instance

def box (S : Set Z) (C : ℕ → Set A) (t : ℕ) : Set (Z × (ℕ → A)) :=
  S ×ˢ Set.pi (range t) C

omit [MeasurableSpace Z] [MeasurableSpace A] in
lemma mem_box (S : Set Z) (C : ℕ → Set A) (t : ℕ) (x : Z × (ℕ → A)) :
    x ∈ box S C t ↔ x.1 ∈ S ∧ ∀ i < t, x.2 i ∈ C i := by
  simp [box, Set.mem_pi]

lemma measurable_box {S : Set Z} {C : ℕ → Set A} (t : ℕ) (hs : MeasurableSet S)
    (hc : ∀ i, MeasurableSet (C i)) : MeasurableSet (box S C t) :=
  hs.prod (MeasurableSet.pi (Finset.countable_toSet _) (fun i _ ↦ hc i))

omit [IsProbabilityMeasure μ] in
lemma mass (S : Set Z) (C : ℕ → Set A) (t : ℕ) (hc : ∀ i, MeasurableSet (C i)) :
    (iid μ ν).real (box S C t) = μ.real S * ∏ i ∈ range t, ν.real (C i) := by
  rw [iid,box,measureReal_def,Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ ↦ hc i),ENNReal.toReal_mul,ENNReal.toReal_prod]
  rfl

omit [IsProbabilityMeasure μ] in
lemma next (S : Set Z) (C : ℕ → Set A) (t : ℕ) (hc : ∀ i, MeasurableSet (C i)) :
    (iid μ ν).real (box S C (t+1)) = (iid μ ν).real (box S C t) * ν.real (C t) := by
  rw [mass μ ν S C _ hc,mass μ ν S C _ hc,prod_range_succ,mul_assoc]

lemma real_le_integral {x : ℝ} {y : ℝ≥0∞} (h : ENNReal.ofReal x ≤ y) :
    (x : EReal) ≤ (y : EReal) := by
  have hy := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  rw [EReal.coe_ennreal_ofReal] at hy
  exact (EReal.coe_le_coe (le_max_left _ _)).trans hy

end
end AdaptiveFTRL.Coins
