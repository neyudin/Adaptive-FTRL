import Mathlib

/-!
# Two ways to normalize the IXOMD update

The direct update changes the weight of the sampled action alone.
Subtracting the largest log weight before taking exponentials gives
the same conditional distribution and the same log normalizer in real
arithmetic. This is the scalar passed to the preceding menu on the path.
-/

namespace AdaptiveFTRL.IXOMD

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {A : Type} [Fintype A] (p : A → ℝ) (a : A) (d : ℝ)

def weight (i : A) := if i = a then p i * exp d else p i
def logWeight (i : A) := log (p i) + if i = a then d else 0
def normalizer := 1 - p a + p a * exp d

def peak := univ.sup' (show (univ : Finset A).Nonempty from ⟨a,mem_univ _⟩) (logWeight p a d)
def shifted (i : A) := exp (logWeight p a d i - peak p a d)
def total := ∑ i, shifted p a d i

lemma normalizes (h : ∑ i, p i = 1) : ∑ i, weight p a d i = normalizer p a d := by
  rw [← add_sum_erase univ _ (mem_univ a)] at h ⊢
  have rest : ∑ i ∈ univ.erase a, weight p a d i = ∑ i ∈ univ.erase a, p i :=
    sum_congr rfl fun i hi ↦ if_neg (mem_erase.mp hi).1
  rw [rest,weight,if_pos rfl,normalizer]
  linarith

lemma safe :
    (∀ i, 0 < shifted p a d i ∧ shifted p a d i ≤ 1) ∧
    1 ≤ total p a d ∧ total p a d ≤ Fintype.card A := by
  have bounded (i) : shifted p a d i ≤ 1 := by
    apply exp_le_one_iff.mpr
    exact sub_nonpos.mpr (le_sup' (logWeight p a d) (mem_univ i))
  obtain ⟨i,hi,hmax⟩ := exists_mem_eq_sup'
    (show (univ : Finset A).Nonempty from ⟨a,mem_univ _⟩) (logWeight p a d)
  have one : shifted p a d i = 1 := by
    rw [shifted,peak,hmax,sub_self,exp_zero]
  refine ⟨fun i ↦ ⟨exp_pos _,bounded i⟩,?_,?_⟩
  · rw [← one]
    exact single_le_sum (f := shifted p a d) (fun _ _ ↦ (exp_pos _).le) hi
  · simpa [total] using sum_le_sum (s := univ) (fun i _ ↦ bounded i)

variable (hp : ∀ i, 0 < p i) (h : ∑ i, p i = 1)
include hp

omit [Fintype A] in
lemma exact_weight (i : A) : exp (logWeight p a d i) = weight p a d i := by
  unfold logWeight weight
  rw [exp_add,exp_log (hp i)]
  by_cases e : i = a <;> simp [e]

lemma rescale (i : A) : shifted p a d i = weight p a d i / exp (peak p a d) := by
  rw [shifted,exp_sub,exact_weight p a d hp]

include h

lemma total_eq : total p a d = normalizer p a d / exp (peak p a d) := by
  unfold total
  simp_rw [rescale p a d hp]
  rw [← sum_div,normalizes p a d h]

theorem equivalent :
    0 < normalizer p a d ∧
    peak p a d + log (total p a d) = log (normalizer p a d) ∧
    (∀ i, shifted p a d i / total p a d = weight p a d i / normalizer p a d ∧
      exp (logWeight p a d i - log (normalizer p a d)) = weight p a d i / normalizer p a d) ∧
    ∑ i, shifted p a d i / total p a d = 1 := by
  have ht : 0 < total p a d := zero_lt_one.trans_le (safe p a d).2.1
  have hz : 0 < normalizer p a d := by
    rw [total_eq p a d hp h] at ht
    exact (div_pos_iff_of_pos_right (exp_pos _)).mp ht
  refine ⟨hz,?_,fun i ↦ ⟨?_,?_⟩,?_⟩
  · rw [total_eq p a d hp h,log_div hz.ne' (exp_pos _).ne',log_exp]
    ring
  · rw [rescale p a d hp i,total_eq p a d hp h]
    field_simp
  · rw [exp_sub,exact_weight p a d hp,exp_log hz]
  · rw [← sum_div]
    exact div_self ht.ne'

/-- With nonnegative estimated losses, a nonpositive change propagates
a nonpositive log normalizer to the previous menu. -/
lemma backward (hd : d ≤ 0) : log (normalizer p a d) ≤ 0 := by
  refine Real.log_nonpos (equivalent p a d hp h).1.le ?_
  have hle := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr hd) (hp a).le
  unfold normalizer
  linarith

end
end AdaptiveFTRL.IXOMD
