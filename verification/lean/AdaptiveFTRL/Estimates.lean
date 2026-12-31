import Mathlib

/-!
# Finite-sample summaries in Appendix H

Each observation is the final gap of one run. The Student critical value is
a parameter. These identities concern arithmetic on a fixed sample, without
a claim about coverage after selection of the best parameters.
-/

namespace AdaptiveFTRL.Estimates

open Real Finset
noncomputable section
set_option autoImplicit false

variable {n : ℕ} (x : Fin n → ℝ)

def mean : ℝ := (∑ i, x i) / n

def squares : ℝ := ∑ i, (x i - mean x)^2

def half (q : ℝ) : ℝ := q * sqrt (squares x / (n-1 : ℝ)) / sqrt n

lemma sum_eq (hn : 0 < n) : ∑ i, x i = (n:ℝ) * mean x := by
  have h : (n:ℝ) ≠ 0 := by positivity
  unfold mean
  field_simp

lemma mean_shift (hn : 0 < n) (a b : ℝ) :
    mean (fun i ↦ a + b*x i) = a + b*mean x := by
  have h : (n:ℝ) ≠ 0 := by positivity
  unfold mean
  rw [sum_add_distrib, sum_const, ← mul_sum]
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma centered_sum (hn : 0 < n) : ∑ i, (x i - mean x) = 0 := by
  rw [sum_sub_distrib, sum_eq x hn, sum_const]
  simp

theorem sample_identity (hn : 0 < n) :
    squares x = (∑ i, (x i)^2) - n * mean x ^ 2 := by
  unfold squares
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_eq x hn,sum_const]
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma squares_shift (hn : 0 < n) (a b : ℝ) :
    squares (fun i ↦ a + b*x i) = b^2 * squares x := by
  unfold squares
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mean_shift _ hn]
  ring

theorem half_shift (hn : 1 < n) (a b q : ℝ) :
    half (fun i ↦ a + b*x i) q = |b| * half x q := by
  have h : 0 < n := by omega
  unfold half
  rw [squares_shift _ h, mul_div_assoc (b^2), Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs]
  ring

theorem standard_error (hn : 1 < n) (q : ℝ) :
    half x q ^ 2 = q^2 * squares x / ((n:ℝ)*(n-1)) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 ≤ squares x := sum_nonneg fun _ _ ↦ sq_nonneg _
  unfold half
  rw [div_pow,mul_pow,sq_sqrt (div_nonneg hs (by linarith)),sq_sqrt (by positivity),div_mul_eq_div_div]
  ring

theorem mean_threshold (hn : 0 < n) (ε : ℝ) :
    mean x ≤ ε ↔ ∑ i, x i ≤ ε*n := div_le_iff₀ (by positivity)

theorem overlap (a b u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Set.Icc (a-u) (a+u) ∩ Set.Icc (b-v) (b+v)).Nonempty ↔ |a-b| ≤ u+v := by
  rw [abs_le]
  constructor
  · rintro ⟨t,⟨tl,tu⟩,bl,bu⟩
    constructor <;> linarith
  · rintro ⟨h,h'⟩
    refine ⟨max (a-u) (b-v),⟨le_max_left _ _,?_⟩,le_max_right _ _,?_⟩ <;>
      apply max_le <;> linarith

/-- The first successful cell on a doubling grid can be selected even
if the observed gaps are not monotone in the budget. -/
def reached (g : ℕ → ℝ) (ε : ℝ) (m : ℕ) :=
  (range m).filter fun i ↦ g (250 * 2^i) ≤ ε

theorem earliest (g : ℕ → ℝ) (ε : ℝ) (m : ℕ) (h : (reached g ε m).Nonempty) :
    let i := (reached g ε m).min' h
    i < m ∧ g (250 * 2^i) ≤ ε ∧ ∀ j < i, ε < g (250 * 2^j) := by
  intro i
  have hg := mem_filter.mp (min'_mem (reached g ε m) h)
  have im := mem_range.mp hg.1
  refine ⟨im, hg.2, fun j ji ↦ lt_of_not_ge fun le ↦ ?_⟩
  exact (not_le.mpr ji) (min'_le _ j (mem_filter.mpr ⟨mem_range.mpr (ji.trans im),le⟩))

/-- Keeping fewer candidates can only raise the observed minimum. -/
theorem subset {A : Type} (g : A → ℝ) {s t : Finset A} (st : s ⊆ t)
    (hs : s.Nonempty) : t.inf' (hs.mono st) g ≤ s.inf' hs g := by
  exact le_inf' _ _ fun a ha ↦ inf'_le _ (st ha)

end
end AdaptiveFTRL.Estimates
