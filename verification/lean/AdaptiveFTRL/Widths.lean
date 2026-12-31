import AdaptiveFTRL.SelfPlay

/-!
# From observed widths to gap bounds

The stage sets may have different sizes for the two players. We keep the sum of roots and
the sum of counts separate, since replacing the latter by the square of the former can lose
a factor of the horizon.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Widths (K : Fin 2 → ℕ) := (i : Fin 2) → Fin (K i) → ℕ

variable {Ω E Z : Type} {H T : ℕ} {K : Fin 2 → ℕ} {I : ℝ}

def observed (x : Plays Ω K E) (T : ℕ) (ω : Ω) : Widths K :=
  fun i h ↦ (x i ω h).count T

def gamma (I : ℝ) := 22 * I + 25 * I^2

namespace Widths
variable (v : Widths K)

def total := ∑ i, ∑ h, (v i h : ℝ)

def roots := ∑ i, ∑ h, √(v i h : ℝ)

def gapBound (T : ℕ) (A B : ℝ) := A / √(T : ℝ) * v.roots + B / T * v.total

lemma total_nn : 0 ≤ v.total := by unfold total; positivity

lemma roots_nn : 0 ≤ v.roots := by unfold roots; positivity

lemma total_le_sq : v.total ≤ v.roots ^ 2 := by
  let f (p : Sigma fun i ↦ Fin (K i)) := √(v p.1 p.2 : ℝ)
  have hh := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := f) fun _ _ ↦ sqrt_nonneg _
  simpa only [total, roots, Fintype.sum_sigma, f, sq_sqrt (Nat.cast_nonneg _)] using hh

lemma roots_cauchy (hk : ∀ i, K i ≤ H) : v.roots ^ 2 ≤ 2 * (H : ℝ) * v.total := by
  let f (p : Sigma fun i ↦ Fin (K i)) := √(v p.1 p.2 : ℝ)
  have hh := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  simp only [Fintype.sum_sigma, f, sq_sqrt (Nat.cast_nonneg _), card_univ,
    Fintype.card_sigma, Fintype.card_fin] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ v.total_nn)
  have hc : ∑ i, K i ≤ 2 * H := by
    simpa using sum_le_sum (s := univ) (fun i _ ↦ hk i)
  exact_mod_cast hc

lemma total_mono {u : Widths K} (h : ∀ i j, v i j ≤ u i j) : v.total ≤ u.total := by
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by exact_mod_cast h i j

lemma roots_mono {u : Widths K} (h : ∀ i j, v i j ≤ u i j) : v.roots ≤ u.roots := by
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sqrt_le_sqrt (by exact_mod_cast h i j)

lemma total_le_roots (h : ∀ i j, v i j ≤ T) : v.total ≤ √(T : ℝ) * v.roots := by
  unfold total roots
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hh : (v i j : ℝ) ≤ T := by exact_mod_cast h i j
  calc
    _ = √(v i j : ℝ) * √(v i j : ℝ) := (mul_self_sqrt (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hh) (sqrt_nonneg _)

lemma gapBound_gamma (h : ∀ i j, v i j ≤ T) (I : ℝ) (ht : 0 < T) :
    v.gapBound T (22 * I) (25 * I^2) ≤ gamma I * v.roots / √(T : ℝ) := by
  unfold gapBound gamma
  refine (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (v.total_le_roots h) (by positivity))).trans ?_
  have hp : 0 < (T : ℝ) := by positivity
  apply le_of_eq
  field_simp
  rw [sq_sqrt hp.le]
  ring

lemma gapBound_sq (I : ℝ) (T : ℕ) :
    v.gapBound T (22 * I) (25 * I^2) ≤
      22 * I / √(T : ℝ) * v.roots + 25 * I^2 / T * v.roots^2 :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left v.total_le_sq (by positivity))

end Widths

lemma observed_budget (x : Plays Ω K E) (T : ℕ) (ω : Ω) (i : Fin 2) (h : Fin (K i)) :
    observed x T ω i h ≤ T := (x i ω h).count_le T

lemma observed_card [Fintype E] (s : Stage E) (t : ℕ) : s.count t ≤ Fintype.card E :=
  card_le_univ _

lemma dom_term {v : ℕ} (hi : 0 ≤ I) (h : 2 * I^2 * v ≤ T) :
    25 * I^2 * v ≤ 22 * I * √((T : ℝ) * v) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow (22 * I), sq_sqrt (by positivity)]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ I^2 * v by positivity)
  linarith only [hh, show 0 ≤ I^4 * (v : ℝ)^2 by positivity]

lemma regretBound_gamma {v : ℕ} (hv : v ≤ T) (I : ℝ) :
    regretBound T I v ≤ gamma I * √((T : ℝ) * v) := by
  have h : (v : ℝ) ≤ √((T : ℝ) * v) := by
    rw [le_sqrt (by positivity) (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (by positivity)
  rw [regretBound, gamma, add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

lemma bound_eq (s : Path H E) (T : ℕ) (A B : ℝ) :
    s.bound T (fun v ↦ A * √((T : ℝ) * v) + B * v) =
      A * (∑ h, √((T : ℝ) * (s h).count T)) + B * (∑ h, ((s h).count T : ℝ)) := by
  simp [Path.bound, sum_add_distrib, mul_sum]

lemma pair_bound_eq (x : Plays Ω K E) (ω : Ω) (ht : 0 < T) (A B : ℝ) :
    (∑ i, (x i ω).bound T (fun v ↦ A * √((T : ℝ) * v) + B * v)) / T =
      (observed x T ω).gapBound T A B := by
  simp only [Path.bound, Widths.gapBound, Widths.roots, Widths.total, observed,
    sqrt_mul (Nat.cast_nonneg _), ← mul_assoc, sum_add_distrib, ← mul_sum]
  have hp : 0 < (T : ℝ) := by positivity
  field_simp
  ring_nf
  rw [sq_sqrt hp.le]
  ring

end
end AdaptiveFTRL
