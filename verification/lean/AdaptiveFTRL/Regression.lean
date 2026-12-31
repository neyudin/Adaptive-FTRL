import Mathlib

/-!
# Exponents on the doubling grid

Both axes have the same spacing after taking logarithms. The two normal
equations reduce to sums of rational numbers. We prove that they certify
the unique least-squares line for the *original* log budgets and log
horizons, including the fitted intercept. No log values are rounded.
-/

namespace AdaptiveFTRL.Regression

open Finset Real
noncomputable section
set_option autoImplicit false

variable {n : ℕ}

def error (x y : Fin n → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, (a + b*x i - y i)^2

/-- The unique line that minimizes the sum of squared errors. -/
def fit (x y : Fin n → ℝ) (a b : ℝ) : Prop :=
  ∀ c d : ℝ, error x y c d ≤ error x y a b ↔ c = a ∧ d = b

lemma normal (x y : Fin n → ℝ) (a b : ℝ)
    (h₀ : ∑ i, (a + b*x i - y i) = 0)
    (h₁ : ∑ i, x i * (a + b*x i - y i) = 0) (i j : Fin n) (ne : x i ≠ x j) :
    fit x y a b := by
  intro c d
  refine ⟨fun h ↦ ?_, ?_⟩
  · have cross : ∑ l, (c-a + (d-b)*x l) * (a+b*x l-y l) = 0 := by
      simp_rw [add_mul (c-a), mul_assoc (d-b)]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, h₀,h₁]
      ring
    have diff : error x y c d = error x y a b +
        2 * ∑ l, (c-a + (d-b)*x l) * (a+b*x l-y l) +
        ∑ l, (c-a + (d-b)*x l)^2 := by
      unfold error
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ ↦ by ring)
    have vanish (m : Fin n) : c-a + (d-b)*x m = 0 := by
      have hs : (c-a + (d-b)*x m)^2 ≤ ∑ l, (c-a + (d-b)*x l)^2 :=
        single_le_sum (f := fun l ↦ (c-a + (d-b)*x l)^2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ m)
      rw [diff,cross] at h
      nlinarith
    have zero : (d-b)*(x i-x j) = 0 := by linarith [vanish i,vanish j]
    have db := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr ne))
    have hi := vanish i
    rw [db,sub_self,zero_mul,add_zero] at hi
    exact ⟨sub_eq_zero.mp hi,db⟩
  · rintro ⟨rfl,rfl⟩
    exact le_rfl

def exponent (start : ℕ) (T : Fin n → ℕ) (b : ℝ) :=
  ∃ a, fit (fun i ↦ log (2 ^ (start+i.val) : ℝ)) (fun i ↦ log (T i : ℝ)) a b

theorem certify {T : Fin n → ℕ} (start : ℕ) (hn : 2 ≤ n) (e : Fin n → ℕ) (a b : ℝ)
    (grid : ∀ i, T i = 250 * 2 ^ e i)
    (h₀ : ∑ i, (a + b*i.val - e i) = 0)
    (h₁ : ∑ i, (i.val : ℝ) * (a + b*i.val - e i) = 0) :
    exponent start T b := by
  let c := log 250 + (a - b*start)*log 2
  let x := fun i : Fin n ↦ log (2 ^ (start+i.val) : ℝ)
  let y := fun i : Fin n ↦ log (T i : ℝ)
  have hx (i) : x i = (start+i.val : ℝ)*log 2 := by simp [x,log_pow]
  have hy (i) : y i = log 250 + (e i : ℝ)*log 2 := by
    rw [show y i = log (T i : ℝ) from rfl, grid]
    push_cast
    rw [log_mul (by norm_num) (by positivity), log_pow]
  have hr (i) : c + b*x i - y i = (a+b*i.val-e i)*log 2 := by
    rw [hx,hy]
    unfold c
    ring
  have centered : ∑ i, (c + b*x i - y i) = 0 := by
    simp_rw [hr]
    rw [← sum_mul,h₀,zero_mul]
  have linear : ∑ i, x i*(c + b*x i - y i) = 0 := by
    have step (i) : x i*(c + b*x i - y i) =
        ((start:ℝ)*(a+b*i.val-e i) + (i.val:ℝ)*(a+b*i.val-e i)) * (log 2)^2 := by
      rw [hr,hx]
      ring
    simp_rw [step]
    rw [← sum_mul,sum_add_distrib,← mul_sum,h₀,h₁]
    ring
  refine ⟨c,normal x y c b centered linear ⟨0,by omega⟩ ⟨1,by omega⟩ ?_⟩
  rw [hx,hx]
  norm_num

end
end AdaptiveFTRL.Regression
