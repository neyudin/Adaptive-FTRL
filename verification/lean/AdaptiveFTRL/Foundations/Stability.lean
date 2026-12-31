import Mathlib

namespace AdaptiveFTRL.Foundations.Stability
set_option autoImplicit false

/-! # The shifted-entropy estimates in Appendix B.3

The examples use the paper's shift c. The letter a denotes the positive
post-observation weight λ; l is the nonnegative estimated loss.
The statements use real arithmetic, elementary analysis
and sums from Mathlib. -/

/-- The entropy function has the asserted derivative. Subtracting its tangent
gives exactly the shifted divergence, nonnegative on the whole half-line.
The final implication gives the upper bound used for the comparator penalty. -/
theorem part1 (u v c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < c) :
    let φ := fun x : ℝ => (x+c) * Real.log (x+c)
    let B := (u+c) * Real.log ((u+c)/(v+c)) - u + v
    HasDerivAt φ (Real.log (v+c) + 1) v ∧
    φ u - φ v - deriv φ v * (u-v) = B ∧ 0 ≤ B ∧
    (u ≤ 1 → B ≤ (u+c) * Real.log ((1+c)/c) + v) := by
  dsimp only
  have U : 0 < u+c := by positivity
  have V : 0 < v+c := by positivity
  have d : HasDerivAt (fun x : ℝ => (x+c)*Real.log (x+c)) (Real.log (v+c)+1) v := by
    have d₁ : HasDerivAt (fun x : ℝ => x+c) 1 v :=
      (hasDerivAt_id' v).add_const c
    convert d₁.mul (d₁.log V.ne') using 1
    all_goals first | rfl | rw [one_mul, mul_div_cancel₀ _ V.ne']
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [d.deriv, Real.log_div U.ne' V.ne']
    ring
  · have h := Real.log_le_sub_one_of_pos (div_pos V U)
    rw [Real.log_div V.ne' U.ne'] at h
    have hh := mul_le_mul_of_nonneg_left h U.le
    rw [mul_sub _ (_ / _) 1, mul_div_cancel₀ _ U.ne'] at hh
    rw [Real.log_div U.ne' V.ne']
    linarith
  · intro hu1
    have h := Real.log_le_log (div_pos U V)
      (div_le_div₀ (by linarith : 0 ≤ 1+c) (show u+c ≤ 1+c by linarith)
        hc (by linarith : c ≤ v+c))
    linarith [mul_le_mul_of_nonneg_left h U.le]

/-- The stability inequality with the actual supremum over nonnegative actions.
First bound every feasible value using log z ≤ z−1 at the exponential
tilt. Then use (1+x+x²/2)(1−x+x²/2) = 1+x⁴/4. -/
theorem part2 (v c a l : ℝ) (hv : 0 ≤ v) (hc : 0 < c) (ha : 0 < a) (hl : 0 ≤ l) :
    sSup ((fun u : ℝ => (v-u)*l - a*((u+c)*Real.log ((u+c)/(v+c))-u+v))
        '' Set.Ici 0) ≤ (v+c)*l^2/(2*a) := by
  refine csSup_le ⟨_, 0, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  change 0 ≤ u at hu
  have U : 0 < u+c := by positivity
  have V : 0 < v+c := by positivity
  let x := l/a
  have hx : 0 ≤ x := div_nonneg hl ha.le
  have ae : a*x = l := mul_div_cancel₀ _ ha.ne'
  have hex : Real.exp (-x) ≤ 1-x+x^2/2 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    have hp : 0 ≤ 1-x+x^2/2 := by nlinarith [sq_nonneg (x-1)]
    calc
      (1 : ℝ) ≤ (1-x+x^2/2)*(1+x+x^2/2) := by nlinarith [sq_nonneg (x^2)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hx) hp
  have P := Real.exp_pos (-x)
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos V P) U)
  rw [Real.log_div (mul_pos V P).ne' U.ne', Real.log_mul V.ne' P.ne', Real.log_exp] at h
  have h' := mul_le_mul_of_nonneg_left h U.le
  rw [mul_sub _ (_ / _) 1, mul_div_cancel₀ _ U.ne'] at h'
  rw [Real.log_div U.ne' V.ne']
  calc
    _ ≤ a * (v+c) * (Real.exp (-x)-1+x) := by
      rw [← ae]
      linarith only [mul_le_mul_of_nonneg_left h' ha.le]
    _ ≤ a * (v+c) * (x^2/2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hex]) (mul_pos ha V).le
    _ = _ := by
      rw [← ae]
      field_simp

/-- The telescoping logarithm used to sum stability costs. Here n t is
the cumulative estimated count through t completed episodes, initialized
at zero; d t is the next increment. This even holds for decreases that
preserve nonnegativity. -/
theorem part3 (T : ℕ) (n d : ℕ → ℝ) (h0 : n 0 = 0)
    (hn : ∀ t, 0 ≤ n t) (hstep : ∀ t < T, n (t+1) = n t + d t) :
    ∑ t ∈ Finset.range T, d t / (1 + n (t+1)) ≤ Real.log (1 + n T) := by
  calc
    _ ≤ ∑ t ∈ Finset.range T,
          (Real.log (1+n (t+1)) - Real.log (1+n t)) := by
      refine Finset.sum_le_sum ?_
      intro t ht
      have A : 0 < 1+n t := by linarith [hn t]
      have B : 0 < 1+n (t+1) := by linarith [hn (t+1)]
      have h := Real.log_le_sub_one_of_pos (div_pos A B)
      rw [Real.log_div A.ne' B.ne'] at h
      have e : d t / (1+n (t+1)) + (1+n t)/(1+n (t+1)) = 1 := by
        rw [← add_div, div_eq_iff B.ne', hstep t (Finset.mem_range.mp ht)]
        ring
      linarith
    _ = _ := by
      rw [Finset.sum_range_sub (fun k => Real.log (1+n k)), h0]
      simp

/-- Summing the inverse square-root charges of successively discovered
coordinates. The total is at most 2√V for any finite number of discoveries. -/
theorem result (V : ℕ) :
    ∑ j ∈ Finset.range V, 1 / Real.sqrt (↑(j+1) : ℝ) ≤ 2 * Real.sqrt V := by
  calc
    _ ≤ ∑ j ∈ Finset.range V, (2 * Real.sqrt (↑(j+1) : ℝ) - 2 * Real.sqrt j) := by
      refine Finset.sum_le_sum ?_
      intro j _
      have A := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
      have B := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (j+1))
      have K : (↑(j+1) : ℝ) = j + (1:ℝ) := by simp
      rw [div_le_iff₀ (by positivity : 0 < Real.sqrt (↑(j+1) : ℝ))]
      nlinarith only [A, B, K, sq_nonneg (Real.sqrt (↑(j+1) : ℝ) - Real.sqrt j)]
    _ = _ := by
      rw [Finset.sum_range_sub (fun k => 2 * Real.sqrt k)]
      simp

end AdaptiveFTRL.Foundations.Stability
