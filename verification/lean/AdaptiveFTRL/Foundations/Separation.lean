import Mathlib

namespace AdaptiveFTRL.Foundations.Separation
set_option autoImplicit false
open Real Finset

/- Appendix E.4, continuation on the deterministic chain. Depths start at 0.
   E i is the cost of the exit subtree per unit of mass. C is the
   objective before choosing the first action. No Bellman formula, entropy
   inequality or optimizer positivity is assumed. The reference cost C₀
   can be greater than the minimum, e.g. the uniform strategy's cost. -/
theorem result (H : ℕ) (E β p : ℕ → ℝ) (B C₀ : ℝ)
    (hB : 0 < B) (hb : ∀ i < H, 0 < β i ∧ β i ≤ B)
    (hp : ∀ i < H, p i ∈ Set.Icc (0 : ℝ) 1) :
    let C := fun x : ℕ → ℝ => ∑ i ∈ range H, (∏ j ∈ range i, x j) *
      ((1-x i)*E i + β i * (x i * log (2*x i) + (1-x i)*log (2*(1-x i))))
    (∀ x, (∀ i < H, x i ∈ Set.Icc (0 : ℝ) 1) → C p ≤ C x) →
    C p ≤ C₀ →
    (∏ i ∈ range H, p i) ≤
      exp (-(max (log 2 * (∑ i ∈ range H, β i) - C₀) 0) / B) := by
  intro C hmin href
  have tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
      x - y < x * log (2*x) - x * log (2*y) := by
    rcases hx.eq_or_lt with h | h
    · subst x
      simp [hy]
    have hn : y/x ≠ 1 := fun e => hne ((div_eq_one_iff_eq h.ne').mp e).symm
    have d := mul_lt_mul_of_pos_right (log_lt_sub_one_of_pos (div_pos hy h) hn) h
    rw [log_div hy.ne' h.ne', sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at d
    rw [log_mul (by norm_num) h.ne', log_mul (by norm_num) hy.ne']
    linarith
  let Z := fun (i : ℕ) (u : ℝ) => exp (-E i / β i) + exp (-u / β i)
  let V : ℕ → ℝ := Nat.rec 0 (fun j u => β (H-1-j) * (log 2 - log (Z (H-1-j) u)))
  let U := fun i => V (H-i)
  let q := fun i => exp (-U (i+1) / β i) / Z i (U (i+1))
  have hUH : U H = 0 := by simp [U, V]
  have zpos (i : ℕ) : 0 < Z i (U (i+1)) := by unfold Z; positivity
  have hq (i : ℕ) : 0 < q i ∧ q i < 1 := by
    refine ⟨div_pos (exp_pos _) (zpos i), (div_lt_one (zpos i)).mpr ?_⟩
    exact lt_add_of_pos_left _ (exp_pos _)
  let L := fun (i : ℕ) (x : ℝ) =>
    (1-x)*E i + β i * (x * log (2*x) + (1-x)*log (2*(1-x))) + x * U (i+1) - U i
  have eqL (i : ℕ) (hi : i < H) (x : ℝ) : L i x = β i *
      ((x * log (2*x) - x * log (2*q i)) +
       ((1-x) * log (2*(1-x)) - (1-x) * log (2*(1-q i)))) := by
    have hu : U i = β i * (log 2 - log (Z i (U (i+1)))) := by
      unfold U
      rw [show H-i = (H-(i+1))+1 by omega]
      change β (H-1-(H-(i+1))) * (log 2 - log (Z (H-1-(H-(i+1))) (V (H-(i+1))))) = _
      rw [show H-1-(H-(i+1)) = i by omega]
    have hcomp : 1 - q i = exp (-E i / β i) / Z i (U (i+1)) := by
      unfold q
      rw [sub_eq_iff_eq_add, ← add_div]
      exact (div_self (zpos i).ne').symm
    have cont : β i * log (2*q i) = U i - U (i+1) := by
      rw [log_mul (by norm_num) (hq i).1.ne', hu]
      unfold q
      rw [log_div (exp_pos _).ne' (zpos i).ne', log_exp]
      field_simp [(hb i hi).1.ne']
      ring
    have quit : β i * log (2*(1-q i)) = U i - E i := by
      rw [hcomp, log_mul (by norm_num) (div_pos (exp_pos _) (zpos i)).ne', hu,
        log_div (exp_pos _).ne' (zpos i).ne', log_exp]
      field_simp [(hb i hi).1.ne']
      ring
    unfold L
    linear_combination x * cont + (1-x) * quit
  have strictL (i : ℕ) (hi : i < H) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
      (hne : x ≠ q i) : 0 < L i x := by
    rw [eqL i hi x]
    apply mul_pos (hb i hi).1
    have h₁ := tangent x (q i) hx.1 (hq i).1 hne
    have h₂ := tangent (1-x) (1-q i) (sub_nonneg.mpr hx.2)
      (sub_pos.mpr (hq i).2) (by intro e; exact hne (by linarith))
    linarith
  have Lopt (i : ℕ) (hi : i < H) : L i (q i) = 0 := by
    rw [eqL i hi (q i)]
    ring
  have telescope (x : ℕ → ℝ) :
      ∑ i ∈ range H, (∏ j ∈ range i, x j)*L i (x i) = C x - U 0 := by
    let A := fun i => (∏ j ∈ range i, x j) * U i
    have aux := sum_range_sub A H
    have hh : A H = 0 := by simp [A,hUH]
    have hz : A 0 = U 0 := by simp [A]
    rw [hh, hz, zero_sub] at aux
    rw [sub_eq_add_neg, ← aux]
    unfold C
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold L A
    rw [prod_range_succ]
    ring
  have hopt : C q = U 0 := by
    apply sub_eq_zero.mp
    rw [← telescope]
    exact sum_eq_zero fun i hi => by rw [Lopt i (mem_range.mp hi), mul_zero]
  have hmq := hmin q fun i _ => ⟨(hq i).1.le, (hq i).2.le⟩
  rw [hopt] at hmq
  have hnon (i : ℕ) (hi : i ∈ range H) :
      0 ≤ (∏ j ∈ range i, p j) * L i (p i) := by
    have hi' := mem_range.mp hi
    refine mul_nonneg (prod_nonneg fun j hj => (hp j ((mem_range.mp hj).trans hi')).1) ?_
    by_cases h : p i = q i
    · rw [h,Lopt i hi']
    · exact (strictL i hi' _ (hp i hi') h).le
  have hpq (i : ℕ) (hi : i < H) : p i = q i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_contra hn
      have hpr : 0 < ∏ j ∈ range i, p j := by
        apply prod_pos
        intro j hj
        have hji := mem_range.mp hj
        rw [ih j hji (hji.trans hi)]
        exact (hq j).1
      have d := (mul_pos hpr (strictL i hi _ (hp i hi) hn)).trans_le
        (single_le_sum hnon (mem_range.mpr hi))
      rw [telescope] at d
      linarith
  have hCre : U 0 ≤ C₀ := by
    have e := sum_nonneg hnon
    rw [telescope] at e
    linarith
  have ident (i : ℕ) (hi : i < H) : U i - U (i+1) = β i * log (2*p i) := by
    have hu : U i = β i * (log 2 - log (Z i (U (i+1)))) := by
      unfold U
      rw [show H-i = (H-(i+1))+1 by omega]
      change β (H-1-(H-(i+1))) * (log 2 - log (Z (H-1-(H-(i+1))) (V (H-(i+1))))) = _
      rw [show H-1-(H-(i+1)) = i by omega]
    rw [hpq i hi,log_mul (by norm_num) (hq i).1.ne', hu]
    unfold q
    rw [log_div (exp_pos _).ne' (zpos i).ne', log_exp]
    field_simp [(hb i hi).1.ne']
    ring
  have pp (i : ℕ) (hi : i ∈ range H) : 0 < p i := by
    rw [hpq i (mem_range.mp hi)]
    exact (hq i).1
  have bound : B * log (∏ i ∈ range H, p i) ≤ U 0 - log 2 * (∑ i ∈ range H, β i) := by
    have aux := sum_range_sub' U H
    rw [hUH,sub_zero] at aux
    conv_rhs => lhs; rw [← aux]
    rw [log_prod (fun i hi => (pp i hi).ne'),mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [ident i hi',log_mul (by norm_num) (pp i hi).ne']
    have h := mul_le_mul_of_nonpos_right (hb i hi').2
      (log_nonpos (pp i hi).le (hp i hi').2)
    linarith
  have sp := prod_pos pp
  rw [← exp_log sp, exp_le_exp, le_div_iff₀ hB]
  apply le_neg.mpr
  apply max_le
  · linarith
  · have h := log_nonpos sp.le (prod_le_one (fun i hi => (pp i hi).le)
        (fun i hi => (hp i (mem_range.mp hi)).2))
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h hB.le)

end AdaptiveFTRL.Foundations.Separation
