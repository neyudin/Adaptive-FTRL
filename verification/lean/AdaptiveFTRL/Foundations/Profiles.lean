import Mathlib

namespace AdaptiveFTRL.Foundations.Profiles
set_option autoImplicit false
open Finset Real

/- Theorems 3 and 15, deterministic implication on the event on which the
   two regret inequalities hold. Depths are indexed in reverse by j = d - 1
   so the weight is 1/(j+1). The bound holds for every upper bound Φ on
   (u - 1)d², including its maximum. The hypothesis on regret is restricted
   to active depths. This proof does not establish that probabilistic event. -/
theorem part1 (H : ℕ) (u V : Fin 2 → ℕ → ℕ) (R : Fin 2 → ℝ)
    (Γ T ε Φ gap : ℝ) (hΓ : 0 ≤ Γ) (hT : 0 < T)
    (hε : 0 < ε) (hΦ : 0 ≤ Φ)
    (hprof : ∀ i j, j < H → ((u i j : ℝ) - 1) * ((j : ℝ) + 1)^2 ≤ Φ)
    (hvis : ∀ i j, j < H → V i j ≤ u i j)
    (hreg : ∀ i, R i ≤ Γ * ∑ j ∈ range H,
      if 2 ≤ u i j then √(T * V i j) else 0)
    (hgap : T * gap = ∑ i, R i)
    (hbudget : 8 * Γ^2 * (∑ j ∈ range H, 1 / ((j : ℝ) + 1))^2 * Φ / ε^2 ≤ T) :
    gap ≤ ε := by
  let L : ℝ := ∑ j ∈ range H, 1 / ((j : ℝ) + 1)
  have hL : 0 ≤ L := by unfold L; positivity
  have one : ∀ i, R i ≤ Γ * (L * √(T * (2 * Φ))) := by
    intro i
    apply (hreg i).trans
    apply mul_le_mul_of_nonneg_left _ hΓ
    unfold L
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hjH := Finset.mem_range.mp hj
    have hd : 0 < (j : ℝ) + 1 := by positivity
    split_ifs with h
    · have h2 : (2 : ℝ) ≤ u i j := by exact_mod_cast h
      have hv : (V i j : ℝ) ≤ u i j := by exact_mod_cast hvis i j hjH
      have ha : (V i j : ℝ) * ((j : ℝ) + 1)^2 ≤ 2 * Φ := by
        calc
          _ ≤ 2 * ((u i j : ℝ) - 1) * ((j : ℝ) + 1)^2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          _ ≤ _ := by linarith [hprof i j hjH]
      rw [one_div, inv_mul_eq_div]
      apply (le_div_iff₀ hd).mpr
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left ha hT.le
    · positivity
  have hboth : T * gap ≤ 2 * (Γ * (L * √(T * (2 * Φ)))) := by
    rw [hgap, Fin.sum_univ_two, two_mul]
    exact add_le_add (one 0) (one 1)
  have hbudget' : 8 * Γ^2 * L^2 * Φ ≤ T * ε^2 :=
    (div_le_iff₀ (by positivity : 0 < ε^2)).mp hbudget
  apply le_of_mul_le_mul_left _ hT
  apply hboth.trans
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ = T * (8 * Γ^2 * L^2 * Φ) := by
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ T * (2 * Φ))]
      ring
    _ ≤ T * (T * ε^2) := mul_le_mul_of_nonneg_left hbudget' hT.le
    _ = _ := by ring

/- Corollary 17, deterministic upper-bound reduction for arbitrary T.
   M is any upper bound on d min(T, sqrt(u T)) at the active depths. -/
theorem part2 (H : ℕ) (u V : ℕ → ℕ) (R Γ M T : ℝ)
    (hΓ : 0 ≤ Γ) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hprof : ∀ j, j < H → 2 ≤ u j →
      ((j : ℝ) + 1) * min T (√((u j : ℝ) * T)) ≤ M)
    (hvis : ∀ j, j < H → (V j : ℝ) ≤ min T (u j : ℝ))
    (hreg : R ≤ Γ * ∑ j ∈ range H, if 2 ≤ u j then √(T * V j) else 0) :
    R ≤ Γ * (∑ j ∈ range H, 1 / ((j : ℝ) + 1)) * M := by
  apply hreg.trans
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ hΓ
  apply Finset.sum_le_sum
  intro j hj
  have hjH := Finset.mem_range.mp hj
  have hd : 0 < (j : ℝ) + 1 := by positivity
  split_ifs with h
  · have hv := le_min_iff.mp (hvis j hjH)
    have hmin : √(T * V j) ≤ min T (√((u j : ℝ) * T)) := by
      apply le_min
      · apply Real.sqrt_le_iff.mpr
        exact ⟨hT, by rw [sq]; exact mul_le_mul_of_nonneg_left hv.1 hT⟩
      · apply Real.sqrt_le_sqrt
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hv.2 hT
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hmin hd.le).trans (hprof j hjH h)
  · positivity

/- Corollary 19. A horizon of n+1 decisions is indexed 0,...,n.
   At every step give each reachable action two distinct successors,
   disjoint across actions. This is the injection supplied by perfect
   recall and the menu condition. No geometric sum estimate is assumed.
   The final implication uses a bound on the Nash gap as its only hypothesis about the run. -/
theorem result (n : ℕ) (A V : Fin 2 → ℕ → ℕ)
    (child : ∀ i j, j < n → (Fin (A i j) × Fin 2) → Fin (A i (j+1)))
    (hinj : ∀ i j (hj : j < n), Function.Injective (child i j hj))
    (hvis : ∀ i j, j ≤ n → V i j ≤ A i j)
    (C Γ gap T ε : ℝ)
    (hC : C = ∑ i, ∑ j ∈ range (n+1), (A i j : ℝ))
    (hΓ : 0 ≤ Γ) (hT : 0 < T) (hε : 0 < ε)
    (hgap : gap ≤ Γ / √T * ∑ i, ∑ j ∈ range (n+1), √(V i j : ℝ))
    (hbudget : 32 * Γ^2 * C / ε^2 ≤ T) :
    (∑ i, ∑ j ∈ range (n+1), √(V i j : ℝ)) ≤ 4 * √(2 * C) ∧ gap ≤ ε := by
  have grow (i : Fin 2) (j : ℕ) (hj : j < n) :
      2 * (A i j : ℝ) ≤ A i (j+1) := by
    have hc := Fintype.card_le_of_injective (child i j hj) (hinj i j hj)
    simp only [Fintype.card_prod, Fintype.card_fin] at hc
    rw [mul_comm]
    exact_mod_cast hc
  have step (i : Fin 2) (j : ℕ) (hj : j < n) :
      4 * √(A i j : ℝ) ≤ 3 * √(A i (j+1) : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith [grow i j hj, Nat.cast_nonneg (α := ℝ) (A i j)]
  have geometric (i : Fin 2) (k : ℕ) (hk : k ≤ n) :
      (∑ j ∈ range (k+1), √(V i j : ℝ)) ≤ 4 * √(A i k : ℝ) := by
    induction k with
    | zero =>
      rw [sum_range_succ, sum_range_zero, zero_add]
      have hv : (V i 0 : ℝ) ≤ A i 0 := by exact_mod_cast hvis i 0 hk
      linarith [Real.sqrt_le_sqrt hv, Real.sqrt_nonneg (A i 0 : ℝ)]
    | succ k ih =>
      rw [sum_range_succ]
      have hv : (V i (k+1) : ℝ) ≤ A i (k+1) := by exact_mod_cast hvis i (k+1) hk
      linarith [ih (by omega), step i k hk, Real.sqrt_le_sqrt hv]
  have hpos : 0 ≤ C := by rw [hC]; positivity
  have hlast : (A 0 n : ℝ) + A 1 n ≤ C := by
    rw [hC, Fin.sum_univ_two, sum_range_succ, sum_range_succ]
    have h0 : 0 ≤ ∑ j ∈ range n, (A 0 j : ℝ) := by positivity
    have h1 : 0 ≤ ∑ j ∈ range n, (A 1 j : ℝ) := by positivity
    linarith
  have hroot : √(A 0 n : ℝ) + √(A 1 n : ℝ) ≤ √(2 * C) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * C)]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (A 0 n)),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (A 1 n)),
      sq_nonneg (√(A 0 n : ℝ) - √(A 1 n : ℝ))]
  have bound : (∑ i, ∑ j ∈ range (n+1), √(V i j : ℝ)) ≤ 4 * √(2 * C) := by
    rw [Fin.sum_univ_two]
    linarith [geometric 0 n le_rfl, geometric 1 n le_rfl]
  refine ⟨bound, hgap.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left bound (show 0 ≤ Γ / √T by positivity)).trans
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < √T)).mpr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have hB := (div_le_iff₀ (by positivity : 0 < ε^2)).mp hbudget
  simp only [mul_pow, Real.sq_sqrt hT.le, Real.sq_sqrt (by positivity : 0 ≤ 2 * C)]
  linarith

end AdaptiveFTRL.Foundations.Profiles
