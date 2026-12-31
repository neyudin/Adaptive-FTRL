import Mathlib

namespace AdaptiveFTRL.Foundations.Exploration
set_option autoImplicit false

/-!
First-visit exploration. All samples below belong to a finite set Ω of
possible complete histories. The probability of a history is w. Fix the
conditioning history immediately after discovery, restart time at 0, and let
T denote the number of remaining draws. Let H t identify the information
before draw t. The sampled numerator z is zero on a miss, and is one
(reach) or a bounded loss (loss) on a visit. The product q*v is its
conditional mean. hmean states exactly that moment identity, tested against
any function of the information available before the draw.

For a fixed level a and a positive threshold I we prove the maximal
inequality, stopping before any draw with g < a. Both the exponential
one-step bound and the stopping argument are proved within this check.
A path of weight zero can be discarded. We require z = 0 where q = 0.
-/
open Finset Real in
theorem result {Ω S : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
    (T : ℕ) (H : ℕ → Ω → S) (z q g v : ℕ → Ω → ℝ)
    (hz : ∀ t < T, ∀ ω, 0 ≤ z t ω ∧ z t ω ≤ 1)
    (hq : ∀ t < T, ∀ ω, 0 ≤ q t ω)
    (hzero : ∀ t < T, ∀ ω, q t ω = 0 → z t ω = 0)
    (hv : ∀ t < T, ∀ ω, 0 ≤ v t ω)
    (hinfo : ∀ t < T, ∀ ω η, H t ω = H t η →
      (∀ r ≤ t, q r ω = q r η ∧ g r ω = g r η ∧ v r ω = v r η) ∧
      (∀ r < t, z r ω = z r η))
    (hmean : ∀ t < T, ∀ f : Ω → ℝ, (∀ ω η, H t ω = H t η → f ω = f η) →
      ∑ ω, w ω * (f ω * (z t ω - q t ω * v t ω)) = 0)
    (a I : ℝ) (ha : 0 < a) (hI : 0 < I) :
    let E := fun (t : ℕ) (ω : Ω) =>
      a * ∑ r ∈ range t, (z r ω / (q r ω + g r ω) - v r ω)
    let good := fun (t : ℕ) (ω : Ω) => ∀ r < t, a ≤ g r ω
    let hit := fun (t : ℕ) (ω : Ω) => ∃ s ≤ t, good s ω ∧ I ≤ E s ω
    (∑ ω, if hit T ω then w ω else 0) ≤ exp (-I) := by
  classical
  intro E good hit
  have step (x p b y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hp : 0 ≤ p)
      (hp0 : p = 0 → x = 0) (hy : 0 ≤ y) (hb : a ≤ b) :
      exp (a * (x / (p + b) - y)) ≤
        1 + (a * exp (-(a * y)) / p) * (x - p * y) := by
    rcases hp.eq_or_lt with he|hp'
    · have h := hp0 he.symm
      rw [h, ← he]
      simp only [zero_div, zero_sub, mul_neg, div_zero, zero_mul, neg_zero, add_zero]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hy))
    have hb' : 0 < p + b := by linarith
    have hu : exp (a * (x / (p + b))) ≤ 1 + a * x / p := by
      let u := a * (x / (p + b))
      have hu0 : 0 ≤ u := mul_nonneg ha.le (div_nonneg hx hb'.le)
      have hxb : a * x ≤ b := (mul_le_of_le_one_right ha.le hx').trans hb
      have hub : u * (p + a*x) ≤ a*x := by
        calc
          _ ≤ u * (p + b) := mul_le_mul_of_nonneg_left (by linarith) hu0
          _ = a*x := by unfold u; field_simp
      have hr : 1 ≤ (1 + a*x/p) * (1-u) := by
        apply le_of_mul_le_mul_right _ hp'
        field_simp
        nlinarith
      change exp u ≤ _
      apply (mul_le_mul_iff_left₀ (exp_pos (-u))).mp
      rw [← exp_add, add_neg_cancel, exp_zero]
      exact hr.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-u)])
        (by positivity))
    rw [mul_sub, sub_eq_add_neg, exp_add]
    refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_
    have h1 : (1 + a*y) * exp (-(a*y)) ≤ 1 := by
      calc
        _ ≤ exp (a*y) * exp (-(a*y)) := mul_le_mul_of_nonneg_right
          (by linarith [add_one_le_exp (a*y)]) (exp_pos _).le
        _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    calc
      _ = (1+a*y) * exp (-(a*y)) + a * exp (-(a*y)) / p * (x-p*y) := by
        field_simp
        ring
      _ ≤ _ := add_le_add_left h1 _
  let M := fun (t : ℕ) (ω : Ω) =>
    if hit t ω then exp I else if good t ω then exp (E t ω) else 0
  let f := fun (t : ℕ) (ω : Ω) =>
    if ¬hit t ω ∧ good (t+1) ω then
      exp (E t ω) * (a * exp (-(a * v t ω)) / q t ω)
    else 0
  have predictable (t : ℕ) (ht : t < T) (ω η : Ω) (h : H t ω = H t η) :
      f t ω = f t η := by
    obtain ⟨pred, past⟩ := hinfo t ht ω η h
    have agree (s : ℕ) (hs : s ≤ t) : E s ω = E s η := by
      unfold E
      congr 1
      apply sum_congr rfl
      intro r hr
      have hrt := (mem_range.mp hr).trans_le hs
      obtain ⟨a1,a2,a3⟩ := pred r hrt.le
      rw [a1, a2, a3, past r hrt]
    have valid (s : ℕ) (hs : s ≤ t+1) : good s ω ↔ good s η := by
      unfold good
      apply forall_congr'
      intro r
      apply forall_congr'
      intro hr
      rw [(pred r (by omega)).2.1]
    have hitEq : hit t ω ↔ hit t η := by
      unfold hit
      apply exists_congr
      intro s
      by_cases hs : s ≤ t
      · rw [agree s hs, valid s (by omega)]
      · simp only [hs, false_and]
    unfold f
    simp only [hitEq, valid (t+1) le_rfl, agree t le_rfl, (pred t le_rfl).1,
      (pred t le_rfl).2.2]
  have drift (t : ℕ) (ht : t < T) (ω : Ω) :
      M (t+1) ω ≤ M t ω + f t ω * (z t ω - q t ω * v t ω) := by
    by_cases crossed : hit t ω
    · have next : hit (t+1) ω := by
        obtain ⟨s,hs,d⟩ := crossed
        exact ⟨s, by omega, d⟩
      simp [M, f, crossed, next]
    have fresh (hn : hit (t+1) ω) : good (t+1) ω ∧ I ≤ E (t+1) ω := by
      obtain ⟨s,hs,d⟩ := hn
      rcases Nat.eq_or_lt_of_le hs with rfl|hs'
      · exact d
      · exact (crossed ⟨s, by omega, d⟩).elim
    by_cases active : good (t+1) ω
    · have curr : good t ω := fun r hr => active r (by omega)
      have bound : M (t+1) ω ≤ exp (E (t+1) ω) := by
        by_cases h : hit (t+1) ω
        · simpa only [M, if_pos h] using exp_le_exp.mpr (fresh h).2
        · simp [M, h, active]
      refine bound.trans ?_
      have inc : E (t+1) ω = E t ω + a * (z t ω / (q t ω + g t ω) - v t ω) := by
        simp only [E, sum_range_succ, mul_add]
      rw [inc, exp_add]
      refine (mul_le_mul_of_nonneg_left
        (step _ _ _ _ (hz t ht ω).1 (hz t ht ω).2 (hq t ht ω)
          (hzero t ht ω) (hv t ht ω) (active t (by omega))) (exp_pos _).le).trans ?_
      simp only [M, f, if_neg crossed, if_pos curr, if_pos (And.intro crossed active),
        mul_add, mul_one, mul_assoc, le_refl]
    · have nothit : ¬hit (t+1) ω := fun h => active (fresh h).1
      simp only [M, f, if_neg nothit, if_neg crossed, if_neg active,
        if_neg (show ¬(¬hit t ω ∧ good (t+1) ω) from fun e => active e.2),
        zero_mul, add_zero]
      split <;> positivity
  have budget (s : ℕ) (hs : s ≤ T) : ∑ ω, w ω * M s ω ≤ 1 := by
    induction s with
    | zero =>
      have m (ω : Ω) : M 0 ω = 1 := by
        have ne : ¬hit 0 ω := by simp [hit, E, hI.not_ge]
        simp [M, ne, good, E]
      simp [m, hnorm]
    | succ t ih =>
      have ht : t < T := by omega
      refine (sum_le_sum (s := univ) (fun ω _ =>
        mul_le_mul_of_nonneg_left (drift t ht ω) (hw ω))).trans ?_
      simp only [mul_add, sum_add_distrib, hmean t ht (f t) (predictable t ht), add_zero]
      exact ih ht.le
  apply (mul_le_mul_iff_left₀ (exp_pos I)).mp
  rw [← exp_add, neg_add_cancel, exp_zero, sum_mul]
  refine le_trans (sum_le_sum ?_) (budget T le_rfl)
  intro ω _
  by_cases h : hit T ω
  · simp [M, h]
  · have := hw ω
    simp only [if_neg h, zero_mul, M]
    split <;> positivity

end AdaptiveFTRL.Foundations.Exploration
