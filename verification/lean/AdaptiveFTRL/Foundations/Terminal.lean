import Mathlib

namespace AdaptiveFTRL.Foundations.Terminal
set_option autoImplicit false
open Finset Real

/- Corollary 4. Removing known constants changes neither the regret
against any fixed plan nor the deviation gap. q and u include the full
preterminal coordinates because early actions can affect terminal reach.
The objective on the terminal coordinates can still be minimized over the
full domain (see the last check in Game.lean for the image equivalence). -/
theorem part1 {E X Y : Type*} [Fintype E] (T H : ℕ)
    (q : Fin T → Fin H → E → ℝ) (u : Fin H → E → ℝ)
    (p : Fin T → Fin H → E → ℝ) (c : Fin H → ℝ)
    (hq : ∀ t h, ∑ e, q t h e*p t h e = 1)
    (hu : ∀ t h, ∑ e, u h e*p t h e = 1)
    (term : Fin T → ℝ) (U : X → Y → ℝ) (x x' : X) (y y' : Y) :
    let full := fun t => term t +
      ∑ h, ∑ e, (q t h e - u h e) * (p t h e * c h)
    let W := fun a b => U a b + ∑ h, c h
    (∑ t, full t) = ∑ t, term t ∧
      W x' y - W x y' = U x' y - U x y' := by
  intro full W
  refine ⟨sum_congr rfl fun t _ => ?_, by simp [W]⟩
  have zero (h : Fin H) : ∑ e, (q t h e - u h e) * (p t h e * c h) = 0 := by
    simp only [← mul_assoc, ← sum_mul, sub_mul, sum_sub_distrib, hq, hu, sub_self]
  simp [full,zero]

/- Terminal budget from the one-depth regret event and (3).
V counts sampled terminal coordinates. K is the largest terminal excess.
The multiplier G can in particular be 48 log(16(T+1)^4/δ). -/
theorem part2 (V : Fin 2 → ℕ) (R : Fin 2 → ℝ) (T K G ε gap : ℝ)
    (ht : 0 < T) (hk : 1 ≤ K) (hg : 0 ≤ G) (he : 0 < ε)
    (cap : ∀ i, (V i:ℝ) ≤ K+1)
    (reg : ∀ i, R i ≤ G * √(T * V i))
    (eq : T * gap = ∑ i, R i)
    (budget : 8 * G^2 * K / ε^2 ≤ T) : gap ≤ ε := by
  have kp : 0 < K := by linarith
  have one (i) : R i ≤ G * √(T * (2*K)) :=
    (reg i).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (by linarith [cap i]) ht.le)) hg)
  apply le_of_mul_le_mul_left _ ht
  rw [eq, Fin.sum_univ_two]
  refine (add_le_add (one 0) (one 1)).trans ?_
  have h := (div_le_iff₀ (by positivity : 0 < ε^2)).mp budget
  rw [← two_mul]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ = T * (8 * G^2 * K) := by
      simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ T * (2*K))]
      ring
    _ ≤ T * (T * ε^2) := mul_le_mul_of_nonneg_left h ht.le
    _ = _ := by ring

/- A singleton terminal coordinate for each player has mass one by
normalization. A payoff depending on these terminal plans therefore
gives zero gap for every pair of unilateral deviations. -/
theorem result {X Y : Type*} (x u : X) (y v : Y) (a : X → ℝ) (b : Y → ℝ)
    (rx ry : ℝ) (fx : ∀ z, a z * rx = 1) (fy : ∀ z, b z * ry = 1)
    (U : ℝ → ℝ → ℝ) :
    U (a u) (b y) - U (a x) (b v) = 0 := by
  have dx : rx ≠ 0 := by intro e; simpa [e] using fx x
  have dy : ry ≠ 0 := by intro e; simpa [e] using fy y
  have hx : a u = a x := mul_right_cancel₀ dx ((fx u).trans (fx x).symm)
  have hy : b y = b v := mul_right_cancel₀ dy ((fy y).trans (fy v).symm)
  rw [hx,hy,sub_self]

end AdaptiveFTRL.Foundations.Terminal
