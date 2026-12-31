import Mathlib

namespace AdaptiveFTRL.Foundations.Binary
set_option autoImplicit false
set_option maxHeartbeats 900000
open Finset Real

/- Lemma 21 written in scalar form for the game of a single binary decision.
p is the mass on the bad arm, hit records the draw. The two count recursions
use the actual implicit-exploration denominators. Only the bad arm has a
nonzero loss. hmin gives the definition of the update (constant terms removed).
The gap is the terminal loss of the average plan, since the best loss is zero. -/
theorem result (T : ℕ) (η γ Δ : ℝ) (hT : 0 < T) (hη : 0 < η) (hγ : 0 < γ) (hΔ : 0 < Δ)
    (p m₀ m₁ L : ℕ → ℝ) (hit : ℕ → Bool)
    (init₀ : m₀ 0 = 0) (init₁ : m₁ 0 = 0) (initL : L 0 = 0)
    (hp : ∀ t < T, p t ∈ Set.Icc (0:ℝ) 1)
    (up₀ : ∀ t < T, m₀ (t+1) = m₀ t +
       (if hit t then 0 else 1 / (1 - p t + γ / (1 + m₀ t))))
    (up₁ : ∀ t < T, m₁ (t+1) = m₁ t +
       (if hit t then 1 / (p t + γ / (1 + m₁ t)) else 0))
    (upL : ∀ t < T, L (t+1) = L t +
       (if hit t then Δ / (p t + γ / (1 + m₁ t)) else 0))
    (hmin : ∀ t < T, ∀ u ∈ Set.Icc (0:ℝ) 1,
      let b := (1 + (m₀ t + m₁ t)/2)/η
      let F := fun r : ℝ => r*L t + b*(r*log (2*r)+(1-r)*log (2*(1-r)))
      F (p t) ≤ F u) :
    Δ / (1 + exp (2*η*Δ)) ≤ Δ * ((∑ t ∈ range T, p t) / T) := by
  have inv : ∀ t ≤ T, 0 ≤ m₀ t ∧ 0 ≤ m₁ t ∧ L t = Δ*m₁ t := by
    intro t
    induction t with
    | zero => intro; simp [init₀, init₁, initL]
    | succ t ih =>
      intro ht
      have h : t < T := ht
      obtain ⟨a,b,c⟩ := ih h.le
      obtain ⟨d,e⟩ := hp t h
      have f := sub_nonneg.mpr e
      rw [up₀ t h, up₁ t h, upL t h, c]
      cases hit t <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        refine ⟨by positivity,by positivity,by ring⟩
  have kl : ∀ x y : ℝ, 0 ≤ x → 0 < y → x ≠ y →
      x*log (2*y) + x-y < x*log (2*x) := by
    intro x y hx hy ne
    rcases hx.eq_or_lt with rfl | hx
    · simpa using hy
    have u := Real.log_lt_sub_one_of_pos (div_pos hy hx)
      (fun he => ne ((div_eq_one_iff_eq hx.ne').mp he).symm)
    rw [Real.log_div hy.ne' hx.ne'] at u
    have v := mul_lt_mul_of_pos_left u hx
    rw [mul_sub x (y/x) 1, mul_div_cancel₀ _ hx.ne'] at v
    rw [Real.log_mul (by norm_num) hy.ne', Real.log_mul (by norm_num) hx.ne']
    linarith
  have point : ∀ t ∈ range T, 1/(1+exp (2*η*Δ)) ≤ p t := by
    intro t ht
    have h := mem_range.mp ht
    obtain ⟨a,b,c⟩ := inv t h.le
    obtain ⟨d,e⟩ := hp t h
    let B := (1+(m₀ t+m₁ t)/2)/η
    have hB : 0 < B := by unfold B; positivity
    let z := L t / B
    let u := 1/(1+exp z)
    have hu : 0 < u := by unfold u; positivity
    have hu' : u < 1 := by
      unfold u
      exact (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos z])
    have rest : 1-u = u*exp z := by
      unfold u
      field_simp
      ring
    have logs : log (2*(1-u)) = log (2*u) + z := by
      rw [rest, ← mul_assoc, Real.log_mul (by positivity) (Real.exp_pos z).ne', Real.log_exp]
    have sol : p t = u := by
      by_contra hn
      have first := kl (p t) u d hu hn
      have second := kl (1-p t) (1-u) (sub_nonneg.mpr e) (sub_pos.mpr hu')
        (fun hh => hn (by linarith))
      rw [logs] at second
      have opt := hmin t h u ⟨hu.le,hu'.le⟩
      change p t*L t + B*(p t*log (2*p t)+(1-p t)*log (2*(1-p t))) ≤
        u*L t+B*(u*log (2*u)+(1-u)*log (2*(1-u))) at opt
      rw [logs] at opt
      have hz : L t = z*B := (div_mul_cancel₀ (L t) hB.ne').symm
      rw [hz] at opt
      linarith only [opt, mul_lt_mul_of_pos_left (add_lt_add first second) hB]
    have hz : z ≤ 2*η*Δ := by
      apply (div_le_iff₀ hB).mpr
      rw [c]
      unfold B
      field_simp
      nlinarith [mul_nonneg hΔ.le a]
    rw [sol]
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_right (Real.exp_le_exp.mpr hz) _)
  have agg := sum_le_sum point
  rw [sum_const,card_range,nsmul_eq_mul] at agg
  rw [show Δ / (1 + exp (2*η*Δ)) = Δ * (1/(1+exp (2*η*Δ))) by ring]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by exact_mod_cast hT : (0:ℝ) < T)).mpr
    (by simpa only [mul_comm] using agg)) hΔ.le

end AdaptiveFTRL.Foundations.Binary
