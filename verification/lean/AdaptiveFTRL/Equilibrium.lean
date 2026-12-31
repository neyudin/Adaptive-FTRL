import AdaptiveFTRL.BestResponse

/-!
# Existence of plans with zero Nash gap

Use the compact realization polytopes directly. The order of the arguments
in the saddle-point theorem puts the minimizing player first.
-/

namespace AdaptiveFTRL.GameTree

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H : ℕ}
variable (g : GameTree N X D H)

lemma payoff_mix_left (u w : D false → ℝ) (v : D true → ℝ) (a b : ℝ) :
    g.payoff (a • u + b • w) v = a * g.payoff u v + b * g.payoff w v := by
  simp only [payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma payoff_mix_right (u : D false → ℝ) (v w : D true → ℝ) (a b : ℝ) :
    g.payoff u (a • v + b • w) = a * g.payoff u v + b * g.payoff u w := by
  simp only [payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The minimum possible Nash gap in Definition 3 is zero. -/
theorem equilibrium :
    ∃ u ∈ g.U false, ∃ v ∈ g.U true, g.gap u v = 0 := by
  obtain ⟨x, y, hx, hy, _⟩ := g.pure_responses 0 0
  have lo : ∀ u ∈ g.U false, LowerSemicontinuousOn (g.payoff u) (g.U true) := by
    intro u _
    apply ContinuousOn.lowerSemicontinuousOn
    unfold payoff
    fun_prop
  have cvx : ∀ u ∈ g.U false, QuasiconvexOn ℝ (g.U true) (g.payoff u) := by
    intro u _
    apply ConvexOn.quasiconvexOn
    refine ⟨g.cv true, ?_⟩
    intro p hp q hq a b ha hb hab
    exact (g.payoff_mix_right u p q a b).le
  have up : ∀ v ∈ g.U true, UpperSemicontinuousOn (fun u ↦ g.payoff u v) (g.U false) := by
    intro v _
    apply ContinuousOn.upperSemicontinuousOn
    unfold payoff
    fun_prop
  have ccv : ∀ v ∈ g.U true, QuasiconcaveOn ℝ (g.U false) (fun u ↦ g.payoff u v) := by
    intro v _
    apply ConcaveOn.quasiconcaveOn
    refine ⟨g.cv false, ?_⟩
    intro p hp q hq a b ha hb hab
    exact (g.payoff_mix_left p q v a b).ge
  obtain ⟨v, hv, u, hu, hs⟩ := Sion.exists_isSaddlePointOn (f := fun v u ↦ g.payoff u v)
    ⟨y, hy.1⟩ (g.cv true) (g.cp true) lo cvx (g.cv false) ⟨x, hx.1⟩ (g.cp false) up ccv
  exact ⟨u, hu, v, hv, (g.gap_zero_iff hu hv).mpr
    ⟨fun _ he ↦ hs v hv _ he, fun _ he ↦ hs _ he u hu⟩⟩

end
end AdaptiveFTRL.GameTree
