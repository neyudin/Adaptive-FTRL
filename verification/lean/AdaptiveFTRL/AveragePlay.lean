import AdaptiveFTRL.PayoffRange

/-!
# Playing an average strategy

Each player draws an episode index just once. Independent indices give the product of the
two average realization plans. The equalities also hold at leaves of probability zero.
-/

namespace AdaptiveFTRL.GameTree

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T : ℕ}
variable (g : GameTree N X D H)

lemma mix_row (p : Fin T → ℝ) (u : Fin T → D false → ℝ) (v : D true → ℝ) (y : g.Leaf) :
    g.leafLaw (∑ t, p t • u t) v y = ∑ t, p t * g.leafLaw (u t) v y := by
  simp only [leafLaw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma mix_col (p : Fin T → ℝ) (u : D false → ℝ) (v : Fin T → D true → ℝ) (y : g.Leaf) :
    g.leafLaw u (∑ t, p t • v t) y = ∑ t, p t * g.leafLaw u (v t) y := by
  simp only [leafLaw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem average_law {K : Fin 2 → ℕ} (u : g.Strategies K T) (y : g.Tape T) (z : g.Leaf) :
    g.leafLaw (Selection.fullAverage u y false) (Selection.fullAverage u y true) z =
      ∑ t : Fin T, ∑ r : Fin T, (T : ℝ)⁻¹ * (T : ℝ)⁻¹ *
        g.leafLaw (joint u false t (g.past t y)) (joint u true r (g.past r y)) z := by
  unfold Selection.fullAverage
  rw [g.mix_row]
  apply sum_congr rfl
  intro t _
  rw [g.mix_col, mul_sum]
  exact sum_congr rfl fun _ _ ↦ (mul_assoc ..).symm

end
end AdaptiveFTRL.GameTree
