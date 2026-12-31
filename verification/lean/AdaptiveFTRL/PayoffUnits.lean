import AdaptiveFTRL.BestResponse

/-!
# Changing the payoff units of a card game

Appendix H uses a reward of one half plus the payoff in game units
divided by its range. More generally, a common additive constant cancels
from both deviation gains, and the range multiplies their sum.
-/

namespace AdaptiveFTRL.GameTree

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H : ℕ}
variable (g : GameTree N X D H) (a R : ℝ)

def original (u : D false → ℝ) (v : D true → ℝ) :=
  ∑ y, g.leafLaw u v y * (R * (g.reward y - a))

def gapInUnits (u : D false → ℝ) (v : D true → ℝ) :=
  sSup ((fun x ↦ g.original a R x v) '' g.U false) -
    sInf (g.original a R u '' g.U true)

variable {u : D false → ℝ} {v : D true → ℝ}

lemma original_eq (hu : u ∈ g.U false) (hv : v ∈ g.U true) :
    g.original a R u v = R * (g.payoff u v - a) := by
  have c : ∑ y, g.leafLaw u v y * a = a := by rw [← sum_mul,(g.law hu hv).1,one_mul]
  calc
    _ = R * (∑ y, g.leafLaw u v y * g.reward y - ∑ y, g.leafLaw u v y * a) := by
      rw [← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun y _ ↦ by ring
    _ = _ := by rw [c]; rfl

theorem gap_scaling (hr : 0 < R) (hu : u ∈ g.U false) (hv : v ∈ g.U true) :
    g.gapInUnits a R u v = R * g.gap u v := by
  obtain ⟨x,y,hx,hy,rx,ry,eq⟩ := g.pure_responses u v
  have high : IsGreatest ((fun b ↦ g.original a R b v) '' g.U false)
      (g.original a R x v) := by
    refine ⟨⟨x,hx.1,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change g.original a R z v ≤ g.original a R x v
    rw [g.original_eq _ _ hz hv,g.original_eq _ _ hx.1 hv]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (rx hz) a) hr.le
  have low : IsLeast (g.original a R u '' g.U true) (g.original a R u y) := by
    refine ⟨⟨y,hy.1,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [g.original_eq _ _ hu hy.1,g.original_eq _ _ hu hz]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (ry hz) a) hr.le
  rw [gapInUnits,high.csSup_eq,low.csInf_eq,g.original_eq _ _ hx.1 hv,
    g.original_eq _ _ hu hy.1,eq]
  ring

theorem card_games (hu : u ∈ g.U false) (hv : v ∈ g.U true) :
    g.gapInUnits (1/2) 4 u v = 4 * g.gap u v ∧
    g.gapInUnits (1/2) 26 u v = 26 * g.gap u v ∧
    g.gapInUnits (1/2) 2 u v = 2 * g.gap u v :=
  ⟨g.gap_scaling _ _ (by norm_num) hu hv, g.gap_scaling _ _ (by norm_num) hu hv,
    g.gap_scaling _ _ (by norm_num) hu hv⟩

end
end AdaptiveFTRL.GameTree
