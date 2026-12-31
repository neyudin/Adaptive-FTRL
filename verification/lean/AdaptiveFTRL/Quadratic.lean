import AdaptiveFTRL.Entropy

/-!
# The quadratic model on a single menu

The incoming change may have either sign. The constant term in the minimum value
is the cost at zero incoming change. In general the optimizer redistributes mass
even for this input, so the constant need not vanish.
-/

namespace AdaptiveFTRL.Solver

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {D : Type} {s : Finset D} {g h d u l : D → ℝ} {m p : ℝ}

def quad (s : Finset D) (g h d : D → ℝ) := ∑ i ∈ s, (g i * d i + h i * d i ^ 2 / 2)

def marginal (g h d : D → ℝ) (i : D) := g i + h i * d i

def constrained (s : Finset D) (l : D → ℝ) (m : ℝ) :=
  {u : D → ℝ | (∑ i ∈ s, u i) = m ∧ ∀ i ∈ s, l i ≤ u i}

structure Optimal (s : Finset D) (g h l : D → ℝ) (m p : ℝ) (d : D → ℝ) : Prop where
  feasible : d ∈ constrained s l m
  above : ∀ i ∈ s, p ≤ marginal g h d i
  tight : ∀ i ∈ s, l i < d i → marginal g h d i = p

lemma quad_diff (s : Finset D) (g h d u : D → ℝ) (p : ℝ) :
    quad s g h u - quad s g h d =
    p * ((∑ i ∈ s, u i) - ∑ i ∈ s, d i) +
    ∑ i ∈ s, ((marginal g h d i - p) * (u i - d i) + h i * (u i - d i)^2 / 2) := by
  unfold quad
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold marginal
  ring

theorem Optimal.minimum (a : Optimal s g h l m p d) (hh : ∀ i ∈ s, 0 ≤ h i) :
    IsMinOn (quad s g h) (constrained s l m) d := by
  intro u hu
  change quad s g h d ≤ quad s g h u
  apply sub_nonneg.mp
  rw [quad_diff _ _ _ _ _ p,hu.1,a.feasible.1,sub_self,mul_zero,zero_add]
  apply sum_nonneg
  intro i hi
  apply add_nonneg _ (div_nonneg (mul_nonneg (hh i hi) (sq_nonneg _)) (by norm_num))
  rcases (a.feasible.2 i hi).eq_or_lt with e|e
  · exact mul_nonneg (sub_nonneg.mpr (a.above _ hi)) (sub_nonneg.mpr (e.symm.le.trans (hu.2 i hi)))
  · rw [a.tight _ hi e, sub_self,zero_mul]

def invSum (s : Finset D) (h : D → ℝ) := ∑ i ∈ s, 1 / h i

def slope (s : Finset D) (g h : D → ℝ) := (∑ i ∈ s, g i / h i) / invSum s h

def curvature (s : Finset D) (h : D → ℝ) := 1 / invSum s h

def price (s : Finset D) (g h : D → ℝ) (m : ℝ) := slope s g h + curvature s h * m

def splitMass (g h : D → ℝ) (p : ℝ) (i : D) := (p - g i) / h i

lemma invSum_pos (ne : s.Nonempty) (hp : ∀ i ∈ s, 0 < h i) : 0 < invSum s h :=
  sum_pos (fun i hi ↦ one_div_pos.mpr (hp i hi)) ne

lemma split_sum (s : Finset D) (g h : D → ℝ) (p : ℝ) :
    ∑ i ∈ s, splitMass g h p i = p*invSum s h - ∑ i ∈ s, g i / h i := by
  unfold invSum splitMass
  simp_rw [sub_div,sum_sub_distrib,mul_sum,mul_one_div]

lemma price_sum (g : D → ℝ) (ne : s.Nonempty) (hp : ∀ i ∈ s, 0 < h i) (m : ℝ) :
    ∑ i ∈ s, splitMass g h (price s g h m) i = m := by
  have := invSum_pos ne hp
  rw [split_sum]
  unfold price slope curvature
  field_simp
  ring

lemma price_iff (ne : s.Nonempty) (hp : ∀ i ∈ s, 0 < h i) :
    (∑ i ∈ s, splitMass g h p i) ≤ m ↔ p ≤ price s g h m := by
  nth_rw 1 [← price_sum g ne hp m]
  rw [split_sum,split_sum,sub_le_sub_iff_right,mul_le_mul_iff_left₀ (invSum_pos ne hp)]

lemma split_marginal {i : D} (hi : 0 < h i) (g : D → ℝ) (p : ℝ) :
    marginal g h (splitMass g h p) i = p := by
  rw [marginal,splitMass,mul_div_cancel₀ _ hi.ne',add_sub_cancel]

theorem schur (g : D → ℝ) (ne : s.Nonempty) (hp : ∀ i ∈ s, 0 < h i) (m : ℝ) :
    let x := fun y ↦ splitMass g h (price s g h y)
    (∑ i ∈ s, x m i) = m ∧
    IsMinOn (quad s g h) {v | (∑ i ∈ s, v i) = m} (x m) ∧
    quad s g h (x m) = quad s g h (x 0) + slope s g h * m + curvature s h * m^2/2 := by
  intro x
  have tot (y) : ∑ i ∈ s, x y i = y := price_sum g ne hp y
  have eq (a b : ℝ) :
      quad s g h (x a) - quad s g h (x b) =
        price s g h b * (a-b) + ∑ i ∈ s, h i * (x a i - x b i)^2/2 := by
    rw [quad_diff _ _ _ _ _ (price s g h b),tot,tot]
    congr 1
    exact sum_congr rfl fun i hi ↦ by simp [x, split_marginal (hp i hi)]
  refine ⟨tot m, ?_, ?_⟩
  · intro u hu
    have hu' : ∑ i ∈ s, u i = m := hu
    change quad s g h (x m) ≤ quad s g h u
    apply sub_nonneg.mp
    rw [quad_diff _ _ _ _ _ (price s g h m),tot,hu',sub_self,mul_zero,zero_add]
    apply sum_nonneg
    intro i hi
    rw [show marginal g h (x m) i = price s g h m from split_marginal (hp i hi) _ _,
      sub_self,zero_mul,zero_add]
    exact div_nonneg (mul_nonneg (hp i hi).le (sq_nonneg _)) (by norm_num)
  · have a := eq m 0
    have b := eq 0 m
    simp_rw [sub_sq_comm (x 0 _) (x m _)] at b
    unfold price at a b
    linarith only [a,b]

end
end AdaptiveFTRL.Solver
