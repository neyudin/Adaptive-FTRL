import AdaptiveFTRL.Balanced
import AdaptiveFTRL.LinearOracle
import AdaptiveFTRL.Dilated

/-!
# What the solver certificate implies for the Shannon baseline

The reported implementation evaluates the gradient at a shifted mass.
The following bound separates the effect of this shift from the stopping
tolerance. It compares objective values, with no assumption that the two
optimizers make the same moves.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset Real
noncomputable section
set_option autoImplicit false

variable {X D : Type} [Fintype D] {f : Forest X D}

lemma plan_le_one {q : D → ℝ} (hq : q ∈ f.plans) (e : D) : q e ≤ 1 := by
  apply f.forward_induction (fun i ↦ q i ≤ 1) _ e
  intro i ih
  refine (Dilated.incoming_bound hq i).trans ?_
  unfold incoming
  cases he : f.parent (f.own i)
  · exact le_rfl
  · exact ih _ he

private lemma shift_interval {x c : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) (hc : 0 < c) :
    (x+c)*log (x+c) - x*log x ∈ Set.Icc (c*log c) (c*(1 + log (1+c))) := by
  have hl := log_le_log hc (show c ≤ x+c by linarith [h.1])
  have hh := log_le_log (hc.trans_le (show c ≤ x+c by linarith [h.1]))
    (show x+c ≤ 1+c by linarith [h.2])
  have p : x*(log (x+c)-log x) ∈ Set.Icc (0:ℝ) c := by
    rcases h.1.eq_or_lt with he|hp
    · simp [← he, hc.le]
    refine ⟨mul_nonneg hp.le (sub_nonneg.mpr (log_le_log hp (by linarith))),?_⟩
    have hk := log_le_sub_one_of_pos (div_pos (add_pos hp hc) hp)
    rw [log_div (add_pos hp hc).ne' hp.ne'] at hk
    have hu := mul_le_mul_of_nonneg_left hk hp.le
    rw [mul_sub x (_ / _), mul_div_cancel₀ _ hp.ne'] at hu
    linarith
  exact ⟨by linarith [p.1,mul_le_mul_of_nonneg_left hl hc.le],
    by linarith [p.2,mul_le_mul_of_nonneg_left hh hc.le]⟩

variable [Fintype X] (f) (L : D → ℝ) (η c : ℝ)

def balancedModel : Model D where
  c := c
  lin i := L i + f.balancedReach (f.own i) / η * log (f.balancedReach (f.own i))
  wt i := f.balancedReach (f.own i) / η

def shannon (q : D → ℝ) :=
  ∑ i, (L i * q i + (f.balancedReach (f.own i) * q i) *
    log (f.balancedReach (f.own i) * q i) / η)

lemma exact_shannon (q : D → ℝ) :
    (f.balancedModel L η 0).val q = f.shannon L η q := by
  apply sum_congr rfl
  intro i _
  simp only [balancedModel,add_zero]
  by_cases hz : q i = 0
  · simp [hz]
  rw [log_mul (f.reach_bounds _).1.ne' hz]
  ring

lemma shifted_gradient (q : D → ℝ) (i : D) :
    (f.balancedModel L η c).grad q i =
      L i + f.balancedReach (f.own i) / η * (log (f.balancedReach (f.own i)) + 1) +
        f.balancedReach (f.own i) / η * log (q i + c) := by
  simp only [Model.grad,balancedModel]
  ring

variable {f η c} {q : D → ℝ}

theorem shannon_shift (he : 0 < η) (hc : 0 < c) (hq : q ∈ f.plans) :
    let w := ∑ i, f.balancedReach (f.own i) / η
    (f.balancedModel L η c).val q - f.shannon L η q ∈
      Set.Icc (w * (c * log c)) (w * (c * (1 + log (1+c)))) := by
  intro w
  rw [← f.exact_shannon]
  simp only [Model.val,balancedModel,add_zero,← sum_sub_distrib,add_sub_add_left_eq_sub,
    ← mul_sub,Set.mem_Icc,w,sum_mul]
  have hi (i : D) := shift_interval ⟨hq.1 i, plan_le_one hq i⟩ hc
  have hn (i : D) := (div_pos (f.reach_bounds (f.own i)).1 he).le
  exact ⟨sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hi i).1 (hn i),
    sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hi i).2 (hn i)⟩

/-- Real-arithmetic error allowance relative to the unshifted objective. -/
theorem shannon_error (he : 0 < η) (hc : 0 < c) (hq : q ∈ f.plans)
    {u : D → ℝ} (hu : u ∈ f.plans) :
    f.shannon L η q - f.shannon L η u ≤ f.certificate (f.balancedModel L η c) q +
      (∑ i, f.balancedReach (f.own i) / η) * (c * (1 + log ((1+c)/c))) := by
  have hs := f.suboptimality (m := f.balancedModel L η c) hc
    (fun i ↦ (div_pos (f.reach_bounds _).1 he).le) hq hu
  rw [log_div (by positivity) hc.ne']
  linarith only [hs,(shannon_shift L he hc hq).1,(shannon_shift L he hc hu).2]

end
end AdaptiveFTRL.Solver.Forest
