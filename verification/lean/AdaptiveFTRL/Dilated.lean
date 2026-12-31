import AdaptiveFTRL.MenuForest

/-!
# The dilated relative entropy objective in Appendix E

A backward pass computes the minimum continuation cost per unit of
incoming mass. A forward pass constructs its realization plan. Reference
probabilities and local inverse rates may vary with the menu. In particular,
the uniform reference and descendant-dependent rates of Adaptive FTRL fit
the same recursion at each episode.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X D : Type} [Fintype X] [Fintype D] {f : Forest X D}

structure Dilated (f : Forest X D) where
  cost : D → ℝ
  inv : X → ℝ
  ref : D → ℝ
  rate_pos : ∀ x, 0 < inv x
  ref_pos : ∀ e, 0 < ref e
  ref_sum : ∀ x, ∑ e ∈ f.menu x, ref e = 1

namespace Dilated

variable (d : Dilated f)

/-- A zero coordinate contributes zero, even when its incoming mass is zero. -/
def term (q : D → ℝ) (e : D) :=
  q e * (d.cost e + d.inv (f.own e) *
    (log (q e / f.incoming 1 q (f.own e)) - log (d.ref e)))

def objective (q : D → ℝ) := ∑ e, d.term q e

def weight (v : X → ℝ) (e : D) :=
  d.ref e * exp (-(d.cost e + f.below v e) / d.inv (f.own e))

def partition (v : X → ℝ) (x : X) := ∑ e ∈ f.menu x, d.weight v e

def stage (x : X) (v : X → ℝ) := -d.inv x * log (d.partition v x)

def value := f.post 0 d.stage

def policy (e : D) := d.weight d.value e / d.partition d.value (f.own e)

def plan := f.forward 1 (fun e m ↦ m * d.policy e)

theorem value_eq (x : X) :
    d.value x = -d.inv x * log (d.partition d.value x) := by
  apply f.post_eq 0 (op := d.stage) _ x
  intro y a b ha
  have eq : d.partition a y = d.partition b y := by
    apply sum_congr rfl
    intro e he
    have heq : f.below a e = f.below b e := sum_congr rfl (ha e he)
    rw [weight, weight, heq]
  rw [stage, stage, eq]

lemma weight_pos (v : X → ℝ) (e : D) : 0 < d.weight v e :=
  mul_pos (d.ref_pos _) (exp_pos _)

lemma partition_pos (v : X → ℝ) (x : X) : 0 < d.partition v x :=
  sum_pos (fun e _ ↦ d.weight_pos v e) (f.live x)

lemma policy_pos (e : D) : 0 < d.policy e :=
  div_pos (d.weight_pos _ _) (d.partition_pos _ _)

lemma policy_sum (x : X) : ∑ e ∈ f.menu x, d.policy e = 1 := by
  calc
    _ = ∑ e ∈ f.menu x, d.weight d.value e / d.partition d.value x :=
      sum_congr rfl fun e he ↦ by rw [policy, (f.menu_mem _ _).mp he]
    _ = 1 := by rw [← sum_div]; exact div_self (d.partition_pos _ _).ne'

lemma plan_eq (e : D) : d.plan e = f.incoming 1 d.plan (f.own e) * d.policy e :=
  f.forward_eq _ _ e

lemma plan_pos (e : D) : 0 < d.plan e := by
  apply f.forward_induction (fun i ↦ 0 < d.plan i) _ e
  intro i ih
  rw [d.plan_eq i]
  refine mul_pos ?_ (d.policy_pos i)
  unfold incoming
  cases h : f.parent (f.own i)
  · exact one_pos
  · exact ih _ h

lemma feasible : d.plan ∈ f.plans := by
  refine ⟨fun i ↦ (d.plan_pos i).le, f.forward_flow 1 (fun i m ↦ m * d.policy i) ?_⟩
  intro x m
  rw [← mul_sum, d.policy_sum, mul_one]

lemma marginal (e : D) :
    d.cost e + d.inv (f.own e) * (log (d.policy e) - log (d.ref e)) =
      f.adjoint d.value e := by
  have h := d.rate_pos (f.own e)
  rw [policy, log_div (d.weight_pos _ _).ne' (d.partition_pos _ _).ne', weight,
    log_mul (d.ref_pos e).ne' (exp_pos _).ne', log_exp, adjoint, d.value_eq]
  field_simp
  ring

def target (q : D → ℝ) (e : D) := f.incoming 1 q (f.own e) * d.policy e

def remainder (q : D → ℝ) (e : D) :=
  d.term q e - q e * f.adjoint d.value e - d.inv (f.own e) * (q e - d.target q e)

variable {q : D → ℝ}

omit [Fintype X] in
lemma incoming_bound (hq : q ∈ f.plans) (e : D) : q e ≤ f.incoming 1 q (f.own e) := by
  rw [← hq.2 (f.own e)]
  exact single_le_sum (fun i _ ↦ hq.1 i) (f.own_mem e)

lemma remainder_formula (hq : q ∈ f.plans) (e : D) :
    d.remainder q e = d.inv (f.own e) *
      (q e * (log (q e) - log (d.target q e)) - q e + d.target q e) := by
  rcases (hq.1 e).eq_or_lt with he|he
  · simp only [remainder, term, ← he]
    ring
  have hm := he.trans_le (incoming_bound hq e)
  rw [remainder, term, ← d.marginal, target, log_div he.ne' hm.ne',
    log_mul hm.ne' (d.policy_pos _).ne']
  ring

lemma positive_remainder (hq : q ∈ f.plans) (e : D) (hne : q e ≠ d.target q e) :
    0 < d.remainder q e := by
  rw [d.remainder_formula hq e]
  refine mul_pos (d.rate_pos _) ?_
  rcases (hq.1 e).eq_or_lt with he|he
  · have ht : 0 < d.target q e :=
      lt_of_le_of_ne (mul_nonneg (f.incoming_nn one_pos.le hq.1 _) (d.policy_pos e).le)
        (he.trans_ne hne)
    simp [← he,ht]
  have hm : 0 < d.target q e :=
    mul_pos (he.trans_le (incoming_bound hq e)) (d.policy_pos e)
  have h := log_lt_sub_one_of_pos (div_pos hm he) (mt (div_eq_one_iff_eq he.ne').mp hne.symm)
  rw [log_div hm.ne' he.ne'] at h
  have p := mul_lt_mul_of_pos_left h he
  rw [mul_sub (q e) (_ / _), mul_div_cancel₀ _ he.ne'] at p
  linarith

lemma remainder_nn (hq : q ∈ f.plans) (e : D) : 0 ≤ d.remainder q e := by
  by_cases he : q e = d.target q e
  · rw [d.remainder_formula hq e, he]
    simp
  · exact (d.positive_remainder hq e he).le

lemma correction (hq : q ∈ f.plans) :
    ∑ e, d.inv (f.own e) * (q e - d.target q e) = 0 := by
  rw [← sum_fiberwise univ f.own]
  apply sum_eq_zero
  intro x _
  calc
    _ = ∑ e ∈ f.menu x, d.inv x * (q e - f.incoming 1 q x * d.policy e) := by
      exact sum_congr rfl fun e he ↦ by rw [target, (mem_filter.mp he).2]
    _ = 0 := by rw [← mul_sum, sum_sub_distrib, ← mul_sum, hq.2 x, d.policy_sum]; ring

theorem decomposition (hq : q ∈ f.plans) :
    d.objective q - ∑ x ∈ f.roots, d.value x = ∑ e, d.remainder q e := by
  simp only [remainder, sum_sub_distrib, f.balance hq.2, d.correction hq, one_mul, sub_zero]
  rfl

theorem attains : d.objective d.plan = ∑ x ∈ f.roots, d.value x := by
  apply sub_eq_zero.mp
  rw [d.decomposition d.feasible]
  apply sum_eq_zero
  intro e _
  have same : d.plan e = d.target d.plan e := d.plan_eq e
  rw [d.remainder_formula d.feasible e,same]
  simp

theorem optimum : IsMinOn d.objective f.plans d.plan := by
  intro q hq
  change d.objective d.plan ≤ d.objective q
  rw [d.attains, ← sub_nonneg, d.decomposition hq]
  exact sum_nonneg fun e _ ↦ d.remainder_nn hq e

theorem unique (hq : q ∈ f.plans) (opt : IsMinOn d.objective f.plans q) : q = d.plan := by
  have h : ∑ e, d.remainder q e = 0 := by
    rw [← d.decomposition hq, ← d.attains]
    exact sub_eq_zero.mpr (le_antisymm (opt d.feasible) (d.optimum hq))
  have hz := (sum_eq_zero_iff_of_nonneg (fun e _ ↦ d.remainder_nn hq e)).mp h
  funext e
  apply f.forward_induction (fun i ↦ q i = d.plan i) _ e
  intro i ih
  have hi : q i = d.target q i := by
    by_contra hm
    exact (d.positive_remainder hq i hm).ne' (hz i (mem_univ i))
  rw [hi, target, d.plan_eq i]
  unfold incoming
  cases he : f.parent (f.own i)
  · rfl
  · exact congrArg (· * d.policy i) (ih _ he)

end Dilated
end
end AdaptiveFTRL.Solver.Forest
