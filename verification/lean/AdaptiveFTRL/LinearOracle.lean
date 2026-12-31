import AdaptiveFTRL.MenuForest

/-!
# A pure linear minimizer and the Frank–Wolfe certificate

The backward pass adds every child value. The forward pass routes the entire
incoming mass through a minimizing action of each menu. This constructs an
optimizer, including at menus whose incoming mass is zero.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {X D : Type} [Fintype X] [Fintype D] (f : Forest X D) (g : D → ℝ)

def valueStep (x : X) (v : X → ℝ) :=
  (f.menu x).inf' (f.live x) (fun e ↦ g e + f.below v e)

def cheapestValue := f.post 0 (f.valueStep g)

lemma value_eq (x : X) : f.cheapestValue g x = f.valueStep g x (f.cheapestValue g) := by
  apply f.post_eq
  intro y a b same
  apply inf'_congr _ rfl
  intro i hi
  exact congrArg (g i + ·) (sum_congr rfl (same i hi))

lemma lower (i : D) : f.adjoint (f.cheapestValue g) i ≤ g i := by
  rw [adjoint,sub_le_iff_le_add,f.value_eq g (f.own i)]
  exact inf'_le _ (f.own_mem i)

lemma choose_exists (x : X) :
    ∃ e ∈ f.menu x, f.cheapestValue g x = g e + f.below (f.cheapestValue g) e := by
  rw [f.value_eq g x]
  exact exists_mem_eq_inf' (f.live x) _

def chosen (x : X) := (f.choose_exists g x).choose

lemma chosen_mem (x : X) : f.chosen g x ∈ f.menu x := (f.choose_exists g x).choose_spec.1

lemma chosen_eq (x : X) : f.adjoint (f.cheapestValue g) (f.chosen g x) = g (f.chosen g x) := by
  rw [adjoint,(f.menu_mem _ _).mp (f.chosen_mem g x)]
  exact sub_eq_of_eq_add ((f.choose_exists g x).choose_spec.2)

def greedy := f.forward 1 (fun i m ↦ if i = f.chosen g (f.own i) then m else 0)

lemma greedy_eq (e : D) :
    f.greedy g e =
      if e = f.chosen g (f.own e) then f.incoming 1 (f.greedy g) (f.own e) else 0 :=
  f.forward_eq _ _ e

lemma pure_choice (e : D) : f.greedy g e = 0 ∨ f.greedy g e = 1 := by
  apply f.forward_induction (fun i ↦ f.greedy g i = 0 ∨ f.greedy g i = 1) _ e
  intro i ih
  rw [f.greedy_eq g i]
  split
  · unfold incoming
    cases h : f.parent (f.own i)
    · exact .inr rfl
    · exact ih _ h
  · exact .inl rfl

theorem greedy_plan : f.greedy g ∈ f.plans := by
  refine ⟨fun i ↦ ?_, f.forward_flow 1 _ ?_⟩
  · rcases f.pure_choice g i with h|h <;> simp [h]
  intro x m
  rw [sum_eq_single_of_mem (f.chosen g x) (f.chosen_mem g x)]
  · simp [(f.menu_mem _ _).mp (f.chosen_mem g x)]
  · intro i hi no
    simp [(f.menu_mem _ _).mp hi,no]

def linearMinimum := ∑ x ∈ f.roots, f.cheapestValue g x

lemma greedy_lower {u : D → ℝ} (hu : u ∈ f.plans) :
    f.linearMinimum g ≤ ∑ e, u e * g e := by
  have e : ∑ e, u e * f.adjoint (f.cheapestValue g) e = f.linearMinimum g :=
    (f.balance hu.2 _).trans (one_mul _)
  exact e.ge.trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (f.lower g i) (hu.1 i))

lemma greedy_cost : ∑ e, f.greedy g e * g e = f.linearMinimum g := by
  refine Eq.trans ?_ ((f.balance (f.greedy_plan g).2 (f.cheapestValue g)).trans (one_mul _))
  apply sum_congr rfl
  intro i _
  by_cases h : i = f.chosen g (f.own i)
  · have e := f.chosen_eq g (f.own i)
    rw [← h] at e
    rw [e]
  · simp [f.greedy_eq g i,h]

theorem greedy_optimal : IsMinOn (fun u ↦ ∑ e, u e * g e) f.plans (f.greedy g) :=
  fun _ hu ↦ (f.greedy_cost g).le.trans (f.greedy_lower g hu)


variable (m : Model D) (q : D → ℝ)

def certificate := (∑ e, q e * m.grad q e) - f.linearMinimum (m.grad q)

lemma dual_eq (v : D → ℝ) :
    m.dual q v = (∑ e, q e * m.grad q e) - ∑ e, v e * m.grad q e := by
  unfold Model.dual
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma dual_bound {v : D → ℝ} (hv : v ∈ f.plans) :
    m.dual q v ≤ f.certificate m q := by
  rw [dual_eq]
  exact sub_le_sub_left (f.greedy_lower _ hv) _

lemma attains : m.dual q (f.greedy (m.grad q)) = f.certificate m q := by
  rw [dual_eq,f.greedy_cost,certificate]

theorem residual_eq : m.residual f.plans q = f.certificate m q := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_,f.greedy_plan _,f.attains m q⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact f.dual_bound m q hv

variable {m q}

omit [Fintype X] in
lemma domain (hc : 0 < m.c) (hq : q ∈ f.plans) : q ∈ m.domain :=
  fun i ↦ add_pos_of_nonneg_of_pos (hq.1 i) hc

theorem suboptimality (hc : 0 < m.c) (hw : ∀ e, 0 ≤ m.wt e) (hq : q ∈ f.plans)
    {v : D → ℝ} (hv : v ∈ f.plans) : m.val q - m.val v ≤ f.certificate m q :=
  (Model.tangent hw (f.domain hc hq) (f.domain hc hv)).trans (f.dual_bound m q hv)

theorem fw_slope (m : Model D) (q : D → ℝ) :
    m.derivative q (f.greedy (m.grad q) - q) = -f.certificate m q := by
  rw [m.derivative_apply,← f.attains m q,Model.dual,← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

end
end AdaptiveFTRL.Solver.Forest
