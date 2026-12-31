import AdaptiveFTRL.LinearOracle

/-!
# Independent roots and cached certificates

After an update, a root with unchanged coefficients and plan has exactly the
same certificate as before. This does not require a common rule for breaking
ties in the linear minimization.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {X D : Type} (f : Forest X D)

def root (x : X) : X :=
  match _h : f.parent x with
  | none => x
  | some i => root (f.own i)
termination_by f.depth x
decreasing_by exact f.earlier _ _ _h

def component (i : D) := f.root (f.own i)

lemma parent_component {x : X} {i : D} (e : f.parent x = some i) :
    f.root x = f.component i := by
  rw [root]
  split <;> simp_all [component]

lemma is_root (x : X) : f.parent (f.root x) = none := by
  apply (measure f.depth).wf.induction x
  intro y ih
  cases e : f.parent y
  · rw [root]
    split <;> simp_all
  · rw [f.parent_component e]
    exact ih _ (f.earlier _ _ e)

def mix (x : X) (u v : D → ℝ) (e : D) := if f.component e = x then u e else v e

lemma incoming_mix (x y : X) (u v : D → ℝ) :
    f.incoming 1 (f.mix x u v) y =
      if f.root y = x then f.incoming 1 u y else f.incoming 1 v y := by
  unfold incoming
  cases e : f.parent y
  · simp
  · rw [f.parent_component e]; rfl

variable [Fintype D] {u v : D → ℝ}

theorem mix_feasible (x : X) (hu : u ∈ f.plans) (hv : v ∈ f.plans) :
    f.mix x u v ∈ f.plans := by
  refine ⟨fun i ↦ ?_, fun y ↦ ?_⟩
  · unfold mix
    split
    · exact hu.1 _
    · exact hv.1 _
  rw [f.incoming_mix]
  split
  next e =>
    refine (sum_congr rfl fun i hi ↦ ?_).trans (hu.2 y)
    simp [mix,component,(f.menu_mem i y).mp hi,e]
  next e =>
    refine (sum_congr rfl fun i hi ↦ ?_).trans (hv.2 y)
    simp [mix,component,(f.menu_mem i y).mp hi,e]

def block (x : X) := univ.filter fun i ↦ f.component i = x

def cost (x : X) (g q : D → ℝ) := ∑ i ∈ f.block x, q i * g i

lemma change (x : X) (g u v : D → ℝ) :
    (∑ e, f.mix x u v e * g e) - ∑ e, v e * g e = f.cost x g u - f.cost x g v := by
  unfold cost block
  rw [← sum_sub_distrib,← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases e : f.component i = x <;> simp [mix,e]

variable [Fintype X]

lemma cost_total (g q : D → ℝ) :
    ∑ x ∈ f.roots, f.cost x g q = ∑ i, q i * g i :=
  sum_fiberwise_of_maps_to (g := f.component) (fun i _ ↦ by simp [roots,component,f.is_root]) _

theorem greedy_component (x : X) (g : D → ℝ) (hu : u ∈ f.plans) :
    f.cost x g (f.greedy g) ≤ f.cost x g u := by
  apply sub_nonneg.mp
  rw [← f.change]
  exact sub_nonneg.mpr (f.greedy_optimal g (f.mix_feasible x hu (f.greedy_plan g)))

def componentGap (x : X) (g q : D → ℝ) :=
  f.cost x g q - f.cost x g (f.greedy g)

theorem certificate_sum (m : Model D) (q : D → ℝ) :
    f.certificate m q = ∑ x ∈ f.roots, f.componentGap x (m.grad q) q := by
  unfold certificate componentGap
  rw [sum_sub_distrib,f.cost_total,f.cost_total,f.greedy_cost]

theorem cached (x : X) {g g' : D → ℝ}
    (same : ∀ i ∈ f.block x, g i = g' i) (unchanged : ∀ i ∈ f.block x, u i = v i) :
    f.componentGap x g u = f.componentGap x g' v := by
  have eq (w : D → ℝ) : f.cost x g w = f.cost x g' w :=
    sum_congr rfl fun i hi ↦ by rw [same i hi]
  have p : f.cost x g u = f.cost x g' v :=
    sum_congr rfl fun i hi ↦ by rw [same i hi,unchanged i hi]
  have a := f.greedy_component x g (f.greedy_plan g')
  have b := f.greedy_component x g' (f.greedy_plan g)
  rw [eq,eq] at a
  rw [componentGap,componentGap,p,eq,le_antisymm a b]

end
end AdaptiveFTRL.Solver.Forest
