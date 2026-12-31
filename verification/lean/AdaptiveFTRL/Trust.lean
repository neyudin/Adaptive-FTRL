import AdaptiveFTRL.Waterfill
import AdaptiveFTRL.MenuForest

/-!
# Trust bounds for a forward step

A positive-curvature action has a relative cap on the mass it can lose. The
function giving this cap is subadditive. The same cap applied to all actions
therefore gives feasible local problems, including menus with zero incoming
mass. When a flat action may lose its entire mass, the corresponding condition
on the children is stated explicitly.
-/

namespace AdaptiveFTRL.Solver

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

def fraction := 1 - exp (-1)
def trust (c q : ℝ) := min q (fraction * (q+c))

lemma fraction_mem : 0 < fraction ∧ fraction < 1 := by
  have h : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  unfold fraction
  exact ⟨sub_pos.mpr h,sub_lt_self _ (exp_pos _)⟩

variable {q c d x y : ℝ}

lemma trust_bounds (hc : 0 ≤ c) (hq : 0 ≤ q) :
    0 ≤ trust c q ∧ trust c q ≤ q ∧ fraction*q ≤ trust c q := by
  have h := fraction_mem
  refine ⟨le_min hq (mul_nonneg h.1.le (add_nonneg hq hc)),min_le_left _ _,?_⟩
  exact le_min (mul_le_of_le_one_left hq h.2.le)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc) h.1.le)

lemma trust_shrink (h : -trust c q ≤ d) :
    0 ≤ q+d ∧ (q+c)/exp 1 ≤ q+d+c := by
  have a := neg_le_neg (min_le_left q (fraction*(q+c)))
  have b := neg_le_neg (min_le_right q (fraction*(q+c)))
  change -min q (fraction*(q+c)) ≤ d at h
  rw [div_eq_mul_inv,← exp_neg]
  unfold fraction at *
  constructor <;> linarith

lemma trust_add (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    trust c (x+y) ≤ trust c x + trust c y := by
  unfold trust
  by_cases a : x ≤ fraction*(x+c)
  · rw [min_eq_left a]
    by_cases b : y ≤ fraction*(y+c)
    · rw [min_eq_left b]
      exact min_le_left _ _
    rw [min_eq_right (le_of_not_ge b)]
    exact (min_le_right _ _).trans (by linarith only [mul_le_of_le_one_left hx fraction_mem.2.le])
  · rw [min_eq_right (le_of_not_ge a)]
    have le := (trust_bounds hc hy).2.2
    unfold trust at le
    exact (min_le_right _ _).trans (by linarith only [le])

lemma trust_sum {D : Type} (s : Finset D) (u : D → ℝ) (hc : 0 ≤ c) (hu : ∀ i, 0 ≤ u i) :
    trust c (∑ e ∈ s, u e) ≤ ∑ e ∈ s, trust c (u e) := by
  induction s using Finset.induction_on with
  | empty => simpa using (trust_bounds hc (le_refl 0)).2.1
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (trust_add hc (hu i) (sum_nonneg fun j _ ↦ hu j)).trans
      (add_le_add le_rfl ih)

namespace Forest

variable {X D : Type} [Fintype D] (f : Forest X D) {u h l : D → ℝ}

def Compatible (l : D → ℝ) := ∀ x, ∑ i ∈ f.menu x, l i ≤ f.incoming 0 l x

theorem trust_compatible (hc : 0 ≤ c) (hu : u ∈ f.plans) :
    f.Compatible (fun i ↦ -trust c (u i)) := by
  intro x
  rw [sum_neg_distrib]
  unfold incoming
  cases e : f.parent x
  · exact neg_nonpos.mpr (sum_nonneg fun i _ ↦ (trust_bounds hc (hu.1 i)).1)
  · have p := trust_sum (f.menu x) u hc hu.1
    rw [hu.2 x,incoming,e] at p
    exact neg_le_neg p

def localStep (g h l : D → ℝ) (i : D) (m : ℝ) := water (f.menu (f.own i)) g h l m i

def boundedStep (g h l : D → ℝ) := f.forward 0 (f.localStep g h l)

lemma bounded_eq (g h l : D → ℝ) (i) :
    f.boundedStep g h l i = water (f.menu (f.own i)) g h l
      (f.incoming 0 (f.boundedStep g h l) (f.own i)) i :=
  f.forward_eq _ _ _


lemma respects (g : D → ℝ) (hp : ∀ i, 0 ≤ h i) (compat : f.Compatible l) (i : D) :
    l i ≤ f.boundedStep g h l i := by
  apply f.forward_induction (fun e ↦ l e ≤ f.boundedStep g h l e) _ i
  intro e ih
  rw [f.bounded_eq]
  have hle : f.incoming 0 l (f.own e) ≤ f.incoming 0 (f.boundedStep g h l) (f.own e) := by
    unfold incoming
    cases he : f.parent (f.own e)
    · exact le_rfl
    · exact ih _ he
  exact (waterfill g (f.live _) (fun a _ ↦ hp a) ((compat _).trans hle)).1.2 _ (f.own_mem e)

theorem bounded_flow (g : D → ℝ) (hp : ∀ i, 0 ≤ h i) (compat : f.Compatible l) :
    f.flow 0 (f.boundedStep g h l) := by
  intro x
  have hle : f.incoming 0 l x ≤ f.incoming 0 (f.boundedStep g h l) x := by
    unfold incoming
    cases f.parent x
    · exact le_rfl
    · exact f.respects g hp compat _
  refine (sum_congr rfl fun i hi ↦ ?_).trans
    (waterfill g (f.live x) (fun a _ ↦ hp a) ((compat _).trans hle)).1.1
  rw [f.bounded_eq g h l i,(f.menu_mem i x).mp hi]

theorem feasible_step (g : D → ℝ) (hp : ∀ i, 0 ≤ h i) (hu : u ∈ f.plans)
    (compat : f.Compatible l) (bound : ∀ i, -u i ≤ l i) :
    u + f.boundedStep g h l ∈ f.plans := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · have le := (bound i).trans (f.respects g hp compat i)
    simp only [Pi.add_apply]
    linarith
  · simpa using flow.add f hu.2 (f.bounded_flow g hp compat)

end Forest
end
end AdaptiveFTRL.Solver
