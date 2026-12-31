import AdaptiveFTRL.MenuForest
import AdaptiveFTRL.Quadratic

/-!
# The equality-constrained Newton direction

Each child has the same incoming change as its parent action. Its model contributes
both a marginal cost and a curvature to that action. The Lagrange multiplier in the
usual KKT sign convention is the negative of the marginal value of incoming mass.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {X D : Type} [Fintype X] [Fintype D] (f : Forest X D) (g h : D → ℝ)

abbrev Message (X : Type) := X → ℝ × ℝ

def first (v : Message X) (e : D) := g e + f.below (fun y ↦ (v y).1) e

def second (v : Message X) (e : D) := h e + f.below (fun y ↦ (v y).2) e

def transmit (x : X) (v : Message X) :=
  (slope (f.menu x) (f.first g v) (f.second h v), curvature (f.menu x) (f.second h v))

def backward := f.post (0,0) (f.transmit g h)

def mu := f.first g (f.backward g h)
def chi := f.second h (f.backward g h)
def nu (x : X) := (f.backward g h x).1
def kappa (x : X) := (f.backward g h x).2

lemma transmit_local : f.Local (f.transmit g h) := by
  intro x a b eq
  have q (e) (he : e ∈ f.menu x) : f.second h a e = f.second h b e :=
    congrArg (h e + ·) (sum_congr rfl fun y hy ↦ congrArg Prod.snd (eq e he y hy))
  have v (e) (he : e ∈ f.menu x) : f.first g a e = f.first g b e :=
    congrArg (g e + ·) (sum_congr rfl fun y hy ↦ congrArg Prod.fst (eq e he y hy))
  have p : invSum (f.menu x) (f.second h a) = invSum (f.menu x) (f.second h b) :=
    sum_congr rfl fun e he ↦ by rw [q e he]
  have r : (∑ e ∈ f.menu x, f.first g a e / f.second h a e) =
      ∑ e ∈ f.menu x, f.first g b e / f.second h b e :=
    sum_congr rfl fun e he ↦ by rw [q e he,v e he]
  unfold transmit slope curvature
  rw [p,r]

lemma nu_eq (x) : f.nu g h x = slope (f.menu x) (f.mu g h) (f.chi g h) :=
  congrArg Prod.fst (f.post_eq (0,0) (f.transmit_local g h) x)

lemma kappa_eq (x) : f.kappa g h x = curvature (f.menu x) (f.chi g h) :=
  congrArg Prod.snd (f.post_eq (0,0) (f.transmit_local g h) x)

lemma mu_eq (e) : f.mu g h e = g e + ∑ x ∈ f.children e, f.nu g h x := rfl
lemma chi_eq (e) : f.chi g h e = h e + ∑ x ∈ f.children e, f.kappa g h x := rfl

theorem positive_pass (hp : ∀ e, 0 < h e ∨
    (0 ≤ h e ∧ (f.children e).Nonempty)) (x) :
    0 < f.kappa g h x ∧ ∀ i ∈ f.menu x, 0 < f.chi g h i := by
  apply f.post_induction _ _ x
  intro y ih
  have pos : ∀ i ∈ f.menu y, 0 < f.chi g h i := by
    intro i hi
    rw [f.chi_eq]
    rcases hp i with p|⟨p,ne⟩
    · exact add_pos_of_pos_of_nonneg p (sum_nonneg fun _ hj ↦ (ih i hi _ hj).1.le)
    · exact add_pos_of_nonneg_of_pos p (sum_pos (fun _ hj ↦ (ih i hi _ hj).1) ne)
  refine ⟨?_,pos⟩
  rw [f.kappa_eq,curvature]
  exact one_div_pos.mpr (invSum_pos (f.live y) pos)

def send (i : D) (u : ℝ) :=
  splitMass (f.mu g h) (f.chi g h) (price (f.menu (f.own i)) (f.mu g h) (f.chi g h) u) i

def direction := f.forward 0 (f.send g h)

def dualPrice (x : X) :=
  f.nu g h x + f.kappa g h x * f.incoming 0 (f.direction g h) x

lemma direction_eq (i : D) :
    f.direction g h i = (f.dualPrice g h (f.own i) - f.mu g h i) / f.chi g h i := by
  rw [direction,f.forward_eq,dualPrice,f.nu_eq,f.kappa_eq]
  rfl

lemma direction_flow (hp : ∀ e, 0 < f.chi g h e) :
    f.flow 0 (f.direction g h) := by
  apply f.forward_flow
  intro x u
  refine (sum_congr rfl fun i hi ↦ ?_).trans (price_sum (f.mu g h) (f.live x) (fun i _ ↦ hp i) u)
  unfold send
  rw [(f.menu_mem i x).mp hi]

lemma adjoint_price (i : D) :
    f.adjoint (f.dualPrice g h) i =
      f.dualPrice g h (f.own i) - (f.mu g h i - g i) -
      (f.chi g h i - h i) * f.direction g h i := by
  rw [f.mu_eq,f.chi_eq,adjoint,below,add_sub_cancel_left,add_sub_cancel_left,
    sum_mul,sub_sub,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun y hy ↦ by
    rw [dualPrice,incoming,(f.child_mem _ _).mp hy]
    rfl


theorem stationary (hp : ∀ e, 0 < f.chi g h e) (i : D) :
    g i + h i * f.direction g h i = f.adjoint (f.dualPrice g h) i := by
  rw [f.adjoint_price]
  have eq := congrArg (f.chi g h i * ·) (f.direction_eq g h i)
  rw [mul_div_cancel₀ _ (hp i).ne'] at eq
  linarith only [eq]

theorem kkt (hp : ∀ e, 0 < f.chi g h e) :
    let d := f.direction g h
    let v := fun x ↦ -f.dualPrice g h x
    (∀ i, h i * d i + f.adjoint v i = -g i) ∧ ∀ x, f.matrix d x = 0 := by
  intro d v
  constructor
  · intro i
    have eq : f.adjoint v i = -f.adjoint (f.dualPrice g h) i := by
      simp only [adjoint,v,below,sum_neg_distrib]
      ring
    rw [eq,← f.stationary g h hp i]
    unfold d
    ring
  · intro x
    simpa using (f.flow_iff _ _).mp (f.direction_flow g h hp) x

theorem quadratic_remainder (hp : ∀ e, 0 < f.chi g h e) {u : D → ℝ} (hu : f.flow 0 u) :
    let d := f.direction g h
    quad univ g h u - quad univ g h d = ∑ i, h i * (u i - d i)^2 / 2 := by
  intro d
  have hq := f.balance (f.direction_flow g h hp) (f.dualPrice g h)
  have hr := f.balance hu (f.dualPrice g h)
  have linear : (∑ i, marginal g h d i * (u i-d i)) = 0 := by
    have p : ∀ i, marginal g h d i * (u i-d i) = u i * f.adjoint (f.dualPrice g h) i -
        f.direction g h i * f.adjoint (f.dualPrice g h) i := by
      intro i
      rw [marginal,show d = f.direction g h from rfl,f.stationary g h hp i]
      ring
    simp_rw [p,sum_sub_distrib,hq,hr,sub_self]
  rw [quad_diff _ _ _ _ _ 0]
  simp only [zero_mul,zero_add,sub_zero,sum_add_distrib,linear]

theorem newton_minimum (hh : ∀ i, 0 ≤ h i) (hp : ∀ e, 0 < f.chi g h e) :
    IsMinOn (quad univ g h) {u | f.flow 0 u} (f.direction g h) := by
  intro u hu
  change quad univ g h (f.direction g h) ≤ quad univ g h u
  exact sub_nonneg.mp ((f.quadratic_remainder g h hp hu).symm ▸
    sum_nonneg fun i _ ↦ div_nonneg (mul_nonneg (hh i) (sq_nonneg _)) (by norm_num))

theorem newton_slope (hp : ∀ e, 0 < f.chi g h e) :
    ∑ e, g e * f.direction g h e = -∑ e, h e * (f.direction g h e)^2 := by
  have b := f.balance (f.direction_flow g h hp) (f.dualPrice g h)
  rw [zero_mul] at b
  rw [eq_neg_iff_add_eq_zero,← sum_add_distrib,← b]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← f.stationary g h hp i]
  ring

theorem model_kkt (m : Model D) (q : D → ℝ) (hp : ∀ e, 0 < f.chi (m.grad q) (m.diag q) e) :
    let d := f.direction (m.grad q) (m.diag q)
    let v := fun x ↦ -f.dualPrice (m.grad q) (m.diag q) x
    (∀ i, m.hessian q d i + f.adjoint v i = -m.grad q i) ∧ ∀ x, f.matrix d x = 0 := by
  simpa only [m.hessian_apply] using f.kkt _ _ hp

end
end AdaptiveFTRL.Solver.Forest
