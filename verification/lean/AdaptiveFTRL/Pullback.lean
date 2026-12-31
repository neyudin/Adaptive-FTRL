import AdaptiveFTRL.Proximal

/-!
# Aggregating labels on a common action

Multiple labels can read the same action mass. Constant labels read one, so they
affect the objective by a constant and contribute exactly zero to the certificate.
The scale of a stage can still depend on which labels have previously been seen.
-/

namespace AdaptiveFTRL.Model

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A D : Type} [Fintype A] (m : Model A) (key : A → Option D)

def read (key : A → Option D) (q : D → ℝ) (i : A) := (key i).elim (1:ℝ) q

def aggregate : Model D where
  c := m.c
  lin d := ∑ i with key i = some d, m.lin i
  wt d := ∑ i with key i = some d, m.wt i

def fixedCost := ∑ i with key i = none,
  (m.lin i * 1 + m.wt i * ((1+m.c)*log (1+m.c)))

variable [Fintype D]

lemma aggregate_val (q : D → ℝ) :
    m.val (read key q) = m.fixedCost key + (m.aggregate key).val q := by
  let cost := fun i ↦ m.lin i * read key q i +
    m.wt i * ((read key q i + m.c)*log (read key q i + m.c))
  have eq := sum_fiberwise univ key cost
  rw [Fintype.sum_option] at eq
  refine eq.symm.trans (congrArg₂ (· + ·) ?_ ?_)
  · exact sum_congr rfl fun i hi ↦ by simp [cost,read,(mem_filter.mp hi).2]
  · apply sum_congr rfl
    intro e _
    simp only [aggregate,sum_mul,←sum_add_distrib]
    exact sum_congr rfl fun i hi ↦ by simp [cost,read,(mem_filter.mp hi).2]

omit [Fintype D] in
lemma aggregate_grad (q : D → ℝ) (e : D) :
    (m.aggregate key).grad q e = ∑ i with key i = some e, m.grad (read key q) i := by
  simp only [grad,aggregate,sum_add_distrib,sum_mul]
  congr 1
  exact sum_congr rfl fun i hi ↦ by simp [read,(mem_filter.mp hi).2]

lemma aggregate_dual (q u : D → ℝ) :
    m.dual (read key q) (read key u) = (m.aggregate key).dual q u := by
  let cost := fun i ↦ m.grad (read key q) i * (read key q i - read key u i)
  have eq := sum_fiberwise univ key cost
  rw [Fintype.sum_option] at eq
  have hz : ∑ i with key i = none, cost i = 0 := sum_eq_zero fun i hi ↦ by
    simp [cost,read,(mem_filter.mp hi).2]
  rw [hz,zero_add] at eq
  refine eq.symm.trans (sum_congr rfl fun e _ ↦ ?_)
  rw [m.aggregate_grad,sum_mul]
  exact sum_congr rfl fun i hi ↦ by simp [cost,read,(mem_filter.mp hi).2]

theorem aggregate_residual (P : Set (D → ℝ)) (q : D → ℝ) :
    m.residual (read key '' P) (read key q) = (m.aggregate key).residual P q := by
  rw [residual,residual,Set.image_image]
  exact congrArg sSup (congrArg (fun f ↦ f '' P) (funext (m.aggregate_dual key q)))

theorem aggregate_optimal (P : Set (D → ℝ)) (q : D → ℝ) :
    IsMinOn m.val (read key '' P) (read key q) ↔ IsMinOn (m.aggregate key).val P q := by
  constructor
  · intro h u hu
    have e : m.val (read key q) ≤ m.val (read key u) := h (Set.mem_image_of_mem _ hu)
    rwa [m.aggregate_val,m.aggregate_val,add_le_add_iff_left] at e
  · rintro h _ ⟨u,hu,rfl⟩
    change m.val (read key q) ≤ m.val (read key u)
    rw [m.aggregate_val,m.aggregate_val,add_le_add_iff_left]
    exact h hu

def stored (m : Model D) (e : D) := m.lin e + m.wt e

def codeValue (m : Model D) (q : D → ℝ) :=
  ∑ i, (m.stored i * q i + m.wt i * (q i+m.c) * (log (q i+m.c)-1))

theorem code_eq (m : Model D) (q : D → ℝ) :
    m.codeValue q = m.val q - ∑ i, m.wt i * m.c := by
  rw [codeValue,val,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by unfold stored;ring

omit [Fintype D] in
lemma code_gradient (m : Model D) (q : D → ℝ) (i : D) :
    m.grad q i = m.stored i + m.wt i * log (q i+m.c) := by
  unfold grad stored
  ring

omit [Fintype D] in
theorem update (p : Prox D) (t : ℕ) (e : D) :
    (p.model (t+1)).stored e = (p.model t).stored e + p.loss t e -
      p.delta t e * log (p.q t e + p.c) := by
  simp only [stored,Prox.model,Prox.cumulative,Prox.center,sum_range_succ]
  ring

end
end AdaptiveFTRL.Model
