import AdaptiveFTRL.PrivatePlay

/-!
# Realized histories under two private learners

We first define the product weight of each complete tape. The probability space of the next
file is its positive support. The counterfactual reach of a node contains chance and the
opponent's realization mass. A player's own realization mass enters the sampling law once.
-/

namespace AdaptiveFTRL.GameTree

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T : ℕ}
variable {K : Fin 2 → ℕ} (g : GameTree N X D H)

abbrev Strategies (K : Fin 2 → ℕ) (T : ℕ) :=
  (i : Fin 2) → g.Local (K i) T (i == 1)

variable {g}

def joint (u : g.Strategies K T) (i : Bool) (t : ℕ) (σ : g.Memory T) : D i → ℝ :=
  match i with
  | false => (u 0).policy σ t
  | true => (u 1).policy σ t

lemma joint_eq (u : g.Strategies K T) (i : Fin 2) (t : ℕ) (σ : g.Memory T) :
    joint u (i == 1) t σ = (u i).policy σ t := by fin_cases i <;> rfl

namespace Selection
variable (s : g.Selection K) (l : g.Labels) (pool : Bool) (u : g.Strategies K T)
variable {I κ : ℝ} {name : ∀ i, D i → A}

def Private (I κ : ℝ) (name : ∀ i, D i → A) :=
  ∀ i, s.Implements l pool i (u i) I κ (name (i == 1))

theorem private_pair (name : ∀ i, D i → A) (hn : ∀ i, Function.Injective (name i))
    (ht : 0 < T) (hi : 0 < I) (κ : ℝ) :
    ∃ u : g.Strategies K T, s.Private l pool u I κ name :=
  Classical.skolem.mp fun i ↦ s.exists_local l pool i _ (hn _) ht hi κ

def projected (i : Fin 2) (t : ℕ) (σ : g.Memory T) :=
  project D K i (joint u (i == 1) t σ)

def cf (i : Fin 2) (h : Fin (K i)) (t : ℕ) (σ : g.Memory T) (z : N) :=
  g.chanceReach ((s.atStage i h).val + 1) z *
    joint u (!(i == 1)) t σ (g.act (!(i == 1)) z)

def means (b : Bool) (i : Fin 2) (t : ℕ) (σ : g.Memory T) (e : Fin (K i) × Code D) :=
  ∑ z ∈ g.nodes ((s.atStage i e.1).val+1) with label l pool i e.1 z = e.2,
    s.cf u i e.1 t σ z * (if b then (1 : ℝ) else g.cost (i == 1) z)

def probability (t : ℕ) (σ : g.Memory T) (y : g.Leaf) :=
  g.chance y * (s.ix l pool 0 y).elim (1 : ℝ) (projected u 0 t σ) *
    (s.ix l pool 1 y).elim (1 : ℝ) (projected u 1 t σ)

def tapeWeight (y : g.Tape T) :=
  ∏ t ∈ range T, s.probability l pool u t (g.past t y) (g.draw t y)

abbrev Support := {y : g.Tape T // 0 < s.tapeWeight l pool u y}

def trajectory (i : Fin 2) (y : g.Tape T) : Path (K i) (Code D) :=
  fun h ↦ { s.localPath l pool i (u i) (g.past T y) h with
    p := fun t e ↦ s.means l pool u true i t (g.past t y) (h,e)
    ell := fun t e ↦ s.means l pool u false i t (g.past t y) (h,e) }

def plays : Plays (s.Support l pool u) K (Code D) :=
  fun i ω ↦ s.trajectory l pool u i ω.val

def fullAverage (y : g.Tape T) (i : Bool) :=
  ∑ t : Fin T, (T : ℝ)⁻¹ • joint u i t (g.past t y)

def fullGap (y : g.Tape T) :=
  g.gap (fullAverage u y false) (fullAverage u y true)

lemma read_draw (y : g.Tape T) (t : ℕ) : g.read (g.past T y) t = g.draw t y := by
  by_cases ht : t < T
  · exact g.past_read y ht
  · simp [read, draw, ht]

lemma pick_eq (i : Fin 2) (y : g.Tape T) (h : Fin (K i)) (t : ℕ) :
    (s.trajectory l pool u i y h).pick t = s.pick l pool i h (g.draw t y) := by
  simp only [trajectory, localPath, action, read_draw]

lemma loss_eq (i : Fin 2) (y : g.Tape T) (h : Fin (K i)) (t : ℕ) :
    (s.trajectory l pool u i y h).z t = s.loss i h (g.draw t y) := by
  simp only [trajectory, localPath, observedLoss, read_draw]

lemma count_le (i : Fin 2) (y : g.Tape T) (h : Fin (K i)) :
    (s.trajectory l pool u i y h).count T ≤ l.width pool (i == 1) (s.atStage i h).val := by
  apply card_le_card
  intro e he
  have hm : e ∈ (s.trajectory l pool u i y h).seen T := he
  rw [← Stage.first_pick hm, s.pick_eq]
  exact mem_image.mpr ⟨_, g.move_mem (i == 1) (s.atStage i h) _, rfl⟩

lemma same_tape (i : Fin 2) (y : g.Tape T) (t : ℕ) (ht : t ≤ T) :
    s.same l pool i (g.past T y) (g.past t y) t := by
  intro j hj
  refine ⟨?_, funext fun k ↦ ?_, funext fun k ↦ ?_⟩ <;>
    simp only [action, observedLoss, g.past_read y hj, g.past_read y (hj.trans_le ht)]

/-- The counter and policy recursions suffice to analyze the stochastic
part of a run. Optimality, tie breaking and a solver tolerance are separate. -/
structure Iteration (i : Fin 2) (I κ : ℝ) : Prop where
  init : ∀ σ e, (u i).counter σ 0 e = 0
  update : ∀ σ t h e, (u i).counter σ (t+1) (h,e) =
    (u i).counter σ t (h,e) + (s.localPath l pool i (u i) σ h).d T I κ t e
  feasible : ∀ σ t, t ≤ T → (u i).policy σ t ∈ g.U (i == 1)
  causal : ∀ σ τ t, s.same l pool i σ τ t →
    (u i).policy σ t = (u i).policy τ t ∧ (u i).counter σ t = (u i).counter τ t

def Iterates (I κ : ℝ) := ∀ i, s.Iteration l pool u i I κ

lemma iteration_of_implements {i : Fin 2} {n : D (i == 1) → A}
    (a : s.Implements l pool i (u i) I κ n) :
    s.Iteration l pool u i I κ :=
  ⟨a.init,a.update,a.feasible,a.causal⟩

namespace Iterates

variable {s l pool u} (a : s.Iterates l pool u I κ)
include a

lemma feasible (i : Bool) (t : ℕ) (h : t ≤ T) (σ : g.Memory T) :
    joint u i t σ ∈ g.U i := by
  cases i
  · exact (a 0).feasible σ t h
  · exact (a 1).feasible σ t h

lemma plan_eq (i : Fin 2) (y : g.Tape T) {t : ℕ} (h : t ≤ T) :
    (s.trajectory l pool u i y).plan t = projected u i t (g.past t y) := by
  have he := ((a i).causal _ _ _ (s.same_tape l pool i y t h)).1
  rw [projected, joint_eq, ← he]
  rfl

lemma avg_eq (i : Fin 2) (y : g.Tape T) :
    (s.trajectory l pool u i y).average T =
      ∑ t : Fin T, (T : ℝ)⁻¹ • projected u i t (g.past t y) := by
  exact sum_congr rfl fun t _ ↦ by rw [a.plan_eq i y t.isLt.le]

lemma full_eq (ht : 0 < T) (ω : s.Support l pool u) :
    (s.price l pool).averageGap (g.Q K) (s.plays l pool u) T ω = fullGap u ω.val := by
  unfold Payoff.averageGap plays
  rw [a.avg_eq, a.avg_eq]
  exact s.gap_eq l pool ht (fun i t ↦ joint u i t (g.past t ω.val))
    (fun i t ↦ a.feasible i t t.isLt.le _)

end Iterates

namespace Private

variable {s l pool u} (a : s.Private l pool u I κ name)
include a

lemma iterates : s.Iterates l pool u I κ :=
  fun i ↦ s.iteration_of_implements l pool u (a i)

lemma feasible (i : Bool) (t : ℕ) (h : t ≤ T) (σ : g.Memory T) :
    joint u i t σ ∈ g.U i :=
  a.iterates.feasible i t h σ

lemma plan_eq (i : Fin 2) (y : g.Tape T) {t : ℕ} (h : t ≤ T) :
    (s.trajectory l pool u i y).plan t = projected u i t (g.past t y) :=
  a.iterates.plan_eq i y h

lemma full_eq (ht : 0 < T) (ω : s.Support l pool u) :
    (s.price l pool).averageGap (g.Q K) (s.plays l pool u) T ω = fullGap u ω.val :=
  a.iterates.full_eq ht ω

lemma optimal (i : Fin 2) (y : g.Tape T) :
    ((s.trajectory l pool u i y).prox T I κ).Optimal T (g.Q K i) :=
  (a i).optimal (g.past T y)

end Private
end Selection
end
end AdaptiveFTRL.GameTree
