import AdaptiveFTRL.TreeLaw

/-!
# Training on a finite game tree

The public horizon used for the confidence parameter can be one in a terminal-payoff game.
All averages and the final gap below refer to the original sequence-form constraints.
-/

namespace AdaptiveFTRL.GameTree.Selection

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T m : ℕ}
variable {K : Fin 2 → ℕ} {g : GameTree N X D H}
variable (s : g.Selection K) (l : g.Labels) (pool : Bool) (name : ∀ i, D i → A)
variable {δ κ ε C : ℝ}

def width : Widths K := fun i j ↦ l.width pool (i == 1) (s.atStage i j).val

structure Run (T m : ℕ) (δ κ : ℝ) where
  u : g.Strategies K T
  localRules : s.Private l pool u (confidence m T δ) κ name
  P : History (s.Support l pool u) (g.Memory T) T
  weight : ∀ ω, P.w ω = s.tapeWeight l pool u ω.val
  hist : ∀ t ω, P.hist t ω = g.past t ω.val
  conditional : ∀ t < T, ∀ σ : g.Memory T, ∀ F : g.Leaf → ℝ,
    (∑ ω with P.hist t ω = σ, P.w ω * F (g.draw t ω.val)) =
    (∑ ω with P.hist t ω = σ, P.w ω) * ∑ y, s.probability l pool u t σ y * F y
  trained : Training P (s.price l pool) (g.Q K) (s.plays l pool u) m δ κ

theorem run_exists (hn : ∀ i, Function.Injective (name i))
    (ht : 0 < T) (hm : 0 < m) (hk : ∀ i, K i ≤ m)
    (hd : 0 < δ) (hd' : δ < 1) (hκ : 0 < κ) :
    Nonempty (s.Run l pool name T m δ κ) := by
  have hi := (confidence_lower hm ht hd hd').1
  obtain ⟨u, a⟩ := s.private_pair l pool name hn ht (by linarith : 0 < confidence m T δ) κ
  obtain ⟨P, w, h, c, j, p⟩ := a.law ht hi.le hκ
  exact ⟨u, a, P, w, h, c, hm, ht, hd, hd', hk, p, j, fun i ω ↦ a.optimal i ω.val⟩

namespace Run
variable {s l pool name} (r : s.Run l pool name T m δ κ)

abbrev Ω := s.Support l pool r.u

def counts (ω : r.Ω) := observed (s.plays l pool r.u) T ω

def gap (ω : r.Ω) := fullGap r.u ω.val

def regret (ω : r.Ω) (i : Fin 2) := (s.plays l pool r.u i ω).worst T (g.Q K i)

lemma count_bound (ω : r.Ω) (i : Fin 2) (j : Fin (K i)) :
    r.counts ω i j ≤ s.width l pool i j := s.count_le l pool r.u i ω.val j

lemma total_le (ω : r.Ω) : (r.counts ω).total ≤ (s.width l pool).total :=
  (r.counts ω).total_mono (r.count_bound ω)

lemma gap_eq (ω : r.Ω) :
    (s.price l pool).averageGap (g.Q K) (s.plays l pool r.u) T ω = r.gap ω :=
  r.localRules.full_eq r.trained.ht ω

lemma average_feasible (ω : r.Ω) (i : Bool) : fullAverage r.u ω.val i ∈ g.U i := by
  apply (g.cv i).sum_mem
  · exact fun _ _ ↦ by positivity
  · have h : (T : ℝ) ≠ 0 := by exact_mod_cast r.trained.ht.ne'
    simp [h]
  · exact fun t _ ↦ r.localRules.feasible i t t.isLt.le _

def accurate (ε : ℝ) := 1 - δ ≤ r.P.prob (fun ω ↦ r.gap ω ≤ ε)

lemma accurate_iff : r.accurate ε ↔
    1 - δ ≤ ∑ ω : r.Ω, if fullGap r.u ω.val ≤ ε then s.tapeWeight l pool r.u ω.val else 0 := by
  unfold accurate History.prob gap
  simp only [r.weight]

lemma lift_accuracy (h : 1 - δ ≤ r.P.prob (fun ω ↦
    (s.price l pool).averageGap (g.Q K) (s.plays l pool r.u) T ω ≤ ε)) : r.accurate ε :=
  h.trans (r.P.prob_mono fun ω hω ↦ by rwa [r.gap_eq] at hω)

theorem unknown_trees (a : s.Run l pool name T m δ 1)
    (he : 0 < ε) (he' : ε ≤ m) (hc : (s.width l pool).total ≤ C)
    (hb : 4000 * (confidence m T δ)^2 * m * C / ε^2 ≤ T) : a.accurate ε :=
  a.lift_accuracy (a.trained.unknown_trees he he' (fun ω ↦ (a.total_le ω).trans hc) hb)

theorem confidence_budget (a : s.Run l pool name T m δ (√(confidence m T δ)))
    (he : 0 < ε) (he' : ε ≤ m) (hc : (s.width l pool).total ≤ C)
    (hb : 1800 * confidence m T δ * (logBudget T)^2 * m * C / ε^2 ≤ T) : a.accurate ε :=
  a.lift_accuracy (a.trained.confidence_budget he he' (fun ω ↦ (a.total_le ω).trans hc) hb)

end Run
end
end AdaptiveFTRL.GameTree.Selection
