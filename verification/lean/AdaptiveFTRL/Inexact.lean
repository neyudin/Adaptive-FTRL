import AdaptiveFTRL.Residuals

/-!
# The gap under approximate minimization

In this theorem the policy uses the private history and updates the counters,
but need not minimize the objective. Both errors in the regret statement and
the final bound are expressed in terms of Frank–Wolfe certificates on the
recorded subtrees. The event is simultaneous in the tolerance, so it remains
valid when the largest certificate is read after the run.
-/

namespace AdaptiveFTRL.GameTree.Selection

open Finset Real Solver
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T m : ℕ}
variable {K : Fin 2 → ℕ} {g : GameTree N X D H}
variable (s : g.Selection K) (l : g.Labels) (pool : Bool) (u : g.Strategies K T)
variable (I κ : ℝ)

def recorded_error (i : Fin 2) (ω : s.Support l pool u) (t : ℕ) : ℝ :=
  let σ := g.past t ω.val
  let r := g.record (i == 1) σ t
  let q := joint u (i == 1) t σ
  let p := (s.plays l pool u i ω).prox T I κ
  let obj := (p.model t).aggregate (decode K D i)
  r.subtree.certificate (r.model obj) (r.restrict q)

def cost_error (i : Fin 2) (ω : s.Support l pool u) :=
  ∑ t ∈ range (T+1), s.recorded_error l pool u I κ i ω t

def within (ω : s.Support l pool u) (τ : ℝ) :=
  ∀ i t, t < T → s.recorded_error l pool u I κ i ω (t+1) ≤ τ

/-- The two coefficients allow both the prescribed and the confidence-tuned
updates. Each player's regret includes only that player's optimization error. -/
def InexactBounds (A B : ℝ) (ω : s.Support l pool u) :=
  let x := s.plays l pool u
  let e := s.cost_error l pool u I κ
  let b := (observed x T ω).gapBound T A B
  (∀ i, (x i ω).worst T (g.Q K i) ≤
    (x i ω).bound T (fun v ↦ A * √((T : ℝ) * v) + B * v) + e i ω) ∧
  fullGap u ω.val ≤ b + (∑ i, e i ω) / T ∧
  ∀ τ, s.within l pool u I κ ω τ → fullGap u ω.val ≤ b + 2*τ

namespace Iterates

variable {s l pool u I κ} {δ A B : ℝ}

lemma error_eq (a : s.Iterates l pool u I κ) {P : History (s.Support l pool u) (g.Memory T) T}
    (p : ∀ i, Protocol P (s.plays l pool u i) I κ (g.Q K i))
    (i : Fin 2) (ω : s.Support l pool u) {t : ℕ} (ht : t ≤ T) :
    ((s.plays l pool u i ω).prox T I κ).residual (g.Q K i) t =
      s.recorded_error l pool u I κ i ω t :=
  (g.recorded_oracle K i _ (s.plays l pool u i ω) ((p i).path ω).valid ht
    (trajectory_keys s l pool u i ω.val t) (joint u (i == 1) t (g.past t ω.val))
    (a.plan_eq i ω.val ht)).1


theorem inexact_bound (a : s.Iterates l pool u (confidence m T δ) κ)
    (hm : 0 < m) (ht : 0 < T) (hk : ∀ i, K i ≤ m) (hd : 0 < δ) (hd' : δ < 1)
    (hκ : 0 < κ) (rate : Guarantee T (confidence m T δ) κ
      (fun v ↦ A * √((T : ℝ) * v) + B * v)) :
    1 - δ ≤ ∑ ω : s.Support l pool u,
      if s.InexactBounds l pool u (confidence m T δ) κ A B ω
      then s.tapeWeight l pool u ω.val else 0 := by
  have hi := (confidence_lower hm ht hd hd').1.le
  obtain ⟨P,weight,_,_,price,player⟩ := adaptive_law (s := s) (l := l)
    (pool := pool) (u := u) a.feasible ht hi hκ
  have proto := fun i ↦ player i (a i)
  let x := s.plays l pool u
  let I := confidence m T δ
  have h := self_play_approximate hm ht hd hk proto (price a) rate
  have h' : 1 - δ ≤ P.prob (s.InexactBounds l pool u I κ A B) := by
    refine h.trans (P.prob_mono ?_)
    intro ω good
    let c := s.cost_error l pool u I κ
    have eq (i) : ∑ t ∈ range (T+1), ((x i ω).prox T I κ).residual (g.Q K i) t = c i ω :=
      sum_congr rfl fun _ ht ↦ a.error_eq proto i ω (Nat.le_of_lt_succ (mem_range.mp ht))
    have total := good.2.2.2
    rw [a.full_eq ht, add_div, pair_bound_eq x ω ht] at total
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · exact (good.2.1 i).trans_eq (congrArg (_ + ·) (eq i))
    · exact total.trans_eq (congrArg (_ + · / (T : ℝ)) (sum_congr rfl (fun i _ ↦ eq i)))
    · intro τ cert
      refine total.trans (add_le_add le_rfl ?_)
      rw [div_le_iff₀ (by positivity : 0 < (T : ℝ))]
      have err (i : Fin 2) :
          ∑ t ∈ range (T+1), ((x i ω).prox T I κ).residual (g.Q K i) t ≤ T * τ := by
        apply residual_sum ((proto i).path ω).proximal
        intro t ht'
        rw [a.error_eq proto i ω ht']
        exact cert i t ht'
      refine (sum_le_sum fun i _ ↦ err i).trans_eq ?_
      rw [Fin.sum_univ_two]
      ring
  simpa only [History.prob, weight] using h'


/-- Appendix B.5 with the two constants in Theorem 1. -/
theorem inexact_regret (a : s.Iterates l pool u (confidence m T δ) 1)
    (hm : 0 < m) (ht : 0 < T) (hk : ∀ i, K i ≤ m) (hd : 0 < δ) (hd' : δ < 1) :
    let I := confidence m T δ
    1 - δ ≤ ∑ ω : s.Support l pool u,
      if s.InexactBounds l pool u I 1 (22*I) (25*I^2) ω
      then s.tapeWeight l pool u ω.val else 0 := by
  obtain ⟨hi,hl⟩ := confidence_lower hm ht hd hd'
  exact a.inexact_bound hm ht hk hd hd' zero_lt_one (unit_guarantee ht hi.le hl)

/-- The same error allowance for the tuned schedule of Corollary 14. -/
theorem inexact_tuned (a : s.Iterates l pool u (confidence m T δ) (√(confidence m T δ)))
    (hm : 0 < m) (ht : 0 < T) (hk : ∀ i, K i ≤ m) (hd : 0 < δ) (hd' : δ < 1) :
    let I := confidence m T δ
    1 - δ ≤ ∑ ω : s.Support l pool u,
      if s.InexactBounds l pool u I (√I) (15*√I*logBudget T) (12*I*logBudget T) ω
      then s.tapeWeight l pool u ω.val else 0 := by
  have hi := (confidence_lower hm ht hd hd').1
  exact a.inexact_bound hm ht hk hd hd' (Real.sqrt_pos.2 (by linarith)) (sqrt_guarantee ht hi.le)

end Iterates
end
end AdaptiveFTRL.GameTree.Selection
