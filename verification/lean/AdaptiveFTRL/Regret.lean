import AdaptiveFTRL.Budgets

/-!
# Regret and gap theorems

The protocol includes the sampling identities and the update for each player. A training run
also fixes a compatible payoff and exact minimizers. Neither protocol uses the number of
reachable action coordinates to tune the update.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Ω S E Z : Type} [Fintype Ω] [Fintype S] [Fintype E] [Fintype Z]
variable {H T : ℕ} {K : Fin 2 → ℕ} {δ κ ε C A B : ℝ}

structure Training (P : History Ω S T) (J : Payoff K E Z) (Q : Feasible K E) (x : Plays Ω K E)
    (H : ℕ) (δ κ : ℝ) : Prop where
  hh : 0 < H
  ht : 0 < T
  hd : 0 < δ
  hd' : δ < 1
  hk : ∀ i, K i ≤ H
  protocol : ∀ i, Protocol P (x i) (confidence H T δ) κ (Q i)
  pay : J.Compatible Q x T
  opt : ∀ i ω, ((x i ω).prox T (confidence H T δ) κ).Optimal T (Q i)

/-- Both regrets, the online-to-batch equality and the explicit two-term gap estimate. -/
def Bounds (J : Payoff K E Z) (Q : Feasible K E) (x : Plays Ω K E)
    (T : ℕ) (A B : ℝ) (ω : Ω) :=
  (∀ i, (x i ω).average T ∈ Q i) ∧
  (∀ i, (x i ω).worst T (Q i) ≤
    A * (∑ h, √((T : ℝ) * observed x T ω i h)) + B * (∑ h, (observed x T ω i h : ℝ))) ∧
  (T : ℝ) * J.averageGap Q x T ω = ∑ i, (x i ω).worst T (Q i) ∧
  J.averageGap Q x T ω ≤ (observed x T ω).gapBound T A B

variable {P : History Ω S T} {Q : Feasible K E} {x : Plays Ω K E} {J : Payoff K E Z}

namespace Training

variable (r : Training P J Q x H δ κ)
include r

omit [Fintype S] in
lemma I_lower : 3 < confidence H T δ ∧ log (20 * T) ≤ confidence H T δ :=
  confidence_lower r.hh r.ht r.hd r.hd'

theorem two_term (g : Guarantee T (confidence H T δ) κ
    (fun v ↦ A * √((T : ℝ) * v) + B * v)) :
    1 - δ ≤ P.prob (Bounds J Q x T A B) := by
  refine (self_play r.hh r.ht r.hd r.hk r.protocol r.pay g r.opt).trans (P.prob_mono ?_)
  intro ω h
  refine ⟨h.1, ?_, h.2.2.1, ?_⟩
  · intro i
    simpa only [bound_eq, add_zero, observed] using h.2.1 i
  · simpa only [sum_const_zero, add_zero, pair_bound_eq x ω r.ht] using h.2.2.2

theorem correct (g : Guarantee T (confidence H T δ) κ (fun v ↦ A * √((T : ℝ) * v) + B * v))
    (h : ∀ ω, (observed x T ω).gapBound T A B ≤ ε) :
    1 - δ ≤ P.prob (fun ω ↦ J.averageGap Q x T ω ≤ ε) :=
  (r.two_term g).trans (P.prob_mono fun ω hb ↦ hb.2.2.2.trans (h ω))

omit r

/-- Main regret theorem. The width terms count only sampled labels. -/
theorem regret (a : Training P J Q x H δ 1) :
    1 - δ ≤ P.prob (Bounds J Q x T (22 * confidence H T δ) (25 * (confidence H T δ)^2)) :=
  a.two_term (unit_guarantee a.ht a.I_lower.1.le a.I_lower.2)

theorem strategic (a : Training P J Q x H δ 1) :
    1 - δ ≤ P.prob (fun ω ↦ ∀ i, (x i ω).worst T (Q i) ≤
      gamma (confidence H T δ) * ∑ h, √((T : ℝ) * observed x T ω i h)) := by
  refine a.regret.trans (P.prob_mono ?_)
  intro ω good i
  refine (good.2.1 i).trans ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun h _ ↦ regretBound_gamma (observed_budget x T ω i h) _

theorem confidence_regret (a : Training P J Q x H δ (√(confidence H T δ))) :
    1 - δ ≤ P.prob (Bounds J Q x T (15 * √(confidence H T δ) * logBudget T)
      (12 * confidence H T δ * logBudget T)) :=
  a.two_term (sqrt_guarantee a.ht a.I_lower.1.le)

theorem unknown_trees (a : Training P J Q x H δ 1) (he : 0 < ε) (he' : ε ≤ H)
    (hC : ∀ ω, (observed x T ω).total ≤ C)
    (hb : 4000 * (confidence H T δ)^2 * H * C / ε^2 ≤ T) :
    1 - δ ≤ P.prob (fun ω ↦ J.averageGap Q x T ω ≤ ε) := by
  refine a.regret.trans (P.prob_mono fun ω h ↦ h.2.2.2.trans ?_)
  exact Widths.hc_budget a.ht he he' a.hk (hC ω) hb

theorem confidence_budget (a : Training P J Q x H δ (√(confidence H T δ)))
    (he : 0 < ε) (he' : ε ≤ H) (hC : ∀ ω, (observed x T ω).total ≤ C)
    (hb : 1800 * confidence H T δ * (logBudget T)^2 * H * C / ε^2 ≤ T) :
    1 - δ ≤ P.prob (fun ω ↦ J.averageGap Q x T ω ≤ ε) := by
  refine a.confidence_regret.trans (P.prob_mono fun ω h ↦ h.2.2.2.trans ?_)
  exact Widths.confidence_budget a.ht (a.protocol 0).hi he he' a.hk (hC ω) (logBudget_one T) hb

theorem profile_budget (a : Training P J Q x H δ 1) (he : 0 < ε)
    (hB : ∀ ω, (observed x T ω).roots ^ 2 ≤ B)
    (hb : (gamma (confidence H T δ))^2 * B / ε^2 ≤ T ∨
      (ε ≤ 30 ∧ 2000 * (confidence H T δ)^2 * B / ε^2 ≤ T)) :
    1 - δ ≤ P.prob (fun ω ↦ J.averageGap Q x T ω ≤ ε) := by
  refine a.regret.trans (P.prob_mono fun ω h ↦ h.2.2.2.trans ?_)
  rcases hb with hb|⟨he',hb⟩
  · exact Widths.coarse_budget a.ht he (observed_budget x T ω) (hB ω) hb
  · exact Widths.small_budget a.ht he he' (hB ω) hb

end Training

/-- The individual regret estimate only needs one player's protocol. -/
theorem Protocol.regret {k : ℕ} {s : Ω → Path k E} {U : Set (Plan k E)}
    (a : Protocol P s (confidence H T δ) 1 U) (hh : 0 < H) (hk : k ≤ H)
    (hd : 0 < δ) (hd' : δ < 1) (cv : Convex ℝ U)
    (opt : ∀ ω, ((s ω).prox T (confidence H T δ) 1).Optimal T U) :
    1 - failure H T (confidence H T δ) ≤ P.prob (fun ω ↦
      (s ω).worst T U ≤ (s ω).bound T (regretBound T (confidence H T δ))) := by
  obtain ⟨hi, hl⟩ := confidence_lower hh a.ht hd hd'
  refine a.high_probability hk fun ω clean ↦ ?_
  refine csSup_le (Set.Nonempty.image _ ⟨_, a.feasible ω T le_rfl⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact (a.path ω).rate_exact (unit_guarantee a.ht hi.le hl) clean cv (opt ω) hu

end
end AdaptiveFTRL
