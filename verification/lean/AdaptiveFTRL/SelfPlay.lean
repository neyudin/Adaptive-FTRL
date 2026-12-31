import AdaptiveFTRL.Constants
import AdaptiveFTRL.Foundations.Selfplay
import AdaptiveFTRL.Foundations.FullGap

/-!
# Simultaneous regret and the gap of average realization plans

An optional coordinate in a terminal readout has value one when absent. This convention
covers a forced prefix, no retained stage, and the constant label in a pooled game.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Ω S E Z : Type} [Fintype Ω] [Fintype S] [Fintype E] [Fintype Z]
variable {H T : ℕ} {K : Fin 2 → ℕ} {δ I κ : ℝ}

abbrev Feasible (K : Fin 2 → ℕ) (E : Type) := (i : Fin 2) → Set (Plan (K i) E)

abbrev Plays (Ω : Type) (K : Fin 2 → ℕ) (E : Type) := (i : Fin 2) → Ω → Path (K i) E

structure Payoff (K : Fin 2 → ℕ) (E Z : Type) where
  ix : (i : Fin 2) → Z → Option (Fin (K i) × E)
  chance : Z → ℝ
  reward : Z → ℝ

namespace Payoff
variable (J : Payoff K E Z)

def val (u : Plan (K 0) E) (v : Plan (K 1) E) :=
  ∑ z, J.chance z * (J.ix 0 z).elim (1 : ℝ) u * (J.ix 1 z).elim (1 : ℝ) v * J.reward z

def gap (Q : Feasible K E) (u : Plan (K 0) E) (v : Plan (K 1) E) :=
  sSup ((fun w ↦ J.val w v) '' Q 0) - sInf (J.val u '' Q 1)

def averageGap (Q : Feasible K E) (x : Plays Ω K E) (T : ℕ) (ω : Ω) :=
  J.gap Q ((x 0 ω).average T) ((x 1 ω).average T)

structure Compatible (Q : Feasible K E) (x : Plays Ω K E) (T : ℕ) : Prop where
  cv : ∀ i, Convex ℝ (Q i)
  cp : ∀ i, IsCompact (Q i)
  law : ∀ u ∈ Q 0, ∀ v ∈ Q 1,
    ∑ z, J.chance z * (J.ix 0 z).elim (1 : ℝ) u * (J.ix 1 z).elim (1 : ℝ) v = 1
  row : ∀ ω t, t < T → ∀ u ∈ Q 0,
    (x 0 ω).cost t ((x 0 ω).plan t) - (x 0 ω).cost t u =
      J.val u ((x 1 ω).plan t) - J.val ((x 0 ω).plan t) ((x 1 ω).plan t)
  col : ∀ ω t, t < T → ∀ v ∈ Q 1,
    (x 1 ω).cost t ((x 1 ω).plan t) - (x 1 ω).cost t v =
      J.val ((x 0 ω).plan t) ((x 1 ω).plan t) - J.val ((x 0 ω).plan t) v

end Payoff

variable {P : History Ω S T} {Q : Feasible K E} {x : Plays Ω K E} {J : Payoff K E Z}

omit [Fintype Ω] in
theorem Payoff.Compatible.online_to_batch (c : J.Compatible Q x T) (ht : 0 < T) (ω : Ω)
    (hf : ∀ i t, t < T → (x i ω).plan t ∈ Q i) :
    (∀ i, (x i ω).average T ∈ Q i) ∧
      (T : ℝ) * J.averageGap Q x T ω = ∑ i, (x i ω).worst T (Q i) := by
  obtain ⟨hav, u, hu, eq⟩ := Foundations.Selfplay.result T T ht K Q c.cv c.cp
    J.ix J.chance J.reward c.law (fun i ↦ (x i ω).plan) (fun i ↦ (x i ω).losses) hf
    (c.row ω) (c.col ω)
  exact ⟨hav, eq.trans (sum_congr rfl fun i _ ↦ (hu i).csSup_eq.symm)⟩

/-- The common event for a fixed pair of adaptive players. -/
def Joint (x : Plays Ω K E) (T : ℕ) (I κ : ℝ) (ω : Ω) :=
  ∀ i, Regular (x i ω) T I κ

theorem joint_probability (hh : 0 < H) (ht : 0 < T) (hd : 0 < δ)
    (hk : ∀ i, K i ≤ H)
    (p : ∀ i, Protocol P (x i) (confidence H T δ) κ (Q i)) :
    1 - δ ≤ P.prob (Joint x T (confidence H T δ) κ) := by
  let B := fun i ω ↦ ¬ Regular (x i ω) T (confidence H T δ) κ
  have h : ∀ ω, ¬ Joint x T (confidence H T δ) κ ω → ∃ i, B i ω := by
    intro ω hb
    exact not_forall.mp hb
  have hu := P.prob_cover B h (fun i ↦ (p i).failure_bound (hk i))
  rw [P.prob_not, Fintype.card_fin, Nat.cast_ofNat] at hu
  linarith only [hu, failure_pair hh ht hd]

/-- The conclusions include equality in the online-to-batch step. -/
def Result (J : Payoff K E Z) (Q : Feasible K E) (x : Plays Ω K E) (T : ℕ)
    (b : ℕ → ℝ) (error : Fin 2 → Ω → ℝ) (ω : Ω) :=
  (∀ i, (x i ω).average T ∈ Q i) ∧
    (∀ i, (x i ω).worst T (Q i) ≤ (x i ω).bound T b + error i ω) ∧
    (T : ℝ) * J.averageGap Q x T ω = ∑ i, (x i ω).worst T (Q i) ∧
    J.averageGap Q x T ω ≤ ((∑ i, (x i ω).bound T b) + ∑ i, error i ω) / T

omit [Fintype S] in
theorem joint_result (p : ∀ i, Protocol P (x i) I κ (Q i)) (c : J.Compatible Q x T)
    {b : ℕ → ℝ} (g : Guarantee T I κ b) (ρ : Fin 2 → Ω → ℕ → ℝ)
    (cert : ∀ i ω, ((x i ω).prox T I κ).Certificate T (Q i) (ρ i ω))
    {ω : Ω} (good : Joint x T I κ ω) :
    Result J Q x T b (fun i η ↦ ∑ t ∈ range (T+1), ρ i η t) ω := by
  have ht := (p 0).ht
  obtain ⟨hav, eq⟩ := c.online_to_batch ht ω fun i t h ↦ (p i).feasible ω t h.le
  have hh (i : Fin 2) : (x i ω).worst T (Q i) ≤
      (x i ω).bound T b + ∑ t ∈ range (T+1), ρ i ω t := by
    obtain ⟨u, hu, _, he⟩ := ((p i).path ω).attainment (c.cp i)
    rw [he]
    exact ((p i).path ω).rate g (good i) (cert i ω) hu
  refine ⟨hav, hh, eq, ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm, eq, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ hh i

theorem self_play (hh : 0 < H) (ht : 0 < T) (hd : 0 < δ) (hk : ∀ i, K i ≤ H)
    (p : ∀ i, Protocol P (x i) (confidence H T δ) κ (Q i)) (c : J.Compatible Q x T)
    {b : ℕ → ℝ} (g : Guarantee T (confidence H T δ) κ b)
    (opt : ∀ i ω, ((x i ω).prox T (confidence H T δ) κ).Optimal T (Q i)) :
    1 - δ ≤ P.prob (Result J Q x T b (fun _ _ ↦ 0)) := by
  refine (joint_probability hh ht hd hk p).trans (P.prob_mono fun ω good ↦ ?_)
  simpa only [sum_const_zero] using joint_result p c g (fun _ _ _ ↦ 0)
    (fun i η ↦ ((p i).path η).proximal.exact_certificate (c.cv i) (opt i η)) good

theorem self_play_approximate (hh : 0 < H) (ht : 0 < T) (hd : 0 < δ)
    (hk : ∀ i, K i ≤ H) (p : ∀ i, Protocol P (x i) (confidence H T δ) κ (Q i))
    (c : J.Compatible Q x T) {b : ℕ → ℝ} (g : Guarantee T (confidence H T δ) κ b) :
    1 - δ ≤ P.prob (Result J Q x T b
      (fun i ω ↦ ∑ t ∈ range (T+1), ((x i ω).prox T (confidence H T δ) κ).residual (Q i) t)) := by
  refine (joint_probability hh ht hd hk p).trans (P.prob_mono fun ω good ↦ ?_)
  exact joint_result p c g _ (fun i _ ↦ Prox.Valid.residual_certificate (c.cp i)) good

end
end AdaptiveFTRL
