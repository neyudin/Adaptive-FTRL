import AdaptiveFTRL.Universal

/-!
# Uniform private rules at the stated budgets

The learning maps in `PrivateOK` are chosen before the two trees and their kernels.
The public inputs are the budget, the failure probability, the horizon, and whether play
uses only the terminal payoff or also pools forced actions. The rule never receives the
upper bounds on the numbers of actions.
-/

namespace AdaptiveFTRL.Learning

open Finset Real GameTree
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {H T : ℕ} {terminal pool : Bool} {allowed : DepthProfile H → Prop}
variable {ε δ κ C : ℝ} {u : DepthProfile H} {E : Bool → ℕ}

lemma PrivateOK.least (ok : PrivateOK H terminal pool allowed ε δ T) :
    IsLeast (budgets H terminal pool allowed ε δ) (minimax H terminal pool allowed ε δ) ∧
      minimax H terminal pool allowed ε δ ≤ T :=
  ⟨⟨Nat.sInf_mem ⟨T,ok⟩, fun _ h ↦ Nat.sInf_le h⟩, Nat.sInf_le ok⟩

lemma PrivateOK.zero (ok : PrivateOK H terminal pool allowed ε δ 0) :
    minimax H terminal pool allowed ε δ = 0 := Nat.eq_zero_of_le_zero ok.least.2

theorem all_stages (hh : 0 < H) (ht : 0 < T) (hd : 0 < δ) (hd' : δ < 1) (hk : 0 < κ)
    (accuracy : ∀ {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)]
      (g : GameTree N X D H) (l : g.Labels) (name : ∀ i, D i → Name),
      allowed (l.profile pool) → ∀ a : g.allStages.Run l pool name T H δ κ, a.accurate ε) :
    PrivateOK H terminal pool allowed ε δ T := by
  apply Uniform.private_rule (m := H) (κ := κ) (K := fun _ ↦ H) (active := fun _ ↦ id) _ hh ht
  intro N X D _ g l name hn _ hw
  obtain ⟨a⟩ := g.allStages.run_exists l pool name hn ht hh (fun _ ↦ le_rfl) hd hd' hk
  exact ⟨g.allStages, rfl, a, accuracy g l name hw a⟩

theorem profile_upper (hh : 0 < H) (ht : 0 < T) (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (cap : ∀ w, allowed w → ∀ i j, w i j ≤ u i j)
    (hb : 8 * (gamma (confidence H T δ))^2 * (harmonicSum H)^2 * u.phi / ε^2 ≤ T ∨
      (ε ≤ 30 ∧ 16000 * (confidence H T δ)^2 * (harmonicSum H)^2 * u.phi / ε^2 ≤ T)) :
    PrivateOK H false pool allowed ε δ T :=
  all_stages hh ht hd hd' one_pos fun _ _ _ hw a ↦ a.profile (cap _ hw) he hb

theorem total_upper (hh : 0 < H) (ht : 0 < T) (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (cap : ∀ w, allowed w → ∀ i, ∑ j, w i j ≤ H + E i)
    (hb : 8 * (gamma (confidence H T δ))^2 * capScore H E / ε^2 ≤ T ∨
      (ε ≤ 30 ∧ 8000 * (confidence H T δ)^2 * capScore H E / ε^2 ≤ T)) :
    PrivateOK H false pool allowed ε δ T :=
  all_stages hh ht hd hd' one_pos fun _ _ _ hw a ↦ a.total_budgets (cap _ hw) he hb

def total (w : DepthProfile H) :=
  Widths.total (K := fun _ ↦ H) (fun i j ↦ w (i == 1) j)

theorem hc_upper (hh : 0 < H) (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ H)
    (hd : 0 < δ) (hd' : δ < 1) (cap : ∀ w, allowed w → total w ≤ C)
    (hb : 4000 * (confidence H T δ)^2 * H * C / ε^2 ≤ T) :
    PrivateOK H false pool allowed ε δ T :=
  all_stages hh ht hd hd' one_pos fun _ l _ hw a ↦ a.unknown_trees he he' (cap (l.profile pool) hw) hb

theorem confidence_upper (hh : 0 < H) (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ H)
    (hd : 0 < δ) (hd' : δ < 1) (cap : ∀ w, allowed w → total w ≤ C)
    (hb : 1800 * confidence H T δ * (logBudget T)^2 * H * C / ε^2 ≤ T) :
    PrivateOK H false pool allowed ε δ T := by
  have hp : 0 < √(confidence H T δ) :=
    Real.sqrt_pos.mpr (lt_trans (by norm_num) (confidence_lower hh ht hd hd').1)
  exact all_stages hh ht hd hd' hp fun _ l _ hw a ↦ a.confidence_budget he he' (cap (l.profile pool) hw) hb

theorem terminal_upper {B : ℕ} (hh : 0 < H) (ht : 0 < T) (he : 0 < ε)
    (hd : 0 < δ) (hd' : δ < 1)
    (cap : ∀ w, allowed w → ∀ i, w i ⟨H-1,by omega⟩ ≤ B + 1)
    (hb : 8 * (gamma (confidence 1 T δ))^2 * B / ε^2 ≤ T ∨
      16000 * (confidence 1 T δ)^2 * B / ε^2 ≤ T) :
    PrivateOK H true pool allowed ε δ T := by
  apply Uniform.private_rule (m := 1) (κ := 1) (K := fun _ ↦ 1)
    (active := fun _ _ ↦ ⟨H-1,by omega⟩) _ hh ht
  intro N X D _ g l name hn h hw
  obtain ⟨a⟩ := (g.terminal (h rfl)).run_exists l pool name hn ht one_pos
    (fun _ ↦ le_rfl) hd hd' one_pos
  exact ⟨g.terminal (h rfl), rfl, a, a.terminal (cap _ hw) he hb⟩

end
end AdaptiveFTRL.Learning
