import AdaptiveFTRL.Readiness

/-!
# Cost of the one-bit rule at the original confidence level

Any power of two that satisfies the displayed sufficient budget with the constant
multiplied by four is an upper bound on the length of the last epoch. Earlier trials
use fewer episodes in total than the last trial.
-/

namespace AdaptiveFTRL.Epoch
open Finset Real GameTree
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {j H : ℕ} {δ ε C : ℝ}

theorem split_factor (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1) (j : ℕ) :
    index H δ j ≤ 2 * confidence H (length j) δ := by
  rw [index_eq hh hd]
  have h := (confidence_lower hh (length_pos j) hd hd').2
  have ht : 0 < (length j : ℝ) := by exact_mod_cast length_pos j
  have b := log_le_log (by positivity : 0 < 2 * (length j : ℝ))
    (show 2 * (length j : ℝ) ≤ 20 * (length j : ℝ) by linarith)
  linarith

theorem budget (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1)
    (he : 0 < ε) (he' : ε ≤ H)
    (A : Fin 2 → Fin H → ℕ) (hc : ∀ i, ∑ h, (A i h : ℝ) ≤ C)
    (hb : 32000 * confidence H (length j) δ ^ 2 * H * C / ε^2 ≤ length j) :
    Ready δ ε A j := by
  intro i
  apply sufficient (length_pos j) he he' (hc i)
  have hi := pow_le_pow_left₀ (index_pos hh hd hd' j).le (split_factor hh hd hd' j) 2
  have hp : 0 ≤ C := le_trans (by positivity) (hc i)
  refine le_trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) hb
  apply mul_le_mul_of_nonneg_right _ hp
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

lemma total_lt (j : ℕ) : ∑ t ∈ range (j+1), length t < 2 * length j := by
  have := episodes (j+1)
  rw [pow_succ, mul_comm] at this
  unfold length
  simpa only [length, Nat.add_one_le_iff] using this.le

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)]
variable {g : GameTree N X D H} {l : g.Labels} {pool : Bool} {name : ∀ i, D i → A}
variable (a : Trials l pool name δ)

theorem stopped_budget (hd : 0 < δ) (hd' : δ < 1) (he : 0 < ε) (he' : ε ≤ H)
    (hc : ∀ i, ∑ h, (g.allStages.width l pool i h : ℝ) ≤ C)
    (hb : 32000 * confidence H (length j) δ ^ 2 * H * C / ε^2 ≤ length j) :
    ∃ J ≤ j, ProductLaw (prob a) J ∧
      ∃ stop : Sequence (Sample a) J → Fin (J+1),
        Stops δ ε (counts a) stop ∧
        (∀ ω, ∑ t ∈ range ((stop ω).val + 1), length t < 2 * length j) ∧
        (∑ ω, if ε < gap a (stop ω).val (ω (stop ω)) then joint (prob a) ω else 0) ≤ δ := by
  obtain ⟨J,_,least,law,stop,valid,accuracy⟩ := readiness a hd hd' he
  have small : J ≤ j := le_of_not_gt fun h ↦ least j h (budget g.hh hd hd' he he' _ hc hb)
  refine ⟨J, small, law, stop, valid, fun ω ↦ (total_lt _).trans_le ?_, accuracy⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_trans
    (Nat.le_of_lt_succ (stop ω).isLt) small))

end
end AdaptiveFTRL.Epoch
