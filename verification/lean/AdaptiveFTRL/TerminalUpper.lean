import AdaptiveFTRL.PayoffRange
import AdaptiveFTRL.ProfileUpper

/-!
# Terminal rewards with and without pooling

The run uses one loss coordinate per terminal label and keeps the original plan constraints.
The public confidence parameter uses a horizon of one. Both budget formulas also cover a
terminal score of zero.
-/

namespace AdaptiveFTRL.GameTree

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T B : ℕ}
variable {g : GameTree N X D H} {l : g.Labels} {pool : Bool} {name : ∀ i, D i → A}
variable {δ ε : ℝ} {h : g.Terminal}

namespace Selection.Run

variable (a : (g.terminal h).Run l pool name T 1 δ 1)

lemma trivial_accuracy {m : ℕ} {K : Fin 2 → ℕ} {s : g.Selection K} {κ : ℝ}
    (r : s.Run l pool name T m δ κ) (he : ∀ ω, r.gap ω ≤ ε) : r.accurate ε := by
  have hd := r.trained.hd
  have hh : 1 - δ ≤ r.P.prob (fun _ ↦ True) := by rw [r.P.prob_true]; linarith
  exact hh.trans (r.P.prob_mono fun ω _ ↦ he ω)

lemma terminal_roots (hb : ∀ i, l.width pool i (H-1) ≤ B + 1) (ω : a.Ω) :
    (a.activeCounts ω).roots ^ 2 ≤ 8 * (B : ℝ) := by
  refine (Widths.two_roots (c := √(2 * (B : ℝ))) ?_).trans_eq ?_
  · intro i
    calc
      _ ≤ ∑ _j : Fin ((g.terminal h).sizeActive i), √(2 * (B : ℝ)) := by
        refine sum_le_sum fun j _ ↦ sqrt_le_sqrt ?_
        have cap : (g.terminal h).width l pool i ((g.terminal h).retained i j) ≤ B + 1 :=
          hb (i == 1)
        have ha := (g.terminal h).retained_two l pool i j
        have hc := a.active_bound ω i j
        exact_mod_cast (show a.activeCounts ω i j ≤ 2 * B by omega)
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_of_le_one_left (sqrt_nonneg _) (by
          exact_mod_cast (g.terminal h).retained_le i)
  · rw [sq_sqrt (by positivity)]
    ring

theorem terminal (hc : ∀ i, l.width pool i (H-1) ≤ B + 1) (he : 0 < ε)
    (hb : 8 * (gamma (confidence 1 T δ))^2 * B / ε^2 ≤ T ∨
      16000 * (confidence 1 T δ)^2 * B / ε^2 ≤ T) :
    a.accurate ε := by
  by_cases hε : ε ≤ 1
  · apply a.of_roots he (a.terminal_roots hc)
    rcases hb with hb | hb
    · left
      convert hb using 1
      ring
    · refine Or.inr ⟨by linarith, ?_⟩
      convert hb using 1
      ring
  · exact a.trivial_accuracy fun ω ↦ (g.terminal_gap h (a.average_feasible ω false)
      (a.average_feasible ω true)).2.trans (le_of_not_ge hε)

theorem terminal_regret :
    1 - δ ≤ a.P.prob (fun ω ↦ ∀ i, a.regret ω i ≤ gamma (confidence 1 T δ) *
      √((T : ℝ) * a.counts ω i 0)) := by
  refine a.trained.strategic.trans (a.P.prob_mono fun ω hω i ↦ ?_)
  simpa only [Fin.sum_univ_one, regret, counts] using hω i

end Selection.Run
end
end AdaptiveFTRL.GameTree
