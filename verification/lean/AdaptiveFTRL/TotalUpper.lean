import AdaptiveFTRL.TerminalUpper

/-!
# Excess action budgets

The sum of the square roots on the strategic suffix is controlled by the number of actions
in excess of one per stage. In this calculation a stage with multiple forced observations
can spend some of the excess budget even if it contributes no regret.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {H T : ℕ}

def capScore (H : ℕ) (E : Bool → ℕ) :=
  (E false : ℝ) * (min (E false) H : ℕ) + (E true : ℝ) * (min (E true) H : ℕ)

lemma capScore_nn (H : ℕ) (E : Bool → ℕ) : 0 ≤ capScore H E := by
  unfold capScore
  positivity

lemma excess {v : Fin H → ℕ} {E : ℕ} (hv : ∀ j, 1 ≤ v j) (h : ∑ j, v j ≤ H + E)
    (s : Finset (Fin H)) : ∑ j ∈ s, (v j - 1) ≤ E := by
  apply le_trans (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  rw [sum_tsub_distrib _ (fun j _ ↦ hv j)]
  simpa using Nat.sub_le_iff_le_add.mpr (show ∑ j, v j ≤ E + H by omega)

lemma excess_active {v : Fin H → ℕ} {E : ℕ} (hv : ∀ j, 1 ≤ v j) (h : ∑ j, v j ≤ H + E)
    (s : Finset (Fin H)) (hs : ∀ j ∈ s, 2 ≤ v j) :
    s.card ≤ min E H ∧ ∑ j ∈ s, v j ≤ 2 * E := by
  have hv' := excess hv h s
  constructor
  · have hw : ∑ _j ∈ s, (1 : ℕ) ≤ ∑ j ∈ s, (v j - 1) :=
      sum_le_sum fun j hj ↦ by have := hs j hj; omega
    exact le_min (by simpa using hw.trans hv') (by simpa using card_le_univ s)
  · refine le_trans ?_ (Nat.mul_le_mul_left 2 hv')
    rw [mul_sum]
    exact sum_le_sum fun j hj ↦ by have := hs j hj; omega

lemma excess_roots {v w : Fin H → ℕ} {E : ℕ}
    (hv : ∀ j, 1 ≤ v j) (h : ∑ j, v j ≤ H + E) (hw : ∀ j, w j ≤ v j)
    (s : Finset (Fin H)) (hs : ∀ j ∈ s, 2 ≤ v j) :
    (∑ j ∈ s, √(w j : ℝ))^2 ≤ 2 * E * (min E H : ℕ) := by
  obtain ⟨hcard,htot⟩ := excess_active hv h s hs
  have h1 : (s.card : ℝ) ≤ (min E H : ℕ) := by exact_mod_cast hcard
  have h2 : ∑ j ∈ s, (w j : ℝ) ≤ 2 * (E : ℝ) := by
    exact_mod_cast (sum_le_sum fun j _ ↦ hw j).trans htot
  have cs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun j ↦ √(w j : ℝ))
  simp only [sq_sqrt (Nat.cast_nonneg _)] at cs
  exact cs.trans ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (mul_comm _ _))

namespace GameTree

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)]
variable {g : GameTree N X D H} {l : g.Labels} {pool : Bool} {name : ∀ i, D i → A}
variable {δ ε : ℝ} {E : Bool → ℕ}

lemma no_excess (hc : ∀ i, ∑ j, l.profile pool i j ≤ H)
    {q v} (hq : q ∈ g.U false) (hv : v ∈ g.U true) : g.gap q v = 0 := by
  refine gap_zero_of_singleton l pool (fun i ↦ ?_) hq hv
  let j : Fin H := ⟨H-1,Nat.sub_lt g.hh one_pos⟩
  have hm := excess (l.profile_pos pool i) (E := 0) (hc i) {j}
  rw [sum_singleton] at hm
  exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hm)

namespace Selection.Run
variable (a : g.allStages.Run l pool name T H δ 1)

lemma cap_roots (hc : ∀ i, ∑ j, l.profile pool i j ≤ H + E i) (ω : a.Ω) :
    (a.activeCounts ω).roots^2 ≤ 4 * capScore H E := by
  let z (i : Fin 2) := ∑ j, √(a.activeCounts ω i j : ℝ)
  have one (i : Fin 2) : (z i)^2 ≤ 2 * E (i == 1) * (min (E (i == 1)) H : ℕ) := by
    have hh : z i = ∑ j ∈ g.allStages.stages i, √(a.counts ω i j : ℝ) :=
      g.allStages.sum_retained i (fun j ↦ √(a.counts ω i j : ℝ))
    rw [hh]
    apply excess_roots (l.profile_pos pool (i == 1)) (hc _) (a.count_bound ω i)
    exact fun j hj ↦ l.active_two pool _ j.isLt (mem_filter.mp hj).2
  rw [Widths.roots, Fin.sum_univ_two]
  have h₀ : (z 0)^2 ≤ 2 * E false * (min (E false) H : ℕ) := one 0
  have h₁ : (z 1)^2 ≤ 2 * E true * (min (E true) H : ℕ) := one 1
  change (z 0 + z 1)^2 ≤ _
  unfold capScore
  nlinarith only [h₀, h₁, sq_nonneg (z 0 - z 1)]

theorem total_budgets (hc : ∀ i, ∑ j, l.profile pool i j ≤ H + E i) (he : 0 < ε)
    (hb : 8 * (gamma (confidence H T δ))^2 * capScore H E / ε^2 ≤ T ∨
      (ε ≤ 30 ∧ 8000 * (confidence H T δ)^2 * capScore H E / ε^2 ≤ T)) :
    a.accurate ε := by
  apply a.of_roots he (a.cap_roots hc)
  rcases hb with h|⟨h,hb⟩
  · left
    refine le_trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) h
    linarith only [mul_nonneg (sq_nonneg (gamma (confidence H T δ))) (capScore_nn H E)]
  · refine Or.inr ⟨h, ?_⟩
    convert hb using 1
    ring

end Selection.Run
end GameTree
end
end AdaptiveFTRL
