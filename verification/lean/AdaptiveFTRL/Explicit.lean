import AdaptiveFTRL.LogBudget

/-!
# Sufficient fixed episode budgets

For the profile score, `B = max 1 (Φ / ε²)`. For unknown trees without a profile,
`B = max 1 (HC / ε²)`. The confidence-tuned budget has one factor of the confidence
logarithm, and two factors of a logarithm that only sees confidence through that first one.
-/

namespace AdaptiveFTRL.Budget

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {H T : ℕ} {B δ ε C : ℝ}

namespace Valid
variable (a : Valid H B δ)
include a

lemma coarse_range : 0 < coarse H B δ ∧
    2^40 * B * (factor H B δ)^6 ≤ (coarse H B δ : ℝ) ∧
    (coarse H B δ : ℝ) ≤ 2^41 * B * (factor H B δ)^6 :=
  episode_range a.hb (one_le_pow₀ (by linarith only [a.large]))

lemma coarse_suffices (hd : δ < 1) :
    let T := coarse H B δ
    24 * (gamma (confidence H T δ))^2 * (factor H B δ)^2 * B ≤ (T : ℝ) := by
  intro T
  let I := confidence H T δ
  let l := factor H B δ
  have hi : 3 < I := (confidence_lower a.hh a.coarse_range.1 a.hd hd).1
  have hi' : I ≤ 40 * l := a.index_bound a.coarse_range.1 a.coarse_range.2.2
  have hh : gamma I ≤ 47 * (40*l)^2 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ I) hi' 2
    unfold gamma
    nlinarith only [hi,h]
  have hp : 0 ≤ gamma I := by
    have : 0 < I := by linarith
    unfold gamma
    positivity
  have hsq := pow_le_pow_left₀ hp hh 2
  have hb := a.bp
  change 24 * (gamma I)^2 * l^2 * B ≤ _
  refine le_trans ?_ a.coarse_range.2.1
  change _ ≤ 2^40 * B * l^6
  linarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ l^2 * B by positivity),
    show 0 ≤ B * l^6 by positivity]

lemma profile_suffices (hd : δ < 1) (hc : C / ε^2 ≤ B) :
    let T := coarse H B δ
    8 * (gamma (confidence H T δ))^2 * (harmonicSum H)^2 * C / ε^2 ≤ (T : ℝ) := by
  intro T
  rw [mul_div_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left hc (by positivity)) ?_
  have hh := pow_le_pow_left₀ (show 0 ≤ harmonicSum H by unfold harmonicSum; positivity)
    a.harmonic 2
  refine le_trans ?_ (a.coarse_suffices hd)
  have hb := a.bp
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hh
      (sq_nonneg _) (by positivity)) hb.le

lemma standard_range : 0 < standard H B δ ∧
    2^40 * B * (factor H B δ)^2 ≤ (standard H B δ : ℝ) ∧
    (standard H B δ : ℝ) ≤ 2^41 * B * (factor H B δ)^2 :=
  episode_range a.hb (one_le_pow₀ (by linarith only [a.large]))

lemma standard_suffices (hd : δ < 1) (hc : H * C / ε^2 ≤ B) :
    let T := standard H B δ
    4000 * (confidence H T δ)^2 * H * C / ε^2 ≤ (T : ℝ) := by
  intro T
  have hb := a.bp
  have hu : (T : ℝ) ≤ 2^41 * B * (factor H B δ)^6 :=
    a.standard_range.2.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith only [a.large]) (by decide)) (by positivity))
  have hi : 0 < confidence H T δ := lt_trans (by norm_num)
    (confidence_lower a.hh a.standard_range.1 a.hd hd).1
  have hs := pow_le_pow_left₀ hi.le (a.index_bound a.standard_range.1 hu) 2
  rw [mul_assoc _ (H : ℝ) C, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans (le_trans ?_ a.standard_range.2.1)
  linarith only [mul_le_mul_of_nonneg_right hs hb.le,
    show 0 ≤ B * (factor H B δ)^2 by positivity]

lemma linear_range : 0 < linear H B δ ∧
    2^40 * B * (factor H B δ * (second H B δ)^2) ≤ (linear H B δ : ℝ) ∧
    (linear H B δ : ℝ) ≤ 2^41 * B * (factor H B δ * (second H B δ)^2) :=
  episode_range a.hb a.linear_factor.1

lemma linear_suffices (hd : δ < 1) (hc : H * C / ε^2 ≤ B) :
    let T := linear H B δ
    1800 * confidence H T δ * (logBudget T)^2 * H * C / ε^2 ≤ (T : ℝ) := by
  intro T
  have hi : 0 < confidence H T δ := lt_trans (by norm_num)
    (confidence_lower a.hh a.linear_range.1 a.hd hd).1
  have hh : 0 < factor H B δ := by linarith only [a.large]
  have hb := a.bp
  have hs := pow_le_pow_left₀ (show 0 ≤ logBudget T by linarith only [logBudget_one T])
    a.linear_logs.2.2 2
  have h := mul_le_mul a.linear_logs.2.1 hs (sq_nonneg _) (by positivity)
  rw [mul_assoc _ (H : ℝ) C, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans (le_trans ?_ a.linear_range.2.1)
  linarith only [mul_le_mul_of_nonneg_right h hb.le,
    show 0 ≤ B * factor H B δ * (second H B δ)^2 by positivity]

end Valid
end
end AdaptiveFTRL.Budget
