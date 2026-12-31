import AdaptiveFTRL.Readiness
import AdaptiveFTRL.Branching

/-!
# Removing the implicit dependence on the episode budget

The manuscript gives sufficient conditions in which the confidence logarithm still contains
the number of episodes. We give explicit integer witnesses. The numerical constants in these
witnesses are deliberately loose. The sharper implicit thresholds remain available.
-/

namespace AdaptiveFTRL.Budget

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {H T : ℕ} {B δ L F : ℝ}

lemma harmonic_le (H : ℕ) : harmonicSum H ≤ 1 + log H := by
  simpa [harmonicSum, harmonic, one_div] using harmonic_le_one_add_log H

def factor (H : ℕ) (B δ : ℝ) := log (288 * (H : ℝ) * B / δ)

structure Valid (H : ℕ) (B δ : ℝ) : Prop where
  hh : 0 < H
  hb : 1 ≤ B
  hd : 0 < δ
  hd' : δ ≤ 1

namespace Valid
variable (a : Valid H B δ)
include a

lemma bp : 0 < B := lt_of_lt_of_le one_pos a.hb

lemma lower : 5 + log H + log B ≤ factor H B δ := by
  have h := a.hh
  have b := a.bp
  have hlo : 5 ≤ log (288 : ℝ) := by
    have he := log_le_log (show (0 : ℝ)<2^8 by norm_num)
      (show (2:ℝ)^8 ≤ 288 by norm_num)
    rw [log_pow] at he
    push_cast at he
    linarith only [he, log_two_gt_d9]
  have hδ := log_nonpos a.hd.le a.hd'
  rw [factor, log_div (by positivity) a.hd.ne', log_mul (by positivity) b.ne',
    log_mul (by norm_num) (by positivity)]
  linarith only [hlo,hδ]

lemma large : 5 ≤ factor H B δ := by
  have h : (1 : ℝ) ≤ H := by exact_mod_cast a.hh
  linarith only [a.lower, log_nonneg h, log_nonneg a.hb]

lemma harmonic : harmonicSum H ≤ factor H B δ := by
  linarith only [harmonic_le H, a.lower, log_nonneg a.hb]

lemma base : log B ≤ factor H B δ := by
  have h : (1 : ℝ) ≤ H := by exact_mod_cast a.hh
  linarith only [a.lower, log_nonneg h]

lemma index_bound (ht : 0 < T) (h : (T : ℝ) ≤ 2^41 * B * (factor H B δ)^6) :
    confidence H T δ ≤ 40 * factor H B δ := by
  have hb := a.bp
  have hh := a.hh
  have hd := a.hd
  have hl := a.large
  have hp : 0 < factor H B δ := by linarith
  have ht' : log T ≤ 18 * factor H B δ := by
    have hx := log_le_log (by positivity) h
    rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) hb.ne',
      log_pow] at hx
    push_cast at hx
    linarith only [hx, hl, a.base, log_two_lt_d9, log_le_sub_one_of_pos hp]
  refine (Epoch.confidence_upper hh ht hd).trans ?_
  have hbase : log (288 * (H : ℝ) / δ) ≤ factor H B δ :=
    log_le_log (by positivity) (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) a.hb) hd.le)
  rw [show 288 * (H : ℝ) * T^2 / δ = 288 * H / δ * (T : ℝ)^2 by ring,
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  linarith only [hl,ht',hbase]

end Valid

def episodes (B L : ℝ) : ℕ := ⌈(2 : ℝ)^40 * B * L⌉₊

lemma episode_range (hb : 1 ≤ B) (hl : 1 ≤ L) :
    0 < episodes B L ∧ 2^40 * B * L ≤ (episodes B L : ℝ) ∧
      (episodes B L : ℝ) ≤ 2^41 * B * L := by
  let k := 2^40 * B * L
  have hk : 1 ≤ k := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hb) hl
  have low : k ≤ (episodes B L : ℝ) := Nat.le_ceil _
  have h1 := hk.trans low
  have ht : 0 < (episodes B L : ℝ) := by linarith
  have upper : (episodes B L : ℝ) < k + 1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨by exact_mod_cast ht, low, by unfold k at *; linarith⟩

def coarse (H : ℕ) (B δ : ℝ) := episodes B ((factor H B δ)^6)

def standard (H : ℕ) (B δ : ℝ) := episodes B ((factor H B δ)^2)

def second (H : ℕ) (B δ : ℝ) := factor H (B * factor H B δ) 1

def linear (H : ℕ) (B δ : ℝ) := episodes B (factor H B δ * (second H B δ)^2)

namespace Valid
variable (a : Valid H B δ)
include a

lemma second_valid : Valid H (B * factor H B δ) 1 :=
  ⟨a.hh, one_le_mul_of_one_le_of_one_le a.hb (by linarith only [a.large]), one_pos, le_rfl⟩

lemma second_upper : second H B δ ≤ 2 * factor H B δ := by
  have hb := a.bp
  have hh := a.hh
  have hd := a.hd
  have hl : 0 < factor H B δ := by linarith only [a.large]
  have h : log (288 * (H : ℝ) * B) ≤ factor H B δ :=
    log_le_log (by positivity) (le_div_self (by positivity) hd a.hd')
  rw [second, factor, div_one, ← mul_assoc, log_mul (by positivity) hl.ne']
  linarith only [h, log_le_sub_one_of_pos hl]

lemma linear_factor :
    1 ≤ factor H B δ * (second H B δ)^2 ∧
    factor H B δ * (second H B δ)^2 ≤ (factor H B δ)^6 := by
  let l := factor H B δ
  have hl : 5 ≤ l := a.large
  have hf : 5 ≤ second H B δ := a.second_valid.large
  have hs := a.second_upper
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith only [a.large])
    (one_le_pow₀ (by linarith)), ?_⟩
  have hl' : 0 < l := by linarith
  have hle : (second H B δ)^2 ≤ (2 * l)^2 :=
    pow_le_pow_left₀ (by linarith) hs _
  have h4 : 4 ≤ l^3 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hl 3]
  change l * (second H B δ)^2 ≤ l^6
  linarith only [mul_le_mul_of_nonneg_left hle hl'.le,
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ l^3 by positivity)]

lemma linear_logs :
    let T := linear H B δ
    0 < T ∧ confidence H T δ ≤ 40 * factor H B δ ∧ logBudget T ≤ 15 * second H B δ := by
  intro T
  obtain ⟨ht,_,ub⟩ := episode_range a.hb a.linear_factor.1
  refine ⟨ht, a.index_bound ht (ub.trans
    (mul_le_mul_of_nonneg_left a.linear_factor.2 (by have := a.bp; positivity))), ?_⟩
  have h1 : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have hf : 5 ≤ second H B δ := a.second_valid.large
  have hf' : 0 < second H B δ := by linarith
  have hb : 0 < B * factor H B δ := a.second_valid.bp
  have he : (T : ℝ) ≤ 2^41 * (B * factor H B δ) * (second H B δ)^2 :=
    ub.trans_eq (by ring)
  have hx := log_le_log (by linarith : 0 < (T : ℝ)) he
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) hb.ne',
    log_pow] at hx
  push_cast at hx
  have h2 : log (B * factor H B δ) ≤ second H B δ := a.second_valid.base
  refine (log_le_log (by positivity) (show 5 + 4 * (T : ℝ) ≤ 9 * T by linarith)).trans ?_
  rw [log_mul (by norm_num) (by linarith)]
  linarith only [hx, hf, h2, log_two_lt_d9, log_le_sub_one_of_pos hf',
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]

end Valid
end
end AdaptiveFTRL.Budget
