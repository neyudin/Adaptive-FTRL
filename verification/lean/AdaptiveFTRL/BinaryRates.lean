import AdaptiveFTRL.Comparator
import AdaptiveFTRL.Foundations.Binary
import AdaptiveFTRL.CapMinimax

/-!
# A single binary choice

The prescribed learning parameter at budget H² is bounded above and below by
explicit multiples of √H. The lower bound on the gap is pathwise. The comparison
class has excess budgets one and zero and hence a total score of one.
-/

namespace AdaptiveFTRL.Chain

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {H T : ℕ} {δ η γ Δ : ℝ}

def fixed (δ : ℝ) := log (6/δ) + 2*log 2

lemma fixed_positive (hd : 0 < δ) (hd' : δ < 1) : 0 < fixed δ := by
  unfold fixed
  have := log_pos (show (1:ℝ)<6/δ by rw [lt_div_iff₀ hd]; linarith)
  have := log_pos (show (1:ℝ)<2 by norm_num)
  positivity

lemma log_ratio (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1) :
    log 2 * epochs (H^2) ≤ iota (H+1) (H^2) δ ∧
    iota (H+1) (H^2) δ ≤ fixed δ * epochs (H^2) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hp : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have h1 : (1:ℝ) ≤ (H:ℝ)^2 := one_le_pow₀ hp
  have hs : 0 < (H:ℝ) := by linarith
  have low : 2 * (1+(H:ℝ)^2) ≤ 3 * ((H:ℝ)+1) * H^2 / δ := by
    rw [le_div_iff₀ hd]
    have aux : (H:ℝ)^2 ≤ H * (H:ℝ)^2 := le_mul_of_one_le_left (by positivity) hp
    nlinarith only [h1,aux,mul_le_mul_of_nonneg_left hd'.le
      (show 0 ≤ 2*(1+(H:ℝ)^2) by positivity)]
  have up : 3 * ((H:ℝ)+1) * H^2 / δ ≤ 6/δ * (1+(H:ℝ)^2)^2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd]
    have := mul_le_mul_of_nonneg_right (show (H:ℝ) ≤ (H:ℝ)^2 by nlinarith) (sq_nonneg (H:ℝ))
    nlinarith only [this,h1,sq_nonneg ((H:ℝ)^2)]
  have a := log_le_log (by positivity) low
  have b := log_le_log (by positivity) up
  rw [log_mul (by norm_num) (by positivity)] at a
  rw [log_mul (by positivity) (by positivity),log_pow] at b
  have hv : 1 ≤ epochs (H^2) := by
    exact le_add_of_nonneg_right (div_nonneg
      (log_nonneg (by simp : (1:ℝ) ≤ 1+((H^2:ℕ):ℝ))) hl.le)
  have eq : log 2 * epochs (H^2) = log 2 + log (1+(H:ℝ)^2) := by
    unfold epochs
    rw [Nat.cast_pow,mul_add,mul_one,mul_div_cancel₀ _ hl.ne']
  unfold iota fixed
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  norm_num at b
  exact ⟨eq.trans_le a,by
    have := log_pos (show (1:ℝ)<6/δ by rw [lt_div_iff₀ hd]; linarith)
    linarith only [b,hl,eq,mul_le_mul_of_nonneg_left hv this.le]⟩

lemma binary_eta (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1) :
    √(2 * log 2) * √H ≤ eta (H+1) (H^2) δ ∧
    eta (H+1) (H^2) δ ≤ 2*√(fixed δ) * √H := by
  have hv := epochs_pos (H^2)
  obtain ⟨a,b⟩ := log_ratio hh hd hd'
  have hp := fixed_positive hd hd'
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have one : (1:ℝ) ≤ H := by exact_mod_cast hh
  have ord : (H:ℝ)+1 ≤ 2*H := by linarith
  have hi := iota_pos (Nat.succ_pos H) (pow_pos hh 2) hd hd'
  let x := iota (H+1) (H^2) δ * (H:ℝ)^2 / (epochs (H^2)*((H:ℝ)+1))
  have eq : eta (H+1) (H^2) δ ^2 = 4*x := by
    unfold eta
    rw [mul_pow,sq_sqrt (by positivity),Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    norm_num [x]
  have p := eta_pos (Nat.succ_pos H) (pow_pos hh 2) hd hd'
  constructor
  · apply le_of_sq_le_sq _ p.le
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),eq,mul_comm 4,← div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (H:ℝ)),
      mul_le_mul_of_nonneg_left ord (show 0 ≤ log 2 * epochs (H^2)*H by positivity)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hp.le,sq_sqrt (by positivity),eq]
    have hu : x ≤ fixed δ * H := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (H:ℝ)),
        show 0 ≤ fixed δ * epochs (H^2)*H by positivity]
    linarith


def hard (η : ℝ) := min 1 (1/(2*η))

lemma hard_valid (hp : 0 < η) : 0 < hard η ∧ hard η ≤ 1 ∧ 2*η*hard η ≤ 1 := by
  unfold hard
  exact ⟨lt_min zero_lt_one (by positivity),min_le_left _ _,by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)⟩

lemma binary_constant (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1) :
    let e := eta (H+1) (H^2) δ
    1 / ((1+4*√(fixed δ))*(1+exp 1)) / √H ≤ hard e / (1+exp (2*e*hard e)) := by
  intro e
  have p : 0 < e := eta_pos (Nat.succ_pos H) (pow_pos hh 2) hd hd'
  have hp := hard_valid p
  have h1 : 1 ≤ √H := Real.one_le_sqrt.mpr (by exact_mod_cast hh)
  have lt : 0 < √H := by positivity
  have hf := fixed_positive hd hd'
  have b : 1 / ((1+4*√(fixed δ))*√H) ≤ hard e := by
    unfold hard
    refine le_min ((div_le_one (by positivity)).mpr ?_)
      (one_div_le_one_div_of_le (by positivity) ?_)
    · nlinarith [mul_nonneg (sqrt_nonneg (fixed δ)) lt.le]
    · linarith only [(binary_eta hh hd hd').2,lt]
  rw [show 1 / ((1+4*√(fixed δ))*(1+exp 1)) / √H =
    1 / ((1+4*√(fixed δ))*√H) / (1+exp 1) by field_simp]
  exact div_le_div₀ hp.1.le b (by positivity) (add_le_add_right (Real.exp_le_exp.mpr hp.2.2) _)

def binaryBudget (i : Bool) := if i then 0 else (1:ℕ)

lemma binary_score (hh : 0 < H) :
    capScore H binaryBudget = 1 ∧ Learning.window H binaryBudget = 1 := by
  simp [capScore,binaryBudget,Learning.window,Learning.excessMax]
  exact hh


/-- The end of the binary example, with an explicit constant independent of H. -/
theorem binary_path (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1) (hg : 0 < γ)
    (p m₀ m₁ L : ℕ → ℝ) (hit : ℕ → Bool)
    (init₀ : m₀ 0 = 0) (init₁ : m₁ 0 = 0) (initL : L 0 = 0) :
    let T := H^2
    let η := eta (H+1) T δ
    let Δ := hard η
    (∀ t < T, p t ∈ Set.Icc (0:ℝ) 1) →
    (∀ t < T, m₀ (t+1) = m₀ t + (if hit t then 0 else 1 / (1-p t + γ / (1+m₀ t)))) →
    (∀ t < T, m₁ (t+1) = m₁ t + (if hit t then 1 / (p t + γ/(1+m₁ t)) else 0)) →
    (∀ t < T, L (t+1) = L t + (if hit t then Δ / (p t + γ/(1+m₁ t)) else 0)) →
    (∀ t < T, ∀ u ∈ Set.Icc (0:ℝ) 1,
      let b := (1+(m₀ t+m₁ t)/2)/η
      let F := fun r : ℝ => r*L t + b*(r*log (2*r)+(1-r)*log (2*(1-r)))
      F (p t) ≤ F u) →
    1 / ((1+4*√(fixed δ))*(1+exp 1)) / √H ≤ Δ * ((∑ t ∈ range T, p t) / T) := by
  intro T η Δ hp h₀ h₁ hL hmin
  have ht : 0 < T := pow_pos hh _
  have hη := eta_pos (Nat.succ_pos H) ht hd hd'
  exact (binary_constant hh hd hd').trans (Foundations.Binary.result T η γ Δ ht hη hg
    (hard_valid hη).1 p m₀ m₁ L hit init₀ init₁ initL hp h₀ h₁ hL hmin)

open Learning

theorem binary_comparison (hh : 0 < H) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    let T := H^2
    let B := 3 * gamma (confidence H T δ)
    PrivateOK H false false (caps binaryBudget) (B/H) δ T ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 →
      FullOK H false false (caps binaryBudget) ε δ T →
      √(log (1/(4*δ))/512) / H ≤ ε := by
  intro T B
  have ht : 0 < T := pow_pos hh 2
  have hd1 : δ < 1 := by linarith
  have hp : 0 < confidence H T δ :=
    lt_trans (by norm_num) (confidence_lower hh ht hd hd1).1
  have bp : 0 < B := by unfold B gamma; positivity
  have hreal : 0 < (H:ℝ) := by exact_mod_cast hh
  refine ⟨total_upper hh ht (by positivity) hd hd1 (E := binaryBudget) (fun _ h ↦ h)
    (Or.inl ?_), ?_⟩
  · rw [(binary_score hh).1,div_le_iff₀ (by positivity),Nat.cast_pow,div_pow]
    unfold B
    field_simp
    nlinarith [sq_nonneg (gamma (confidence H T δ))]
  intro ε he he' ok
  have low := (ok.total_lower hh (by decide) he hd hd').2.2.1
  rw [(binary_score hh).1,(binary_score hh).2,Nat.cast_one] at low
  specialize low he'
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),Nat.cast_pow] at low
  rw [div_le_iff₀ hreal,sqrt_le_iff]
  exact ⟨by positivity,by linarith⟩

end
end AdaptiveFTRL.Chain
