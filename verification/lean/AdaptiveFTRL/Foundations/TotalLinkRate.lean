import Mathlib

namespace AdaptiveFTRL.Foundations.TotalLinkRate
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Real

/- The confidence bound for the virtual-count variant. The displayed order bound holds with an explicit universal
   constant. In the small-error range the two outside coefficients of
   log(1/δ) are positive and independent of δ. The proof uses the actual
   integer ceiling in the upper bound. -/
theorem result (H D d ε ρ δ : ℝ) (_hd : 0 < d) (hD : d^2 ≤ D)
    (he : 0 < ε) (hsmall : ε ≤ d/16) (hr : 1 ≤ ρ) (hrH : ρ ≤ H)
    (hδ : 0 < δ) (hδ8 : δ ≤ 1/8) :
    let v := D/ε^2
    let u := max 2 v
    let k := 2^28 * u * log (8*ρ*u)
    let T := ⌈k * log (32*H*k/δ)⌉₊
    let A := log (8*ρ + ρ*v)
    let G := H*(8+v)
    0 < v/1536 ∧
    v/1536 * log (1/δ) ≤ D/(512*ε^2) * log (1/(4*δ)) ∧
    (T:ℝ) ≤ 2^34 * v * A * log (G/δ) ∧
    2^34 * v * A * log (G/δ) ≤ 2^34 * v * A * (1+log G) * log (1/δ) ∧
    0 < 2^34 * v * A * (1+log G) := by
  intro v u k T A G
  have v2 : 2 ≤ v := by
    apply (le_div_iff₀ (by positivity : 0 < ε^2)).mpr
    nlinarith [sq_nonneg (d - 16*ε),
      mul_nonneg (sub_nonneg.mpr hsmall) (by linarith : 0 ≤ d+16*ε)]
  have vp : 0 < v := by linarith
  have rp : 0 < ρ := by linarith
  have Hp : 0 < H := by linarith
  have Gp : 0 < G := by unfold G; positivity
  have δ1 : δ ≤ 1 := by linarith
  have ge8 : 8 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have last : 3 * log 2 ≤ log (1/δ) := by
    have q := log_le_log (by norm_num : (0:ℝ)<2^3)
      ((by norm_num : (2:ℝ)^3 ≤ 8).trans ge8)
    rw [log_pow] at q
    norm_num only [Nat.cast_ofNat] at q
    exact q
  have last1 : 1 ≤ log (1/δ) := by linarith [log_two_gt_d9]
  have low : log (1/δ) ≤ 3 * log (1/(4*δ)) := by
    rw [show 1/(4*δ) = (1/δ)/2^2 by ring,
      log_div (by positivity : 1/δ ≠ 0) (by positivity), log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  refine ⟨by positivity,?_,?_⟩
  · rw [show D/(512*ε^2) = v/512 by unfold v; ring]
    linarith only [mul_le_mul_of_nonneg_left low vp.le]
  let s := G/δ
  let a := 8*ρ + ρ*v
  let c := 8*ρ*v
  have a8 : 8 ≤ a := by unfold a; nlinarith
  have ag : a ≤ G := by unfold a G; nlinarith
  have gs : G ≤ s := (le_div_iff₀ hδ).mpr (mul_le_of_le_one_right Gp.le δ1)
  have s8 : 8 ≤ s := (a8.trans ag).trans gs
  have sp : 0 < s := by linarith
  have ap : 0 < a := by linarith
  have cp : 0 < c := by unfold c; positivity
  have c8 : 8 ≤ c := by unfold c; nlinarith
  have large (x : ℝ) (hx : 8 ≤ x) : 1 ≤ log x := by
    have q := log_le_log (by norm_num : (0:ℝ)<2^2)
      (by norm_num; linarith : (2:ℝ)^2 ≤ x)
    rw [log_pow] at q
    norm_num at q
    linarith [log_two_gt_d9]
  have A1 : 1 ≤ A := large _ a8
  have C1 := large _ c8
  have S1 := large _ s8
  have G1 := large _ (a8.trans ag)
  have ca : c ≤ 8*a := by unfold c a; linarith
  have L : log c ≤ 2*A := by
    have q := log_le_log cp (ca.trans (by nlinarith : 8*a ≤ a^2))
    rw [log_pow] at q
    norm_num at q
    exact q
  have ls : log c ≤ 8*s := by
    linarith only [log_le_sub_one_of_pos cp,ca,ag,gs]
  have keq : k = 2^28 * v * log c := by
    unfold k u
    rw [max_eq_right v2]
  have k2 : 2 ≤ k := by
    rw [keq]
    nlinarith
  have kp : 0 < k := by linarith
  have p : 0 < 32*H*k/δ := by positivity
  have lt1 : 1 ≤ 32*H*k/δ := by
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  have fv : H*v/δ ≤ s := div_le_div_of_nonneg_right (by unfold G; linarith) hδ.le
  have s14 : 32*H*k/δ ≤ s^14 := by
    calc
      _ = 2^33 * (H*v/δ * log c) := by rw [keq]; ring
      _ ≤ 2^33 * (s * (8*s)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul fv ls (by linarith) sp.le
      _ = 8^12 * s^2 := by ring
      _ ≤ s^12 * s^2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) s8 12) (sq_nonneg _)
      _ = s^14 := by ring
  have log14 : log (32*H*k/δ) ≤ 14*log s := by
    have q := log_le_log p s14
    rw [log_pow] at q
    norm_num at q
    exact q
  have ka : k ≤ 2^29 * v * A := by
    rw [keq]
    linarith only [mul_le_mul_of_nonneg_left L vp.le]
  have B : 1 ≤ v*A := one_le_mul_of_one_le_of_one_le (by linarith) A1
  have lpos := log_nonneg lt1
  have high : (T:ℝ) ≤ 2^34 * v * A * log s := by
    have t : (T:ℝ) < k * log (32*H*k/δ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have w := mul_le_mul ka log14 lpos (by linarith)
    have b := one_le_mul_of_one_le_of_one_le B S1
    linarith only [t,w,b]
  refine ⟨high,?_,?_⟩
  · rw [show G/δ = G * (1/δ) by ring, log_mul Gp.ne' (by positivity),
      mul_assoc (2^34*v*A) (1+log G) (log (1/δ))]
    have q : log G + log (1/δ) ≤ (1+log G) * log (1/δ) := by nlinarith
    have hA : 0 < A := by linarith
    exact mul_le_mul_of_nonneg_left q (by positivity)
  · have : 0 < A := by linarith
    have : 0 < 1+log G := by linarith
    positivity

end AdaptiveFTRL.Foundations.TotalLinkRate
