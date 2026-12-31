import Mathlib

/-!
# Keeping the outcome of a single test

Let L be a positive likelihood ratio under a probability law P. Splitting
the integral of −log L over an event and its complement gives a lower bound
by the relative entropy of the two induced Bernoulli laws. An event of
null probability contributes zero.
-/

namespace AdaptiveFTRL.BinaryInformation

open MeasureTheory Real
noncomputable section
set_option autoImplicit false

variable {X : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable (A : Set X) (L : X → ℝ)

lemma positive (h : ∀ x, 0 < L x) (hl : Integrable L P) (hp : 0 < P.real A) :
    0 < ∫ x in A, L x ∂P := by
  apply (integral_pos_iff_support_of_nonneg (fun x ↦ (h x).le) hl.integrableOn).mpr
  have eq : Function.support L = Set.univ := by ext x; simp [(h x).ne']
  rw [eq, Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  exact pos_iff_ne_zero.mpr ((measureReal_ne_zero_iff).mp hp.ne')

lemma on_event (h : ∀ x, 0 < L x) (hl : Integrable L P)
    (hi : Integrable (fun x ↦ -log (L x)) P) :
    P.real A * log (P.real A / ∫ x in A, L x ∂P) ≤ ∫ x in A, -log (L x) ∂P := by
  rcases (measureReal_nonneg (μ := P) (s := A)).eq_or_lt with e|p
  · rw [← e,zero_mul,setIntegral_measure_zero _ ((measureReal_eq_zero_iff).mp e.symm)]
  let q := ∫ x in A, L x ∂P
  let c := P.real A / q
  have hq : 0 < q := positive P A L h hl p
  have hc : 0 < c := div_pos p hq
  have hs (x) : log c + 1 - c * L x ≤ -log (L x) := by
    have b := log_le_sub_one_of_pos (mul_pos hc (h x))
    rw [log_mul hc.ne' (h x).ne'] at b
    linarith
  have hg : Integrable (fun x ↦ c * L x) (P.restrict A) := (hl.const_mul c).integrableOn
  have hle := integral_mono (μ := P.restrict A)
    ((integrable_const (log c + 1)).sub hg) hi.integrableOn hs
  have lb : (∫ x in A, log c + 1 - c * L x ∂P) ≤ ∫ x in A, -log (L x) ∂P := hle
  rw [integral_sub (integrable_const _) hg,setIntegral_const,smul_eq_mul,integral_const_mul] at lb
  have eq : c * (∫ x in A, L x ∂P) = P.real A := div_mul_cancel₀ _ hq.ne'
  rw [eq] at lb
  change P.real A * log c ≤ _
  linarith

def kl (p q : ℝ) := p * log (p/q) + (1-p)*log ((1-p)/(1-q))

theorem processing (ha : MeasurableSet A) (h : ∀ x, 0 < L x) (hl : Integrable L P)
    (hi : Integrable (fun x ↦ -log (L x)) P) (norm : ∫ x, L x ∂P = 1) :
    kl (P.real A) (∫ x in A, L x ∂P) ≤ ∫ x, -log (L x) ∂P := by
  have b := add_le_add (on_event P A L h hl hi) (on_event P Aᶜ L h hl hi)
  have c : (∫ x in Aᶜ, L x ∂P) = 1 - ∫ x in A, L x ∂P := by
    linarith [integral_add_compl ha hl]
  rw [c,measureReal_compl ha,probReal_univ,integral_add_compl ha hi] at b
  exact b

lemma term (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) (hq' : q ≤ 1) :
    p*log p ≤ p*log (p/q) := by
  rcases hp.eq_or_lt with e|l
  · simp [← e]
  rw [log_div l.ne' hq.ne']
  exact mul_le_mul_of_nonneg_left (by linarith [log_nonpos hq.le hq']) hp

theorem lower {p q δ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (related : 0 < p → 0 < q) (hu : q ≤ δ) (hd' : δ < 1) :
    p*log (1/δ) - log 2 ≤ kl p q := by
  have h₁ : p * log p + p * log (1/δ) ≤ p * log (p/q) := by
    rcases hp.eq_or_lt with e|l
    · simp [← e]
    have qpos := related l
    rw [log_div l.ne' qpos.ne', one_div, log_inv, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log qpos hu]) hp
  have h₂ := term (1-p) (1-q) (by linarith) (by linarith) (by linarith)
  have h₃ := Real.binEntropy_le_log_two (p := p)
  rw [Real.binEntropy,log_inv,log_inv] at h₃
  unfold kl
  linarith

end
end AdaptiveFTRL.BinaryInformation
