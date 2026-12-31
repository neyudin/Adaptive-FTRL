import Mathlib

/-!
# Interpolation between budgets in Appendix H.2

Between two observations we join the points in log budget and log gap.
The time estimate keeps the time per episode fixed at its measured value
for the larger budget. Neither interpolation is a convergence guarantee.
-/

namespace AdaptiveFTRL.Estimates

open Real Set
noncomputable section
set_option autoImplicit false

def fraction (large goal small : ℝ) := log (large / goal) / log (large / small)

def interpolated (a b large goal small : ℝ) :=
  a * (b / a) ^ fraction large goal small

variable {large goal small a b : ℝ} (hs : 0 < small) (hg : small < goal) (hl : goal < large)

include hs hg hl

lemma log_fraction : fraction large goal small ∈ Ioo (0:ℝ) 1 ∧
    (1 - fraction large goal small) * log large + fraction large goal small * log small =
      log goal := by
  have p := hs.trans hg
  have q := p.trans hl
  have d := log_lt_log p hl
  have e := log_lt_log hs hg
  rw [fraction,log_div q.ne' p.ne',log_div q.ne' hs.ne']
  have h : 0 < log large - log small := sub_pos.mpr (e.trans d)
  refine ⟨⟨div_pos (sub_pos.mpr d) h,(div_lt_one h).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

theorem log_budget (ha : 0 < a) (hb : a < b) :
    let t := interpolated a b large goal small
    t ∈ Ioo a b ∧ ∀ r : ℝ,
      (1-r)*log large + r*log small = log goal →
      log t = (1-r)*log a + r*log b := by
  intro t
  let s := fraction large goal small
  obtain ⟨⟨h0,h1⟩,h⟩ := log_fraction hs hg hl
  have hp : 0 < b := ha.trans hb
  have ht : 0 < t := by unfold t interpolated; positivity
  have eq : log t = (1-s)*log a + s*log b := by
    rw [show t = a * (b/a)^s from rfl,log_mul ha.ne' (by positivity),
      log_rpow (div_pos hp ha),log_div hp.ne' ha.ne']
    ring
  have ls := log_lt_log ha hb
  change 0 < s at h0
  change s < 1 at h1
  constructor
  · rw [Set.mem_Ioo,← log_lt_log_iff ha ht,← log_lt_log_iff ht hp,eq]
    constructor <;> nlinarith
  · intro r hr
    have diff := log_lt_log hs (hg.trans hl)
    have hsr : (s-r) * (log large - log small) = 0 := by
      unfold s
      linarith
    rw [← sub_eq_zero.mp ((mul_eq_zero.mp hsr).resolve_right (sub_pos.mpr diff).ne')]
    exact eq

/-- The two budgets differ by one decade in Table 4. -/
theorem decade :
    let s := fraction large goal small
    interpolated (10^7) (10^8) large goal small = (10:ℝ) ^ (7+s) ∧
    interpolated (10^7) (10^8) large goal small ∈ Ioo (10^7) (10^8) := by
  intro s
  refine ⟨?_,(log_budget hs hg hl (by norm_num : (0:ℝ) < 10^7)
    (by norm_num : (10:ℝ)^7 < 10^8)).1⟩
  rw [interpolated,rpow_add (by norm_num : (0:ℝ)<10)]
  norm_num [s]

omit hs hg hl in
theorem time_ratio (t seconds baseline : ℝ) (ht : 0 < t) (hv : 0 < seconds) :
    baseline / (t * seconds / 10^8) = (baseline / (seconds / 10^8)) / t := by
  field_simp

end
end AdaptiveFTRL.Estimates
