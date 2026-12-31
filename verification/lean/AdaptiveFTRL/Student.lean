import AdaptiveFTRL.Estimates

/-!
# Critical values for the intervals in Appendix H

The samples contain three or five observations. For two and four degrees
of freedom, integrating the Student density over a symmetric interval
gives a closed form. Rational bounds for the corresponding critical values
suffice to check the reported rounding without a numerical inverse CDF.
-/

namespace AdaptiveFTRL.Estimates.Student

open Real Set
noncomputable section
set_option autoImplicit false

def z (m x : ℝ) := x / √(x^2 + m)

def density₂ (x : ℝ) := 1 / (√(x^2 + 2))^3
def density₄ (x : ℝ) := 12 / (√(x^2 + 4))^5

def mass₂ (x : ℝ) := z 2 x
def mass₄ (x : ℝ) := (3 * z 4 x - (z 4 x)^3) / 2

lemma z_diff {m : ℝ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (z m) (m / (√(x^2 + m))^3) x := by
  have hp : 0 < x^2 + m := by positivity
  have hq : 0 < √(x^2 + m) := by positivity
  have h := (((hasDerivAt_id' x).pow 2).add_const m).sqrt hp.ne'
  convert! (hasDerivAt_id' x).div h hq.ne' using 1
  norm_num [Pi.pow_apply]
  field_simp
  rw [sq_sqrt hp.le]
  ring

lemma diff₂ (x : ℝ) : HasDerivAt mass₂ (2 * density₂ x) x := by
  convert! z_diff (m := 2) (by norm_num) x using 1
  unfold density₂
  ring

lemma diff₄ (x : ℝ) : HasDerivAt mass₄ (2 * density₄ x) x := by
  have h := z_diff (m := 4) (by norm_num) x
  convert! ((h.const_mul 3).sub (h.pow 3)).div_const 2 using 1
  unfold z density₄
  have hp : 0 < x^2 + 4 := by positivity
  have hq : 0 < √(x^2 + 4) := by positivity
  norm_num [Pi.pow_apply]
  field_simp
  rw [sq_sqrt hp.le]
  ring

lemma integral {p F : ℝ → ℝ} (hp : Continuous p)
    (hd : ∀ x, HasDerivAt F (2 * p x) x) (hodd : ∀ x, F (-x) = - F x) (a : ℝ) :
    ∫ x in (-a)..a, p x = F a := by
  have h : (∫ x in (-a)..a, p x) = F a / 2 - F (-a) / 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ F t / 2)
      (fun x _ ↦ ?_) (hp.intervalIntegrable _ _)
    simpa using (hd x).div_const 2
  rw [h, hodd]
  ring

theorem central₂ (a : ℝ) : ∫ x in (-a)..a, density₂ x = mass₂ a := by
  refine integral ?_ diff₂ (fun x ↦ ?_) a
  · unfold density₂
    fun_prop (disch := intro x; positivity)
  · simp [mass₂,z,neg_div]

theorem central₄ (a : ℝ) : ∫ x in (-a)..a, density₄ x = mass₄ a := by
  refine integral ?_ diff₄ (fun x ↦ ?_) a
  · unfold density₄
    fun_prop (disch := intro x; positivity)
  · simp only [mass₄,z,neg_sq]
    ring

lemma increasing₂ : StrictMono mass₂ := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(diff₂ x).deriv]
  unfold density₂
  positivity

lemma increasing₄ : StrictMono mass₄ := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(diff₄ x).deriv]
  unfold density₄
  positivity

lemma square₂ (x : ℝ) : (mass₂ x)^2 = x^2 / (x^2 + 2) := by
  rw [mass₂,z,div_pow,sq_sqrt (by positivity)]

lemma square₄ (x : ℝ) : (mass₄ x)^2 = x^2 * (x^2 + 6)^2 / (x^2 + 4)^3 := by
  have hz : (z 4 x)^2 = x^2 / (x^2 + 4) := by rw [z,div_pow,sq_sqrt (by positivity)]
  rw [mass₄,show 3 * z 4 x - (z 4 x)^3 = z 4 x * (3 - (z 4 x)^2) by ring,
    div_pow,mul_pow,hz]
  have h : 0 < x^2 + 4 := by positivity
  field_simp
  ring

/-- The interval is stated in decimal notation, with exact rational endpoints. -/
def encloses (p : ℝ → ℝ) (l u : ℝ) :=
  ∃ q ∈ Ioo l u, ∀ a : ℝ, (∫ x in (-a)..a, p x) = 19/20 ↔ a = q

lemma bracket {p F : ℝ → ℝ} {l u : ℝ}
    (h : ∀ a, (∫ x in (-a)..a, p x) = F a) (hc : Continuous F)
    (h0 : F 0 = 0) (inc : StrictMono F) (lo : 0 ≤ l) (lu : l ≤ u)
    (hl : (F l)^2 < (19/20)^2) (hu : (19/20)^2 < (F u)^2) :
    encloses p l u := by
  have x : F l < 19 / 20 := by nlinarith
  have y : 19 / 20 < F u := by nlinarith [inc.monotone (lo.trans lu)]
  obtain ⟨q,hq,eq⟩ := intermediate_value_Icc lu hc.continuousOn
    (show (19:ℝ)/20 ∈ Icc (F l) (F u) from ⟨x.le,y.le⟩)
  refine ⟨q, ⟨inc.lt_iff_lt.mp (eq.symm ▸ x), inc.lt_iff_lt.mp (eq.symm ▸ y)⟩, ?_⟩
  intro a
  rw [h,← eq,inc.injective.eq_iff]

theorem three_seeds : encloses density₂ 4.302652729749 4.302652729750 := by
  apply bracket central₂ (continuous_iff_continuousAt.mpr
    fun x ↦ (diff₂ x).continuousAt) (by simp [mass₂,z]) increasing₂ <;>
    norm_num [square₂]

theorem five_seeds : encloses density₄ 2.776445105197 2.776445105198 := by
  apply bracket central₄ (continuous_iff_continuousAt.mpr
    fun x ↦ (diff₄ x).continuousAt) (by simp [mass₄,z]) increasing₄ <;>
    norm_num [square₄]

open Filter Topology MeasureTheory

lemma z_limit {m : ℝ} (hm : 0 < m) : Tendsto (z m) atTop (𝓝 1) := by
  have t : Tendsto (fun x : ℝ ↦ m / x^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have u : Tendsto (fun x : ℝ ↦ 1 / √(1 + m / x^2)) atTop (𝓝 1) := by
    convert! (tendsto_const_nhds (x := (1:ℝ))).div
      ((t.const_add 1).sqrt) (by norm_num) using 2
    norm_num
  apply u.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [z,show 1+m/x^2 = (x^2 + m) / x^2 by field_simp, sqrt_div (by positivity),
    sqrt_sq hx.le,div_div_eq_mul_div,one_mul]

lemma distribution {p : ℝ → ℝ} (hp : Continuous p) (hn : ∀ x, 0 ≤ p x)
    (ht : Tendsto (fun a : ℝ ↦ ∫ x in (-a)..a, p x) atTop (𝓝 1)) :
    Integrable p ∧ ∫ x, p x = 1 := by
  have ha : Tendsto (fun x : ℝ ↦ -x) atTop atBot := tendsto_neg_atTop_atBot
  have hb : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  have hi : Integrable p := integrable_of_intervalIntegral_norm_tendsto 1
    (fun i ↦ hp.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ha hb (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using ht)
  exact ⟨hi,tendsto_nhds_unique (intervalIntegral_tendsto_integral hi ha hb) ht⟩

theorem normalized₂ : Integrable density₂ ∧ ∫ x, density₂ x = 1 := by
  apply distribution
  · unfold density₂
    fun_prop (disch := intro x; positivity)
  · intro x
    unfold density₂
    positivity
  · simp only [central₂]
    exact z_limit (by norm_num : (0:ℝ)<2)

theorem normalized₄ : Integrable density₄ ∧ ∫ x, density₄ x = 1 := by
  apply distribution
  · unfold density₄
    fun_prop (disch := intro x; positivity)
  · intro x
    unfold density₄
    positivity
  · simp only [central₄, mass₄]
    have h := z_limit (by norm_num : (0:ℝ)<4)
    convert! ((h.const_mul 3).sub (h.pow 3)).div_const 2 using 2
    norm_num

/-- The rounding test uses rational inequalities when the observations,
the two endpoints for the critical value and the printed value are rational.
Here the inputs x are already expressed in the units of the table. -/
theorem rounding {n : ℕ} (x : Fin n → ℝ) (hn : 1 < n)
    {lo hi q r d : ℝ} (hl : 0 < lo) (hq : q ∈ Ioo lo hi) (hr : d ≤ r)
    (lower : (r-d)^2 < lo^2 * squares x / ((n:ℝ)*(n-1)))
    (upper : hi^2 * squares x / ((n:ℝ)*(n-1)) < (r+d)^2) (hd : 0 < d) :
    |half x q - r| < d := by
  have hp := hl.trans hq.1
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hy : 0 ≤ half x q := by unfold half; positivity
  have mono : MonotoneOn (fun c : ℝ ↦ c^2 * squares x / ((n:ℝ)*(n-1))) (Ici 0) := by
    intro a ha b _ hab
    have pos : 0 ≤ squares x := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hd' : 0 < (n:ℝ)*(n-1) := mul_pos (by positivity) (by linarith)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha hab 2) pos) hd'.le
  have l : (r-d)^2 < (half x q)^2 := by
    rw [standard_error x hn]
    exact lower.trans_le (mono hl.le hp.le hq.1.le)
  have u : (half x q)^2 < (r+d)^2 := by
    rw [standard_error x hn]
    exact (mono hp.le (hp.trans hq.2).le hq.2.le).trans_lt upper
  rw [abs_lt]
  constructor <;> nlinarith

end
end AdaptiveFTRL.Estimates.Student
