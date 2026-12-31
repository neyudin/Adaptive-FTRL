import AdaptiveFTRL.ClockDensity

/-!
# Relative entropy of a stopped transcript

Only the rewards from the distinguished arm contribute to the expected
log likelihood ratio. Under the null game that bit is fair even after
conditioning on the choice of arm and the decision to continue.
-/

namespace AdaptiveFTRL.ClockLaw

open Coins MeasureTheory Real Finset
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

variable {Z : Type} [MeasurableSpace Z] {k : ℕ}
variable (r : Rule k Z) (μ : Measure Z) [IsProbabilityMeasure μ]
variable (q : Chance) (j : Fin k)

def divergence := -(log (ratio q true) + log (ratio q false))/2

theorem value_of_divergence (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1/16) :
    divergence (biased ε he he') = -log (1-64*ε^2)/2 := by
  have e : 0 < 2*(1/2+4*ε) := by positivity
  have f : 0 < 2*(1-(1/2+4*ε)) := by linarith
  have a : ratio (biased ε he he') true = 2*(1/2+4*ε) := by simp [ratio,biased]
  have b : ratio (biased ε he he') false = 2*(1-(1/2+4*ε)) := by simp [ratio,biased]
  rw [divergence,a,b,← log_mul e.ne' f.ne',
    show 2*(1/2+4*ε)*(2*(1-(1/2+4*ε))) = 1-64*ε^2 by ring]

theorem divergence_nonneg (hq : 0 < q.val) (hq' : q.val < 1) : 0 ≤ divergence q := by
  have a := log_le_sub_one_of_pos (show 0 < ratio q true by
    simpa only [ratio,if_true] using (mul_pos (by norm_num : (0:ℝ) < 2) hq))
  have b := log_le_sub_one_of_pos (show 0 < ratio q false by
    simpa only [ratio,Bool.false_eq_true,if_false] using
      (mul_pos (by norm_num : (0:ℝ) < 2) (sub_pos.mpr hq')))
  simp only [ratio, Bool.false_eq_true, if_true, if_false] at a b
  unfold divergence
  simp only [ratio, Bool.false_eq_true, if_true, if_false]
  linarith

lemma log_step (t : ℕ) :
    ∫ x, -log (active r q j t x) ∂law r μ q none =
      divergence q * (law r μ q none).real (drew r j t) := by
  let P := law r μ q none
  let A := drew r j t
  have ha : Known r 0 t (fun x ↦ x ∈ A) := knows_draw j
  let f := fun b ↦ (A ∩ bit Z t b).indicator (fun _ ↦ -log (ratio q b))
  have hm (b) : MeasurableSet (A ∩ bit Z t b) := ha.event.inter (measurable_bit _)
  have hi (b) : Integrable (f b) P := (integrable_const _).indicator (hm b)
  have hint (b) : ∫ x, f b x ∂P = P.real A / 2 * (-log (ratio q b)) := by
    unfold f
    rw [integral_indicator_const _ (hm b),smul_eq_mul,fair_draw μ q ha b]
  have eq : (fun x ↦ -log (active r q j t x)) = fun x ↦ f true x + f false x := by
    funext x
    by_cases hw : x ∈ waitX r k t
    · by_cases hp : pull r x t = j
      · have hx : x ∈ A := ⟨hw,hp⟩
        cases hb : x.2 t <;> simp [active,factor,hw,hp,f,hx,bit,hb]
      · have hx : x ∉ A := fun h ↦ hp h.2
        simp [active,factor,hw,hp,f,hx]
    · have hx : x ∉ A := fun h ↦ hw h.1
      simp [active,hw,f,hx]
  change ∫ x, (fun y ↦ -log (active r q j t y)) x ∂P = divergence q * P.real A
  simp only [eq]
  rw [integral_add (hi true) (hi false),hint,hint,divergence]
  ring

def expectedPulls (m : ℕ) := ∑ t ∈ range m, (law r μ q none).real (drew r j t)

theorem chain_rule (hq : 0 < q.val) (hq' : q.val < 1) (m : ℕ) :
    ∫ x, -log (stopped r q j m x) ∂law r μ q none =
      divergence q * expectedPulls r μ q j m := by
  have hi (t : ℕ) : Integrable (fun x ↦ -log (active r q j t x)) (law r μ q none) := by
    have h : Known r 0 (t+1) (fun x ↦ -log (active r q j t x)) :=
      fun _ _ he ↦ congrArg (fun a ↦ -log a) (knows_active r 0 q j (Nat.lt_succ_self t) _ _ he)
    exact (h.formula _).1
  have eq (x) : -log (stopped r q j m x) = ∑ t ∈ range m, -log (active r q j t x) := by
    rw [stopped,Real.log_prod (fun t _ ↦ (active_positive r q j hq hq' t x).ne'),sum_neg_distrib]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun t _ ↦ hi t),expectedPulls,mul_sum]
  exact sum_congr rfl fun t _ ↦ log_step r μ q j t

def truncated (ε : ℝ) (m : ℕ) :=
  {x : Stream Z | ∃ t < m, x ∈ failAt r ε j t}

lemma zero_truncated (ε : ℝ) : truncated r j ε 0 = ∅ := by ext; simp [truncated]

lemma next_truncated (ε : ℝ) (m : ℕ) :
    truncated r j ε (m+1) = truncated r j ε m ∪ failAt r ε j m := by
  ext x
  constructor
  · rintro ⟨s,hs,h⟩
    rcases (Nat.lt_succ_iff.mp hs).eq_or_lt with rfl|l
    · exact Or.inr h
    · exact Or.inl ⟨s,l,h⟩
  · rintro (⟨s,hs,h⟩|h)
    · exact ⟨s,by omega,h⟩
    · exact ⟨m,by omega,h⟩

lemma failure_measurable (ε : ℝ) (t : ℕ) : MeasurableSet (failAt r ε j t) :=
  (knows_failure (r := r) (ε := ε) (t := t) j).event

lemma truncated_measurable (ε : ℝ) (m : ℕ) : MeasurableSet (truncated r j ε m) := by
  induction m with
  | zero => rw [zero_truncated]; exact MeasurableSet.empty
  | succ m ih =>
    rw [next_truncated]
    exact ih.union (failure_measurable r j ε m)

lemma failure_mass (ε : ℝ) (m n : ℕ) (hn : n ≤ m) :
    ∫ x in truncated r j ε n, stopped r q j m x ∂law r μ q none =
      (law r μ q (some j)).real (truncated r j ε n) := by
  have hi := ((knows_stopped r 0 q j m).formula (law r μ q none)).1
  induction n with
  | zero => simp [zero_truncated]
  | succ t ih =>
    have hd : Disjoint (truncated r j ε t) (failAt r ε j t) := by
      apply Set.disjoint_left.mpr
      rintro x ⟨s,hs,h⟩ hx
      exact hx.2.1 _ hs h.1
    have hf := failure_measurable r j ε t
    rw [next_truncated,setIntegral_union hd hf hi.integrableOn hi.integrableOn,
      measureReal_union hd hf, ih (by omega),← integral_indicator hf,
      stopped_failure r q j μ m t (by omega)]

lemma failure_limit (P : Measure (Stream Z)) [IsProbabilityMeasure P] (ε : ℝ) :
    Filter.Tendsto (fun m ↦ P.real (truncated r j ε m)) Filter.atTop
      (nhds (P.real (error r ε j))) := by
  have mono : Monotone (truncated r j ε) :=
    fun _ _ h _ ⟨s,l,a⟩ ↦ ⟨s,l.trans_le h,a⟩
  have entire : ⋃ m, truncated r j ε m = error r ε j := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨_,s,_,h⟩
      exact ⟨s,h⟩
    · rintro ⟨s,h⟩
      exact ⟨s+1,s,by omega,h⟩
  have h := tendsto_measure_iUnion_atTop (μ := P) mono
  rw [entire] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

end
end AdaptiveFTRL.ClockLaw
