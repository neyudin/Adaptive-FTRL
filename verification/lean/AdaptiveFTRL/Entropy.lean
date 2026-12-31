import AdaptiveFTRL.Schedule

/-!
# The shifted entropy model

We keep the additive constant explicit in the expansion of the online objective. Its value
drops out of all derivative, comparison and residual calculations.
-/

namespace AdaptiveFTRL

open Finset Real Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {c u v l w : ℝ}

lemma divergence_nn (hu : 0 < u + c) (hv : 0 < v + c) : 0 ≤ divergence c u v := by
  have h := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hu.le
  rw [mul_sub _ (_ / _) 1, mul_div_cancel₀ _ hu.ne'] at hh
  unfold divergence
  linarith

@[simp] lemma divergence_self (c v : ℝ) : divergence c v v = 0 := by simp [divergence]

/-- Exact maximizer in the open half-line used to bound a single stability term. -/
lemma tilt_max (hv : 0 < v + c) (hw : 0 < w) (l : ℝ) :
    let x := (v+c) * exp (-(l/w)) - c
    let f := fun y ↦ (v-y)*l - w * divergence c y v
    x ∈ Set.Ioi (-c) ∧ IsMaxOn f (Set.Ioi (-c)) x ∧
      f x = w * (v+c) * (exp (-(l/w)) - 1 + l/w) := by
  intro x f
  have hx : x + c = (v+c) * exp (-(l/w)) := sub_add_cancel _ _
  have hp : 0 < x + c := hx.symm ▸ mul_pos hv (exp_pos _)
  have hlog : log (x + c) = log (v+c) - l/w := by
    rw [hx, log_mul hv.ne' (exp_pos _).ne', log_exp, sub_eq_add_neg]
  refine ⟨show -c < x by linarith, ?_, ?_⟩
  · intro y hy
    have h1 := divergence_nn (u := y) (by linarith [show -c < y from hy]) hp
    have eq : f x - f y = w * divergence c y x := by
      dsimp only [f, divergence]
      rw [hlog]
      field_simp
      ring
    exact sub_nonneg.mp (eq.symm ▸ mul_nonneg hw.le h1)
  · dsimp only [f, divergence]
    rw [hlog]
    unfold x
    field_simp
    ring

lemma exp_lower_tail (x : ℝ) (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x^2/2 := by
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  have hp : 0 ≤ 1 - x + x^2/2 := by nlinarith [sq_nonneg (x-1)]
  calc
    (1 : ℝ) ≤ (1-x+x^2/2)*(1+x+x^2/2) := by nlinarith [sq_nonneg (x^2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hx) hp

lemma scalar_stability (hu : 0 < u+c) (hv : 0 < v+c) (hl : 0 ≤ l)
    (hw : 0 ≤ w) (hvisit : 0 < l → 0 < w) :
    (v-u)*l - w * divergence c u v ≤ (v+c)*l^2/(2*w) := by
  rcases hl.eq_or_lt with he|hp
  · simpa [← he] using mul_nonneg hw (divergence_nn hu hv)
  have hw' := hvisit hp
  obtain ⟨_, hm, eq⟩ := tilt_max hv hw' l
  have hx := exp_lower_tail (l/w) (by positivity)
  refine (hm (show u ∈ Set.Ioi (-c) by exact show -c < u by linarith)).trans ?_
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (show exp (-(l/w)) - 1 + l/w ≤ (l/w)^2/2
    by linarith) (mul_pos hw' hv).le).trans ?_
  exact le_of_eq (by field_simp)

structure Model (D : Type) where
  c : ℝ
  lin : D → ℝ
  wt : D → ℝ

namespace Model
variable {D : Type} [Fintype D] (m : Model D)

def domain : Set (D → ℝ) := {x | ∀ e, 0 < x e + m.c}

def val (x : D → ℝ) :=
  ∑ e, (m.lin e * x e + m.wt e * ((x e + m.c) * log (x e + m.c)))

def grad (x : D → ℝ) (e : D) := m.lin e + m.wt e * (1 + log (x e + m.c))

def diag (x : D → ℝ) (e : D) := m.wt e / (x e + m.c)

def dual (x u : D → ℝ) := ∑ e, m.grad x e * (x e - u e)

def residual (Q : Set (D → ℝ)) (x : D → ℝ) := sSup (m.dual x '' Q)

lemma isOpen_domain : IsOpen m.domain := by
  have he : m.domain = ⋂ e, {x : D → ℝ | 0 < x e + m.c} := by ext; simp [domain]
  rw [he]
  exact isOpen_iInter_of_finite fun e ↦ isOpen_lt continuous_const
    ((continuous_apply e).add continuous_const)

omit [Fintype D] in
lemma convex_domain : Convex ℝ m.domain := by
  intro x hx y hy a b ha hb hab e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have k := mul_nonneg hb (hy e).le
  have hh := congrArg (fun r : ℝ ↦ r * m.c) hab
  rcases ha.eq_or_lt with rfl|ha'
  · simp only [zero_add] at hab
    simp [hab, hy e]
  · linarith only [mul_pos ha' (hx e), k, hh]

variable {m} {x u : D → ℝ}

lemma smooth (hx : x ∈ m.domain) {n : WithTop ℕ∞} : ContDiffAt ℝ n m.val x := by
  unfold val
  apply ContDiffAt.sum
  intro e _
  have he := contDiffAt_apply (n := n) ℝ ℝ e x
  have hc := he.add (contDiffAt_const (c := m.c))
  exact (contDiffAt_const.mul he).add (contDiffAt_const.mul (hc.mul (hc.log (hx e).ne')))

variable (m)

def derivative (x : D → ℝ) : (D → ℝ) →L[ℝ] ℝ :=
  ∑ e, m.grad x e • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ ℝ) e

def hessian (x : D → ℝ) : (D → ℝ) →L[ℝ] (D → ℝ) :=
  ContinuousLinearMap.pi fun e ↦
    m.diag x e • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ ℝ) e

lemma derivative_apply (x d : D → ℝ) : m.derivative x d = ∑ e, m.grad x e * d e := by
  simp [derivative]

omit [Fintype D] in
lemma hessian_apply (x d : D → ℝ) (e : D) : m.hessian x d e = m.diag x e * d e := by
  simp [hessian]

variable {m}

lemma has_gradient (hx : x ∈ m.domain) : HasFDerivAt m.val (m.derivative x) x := by
  unfold val derivative
  apply HasFDerivAt.fun_sum
  intro e _
  have hp := (hx e).ne'
  have hd : HasDerivAt (fun r ↦ m.lin e * r + m.wt e * ((r + m.c) * log (r + m.c)))
      (m.grad x e) (x e) := by
    have h := hasDerivAt_id' (x e)
    have hc := h.add_const m.c
    convert (h.const_mul (m.lin e)).fun_add ((hc.fun_mul (hc.log hp)).const_mul
      (m.wt e)) using 1
    all_goals first | rfl | (unfold grad; field_simp; ring)
  exact hd.comp_hasFDerivAt (f := fun y : D → ℝ ↦ y e) x (hasFDerivAt_apply e x)

lemma has_hessian (hx : x ∈ m.domain) : HasFDerivAt m.grad (m.hessian x) x := by
  unfold grad hessian
  apply hasFDerivAt_pi.mpr
  intro e
  have hd : HasDerivAt (fun r ↦ m.lin e + m.wt e * (1 + log (r + m.c)))
      (m.diag x e) (x e) := by
    have h := ((hasDerivAt_id' (x e)).add_const m.c).log (hx e).ne'
    convert (((h.const_add 1).const_mul (m.wt e)).const_add (m.lin e)) using 1
    all_goals first | rfl | (unfold diag; ring)
  exact hd.comp_hasFDerivAt (f := fun y : D → ℝ ↦ y e) x (hasFDerivAt_apply e x)

lemma line (hx : x ∈ m.domain) (d : D → ℝ) :
    HasDerivAt (fun t : ℝ ↦ m.val (x + t • d)) (m.derivative x d) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x)
  exact (has_gradient hx).comp_hasDerivAt_of_eq _ h (by simp)

lemma expand (m : Model D) (x u : D → ℝ) :
    m.val u - m.val x = -m.dual x u + ∑ e, m.wt e * divergence m.c (u e) (x e) := by
  unfold val dual
  rw [← sum_sub_distrib, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  unfold grad divergence
  ring

lemma tangent (hw : ∀ e, 0 ≤ m.wt e) (hx : x ∈ m.domain) (hu : u ∈ m.domain) :
    m.val x - m.val u ≤ m.dual x u := by
  have hh : 0 ≤ ∑ e, m.wt e * divergence m.c (u e) (x e) :=
    sum_nonneg fun e _ ↦ mul_nonneg (hw e) (divergence_nn (hu e) (hx e))
  linarith only [hh, m.expand x u]

lemma convex (hw : ∀ e, 0 ≤ m.wt e) : ConvexOn ℝ m.domain m.val := by
  refine ⟨m.convex_domain, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ m.domain := m.convex_domain hx hy ha hb hab
  have hd : a * m.dual z x + b * m.dual z y = 0 := by
    unfold dual
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_eq_zero
    intro e _
    calc
      _ = m.grad z e * ((a+b) * z e - z e) := by
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = 0 := by rw [hab, one_mul, sub_self, mul_zero]
  change m.val z ≤ a * m.val x + b * m.val y
  linarith only [hd, mul_le_mul_of_nonneg_left (tangent hw hz hx) ha,
    mul_le_mul_of_nonneg_left (tangent hw hz hy) hb,
    congrArg (fun t : ℝ ↦ t * m.val z) hab]

variable {Q : Set (D → ℝ)}

lemma optimal_dual (hQ : Convex ℝ Q) (hx : x ∈ m.domain) (hq : x ∈ Q)
    (hm : IsMinOn m.val Q x) (hu : u ∈ Q) : m.dual x u ≤ 0 := by
  let p := fun t : ℝ ↦ x + t • (u - x)
  have h0 : p 0 = x := by simp [p]
  have hd : HasDerivAt (fun t ↦ m.val (p t)) (-m.dual x u) 0 := by
    have he : m.derivative x (u - x) = -m.dual x u := by
      rw [derivative_apply, dual, ← sum_neg_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [Pi.sub_apply]
      ring
    rw [← he]
    exact line hx _
  apply neg_nonneg.mp
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have htQ : p t ∈ Q := hQ.add_smul_sub_mem hq hu ⟨ht.1.le, ht.2⟩
  rw [zero_add, h0, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hm htQ))

lemma minimum (m : Model D) (hQ : IsCompact Q) (hne : Q.Nonempty) (hd : Q ⊆ m.domain) :
    ∃ u ∈ Q, IsMinOn m.val Q u :=
  hQ.exists_isMinOn hne (fun _ h ↦ (smooth (n := 1) (hd h)).continuousAt.continuousWithinAt)

lemma residual_max (m : Model D) (x : D → ℝ) (hQ : IsCompact Q) (hne : Q.Nonempty) :
    IsGreatest (m.dual x '' Q) (m.residual Q x) := by
  have hc : Continuous (m.dual x) := by unfold dual; fun_prop
  obtain ⟨v, hv, hm⟩ := hQ.exists_isMaxOn hne hc.continuousOn
  have hh : IsGreatest (m.dual x '' Q) (m.dual x v) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hm hu
  rw [residual, hh.csSup_eq]
  exact hh

lemma residual_nn (m : Model D) (hQ : IsCompact Q) (hq : x ∈ Q) :
    0 ≤ m.residual Q x := by
  have h := (m.residual_max x hQ ⟨x, hq⟩).2 (Set.mem_image_of_mem _ hq)
  simpa [dual] using h

lemma optimal_residual (hQ : Convex ℝ Q) (hx : x ∈ m.domain) (hq : x ∈ Q)
    (hm : IsMinOn m.val Q x) : m.residual Q x = 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, hq, by simp [dual]⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact optimal_dual hQ hx hq hm hu

lemma gap_le_residual (hw : ∀ e, 0 ≤ m.wt e) (hQ : IsCompact Q)
    (hx : x ∈ m.domain) (hu : u ∈ m.domain) (huQ : u ∈ Q) :
    m.val x - m.val u ≤ m.residual Q x :=
  (tangent hw hx hu).trans ((m.residual_max x hQ ⟨u, huQ⟩).2 (Set.mem_image_of_mem _ huQ))

end Model
end
end AdaptiveFTRL
