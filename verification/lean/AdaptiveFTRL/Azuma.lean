import AdaptiveFTRL.Sampling
import AdaptiveFTRL.Balance
import AdaptiveFTRL.Foundations.RegretInputs

/-!
# Sampling fluctuations

For a bounded scalar with a predictable conditional mean, Hoeffding's moment bound gives the
one-sided tail used in the regret estimate. The reduction below applies to an empty set of
retained stages as well.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Ω S E : Type} [Fintype Ω] {K T : ℕ} {I κ : ℝ}

set_option maxHeartbeats 800000 in
theorem azuma (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
    (hT : 0 < T) (hI : 0 < I) (x p : ℕ → Ω → ℝ)
    (hx : ∀ t < T, ∀ ω, x t ω ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ t < T, ∀ ω, p t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t < T, ∀ f : Ω → ℝ,
      (∀ ω η, p t ω = p t η →
        (∀ r < t, x r ω = x r η ∧ p r ω = p r η) → f ω = f η) →
      ∑ ω, w ω * (f ω * (x t ω - p t ω)) = 0) :
    (∑ ω, if √((T : ℝ) * I / 2) < ∑ t ∈ range T, (x t ω - p t ω)
          then w ω else 0) ≤ exp (-I) := by
  have mgf (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
      1-p + p * exp s ≤ exp (s*p + s^2/8) := by
    let a (x : ℝ) := p * exp x
    let d (x : ℝ) := 1 - p + a x
    have dpos (x : ℝ) : 0 < d x := by
      unfold d a
      rcases hp.eq_or_lt with h|h
      · simp [← h]
      · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h (exp_pos x))
    have da (x : ℝ) : HasDerivAt a (a x) x := (Real.hasDerivAt_exp x).const_mul p
    have dd (x : ℝ) : HasDerivAt d (a x) x := (da x).const_add (1-p)
    let f (x : ℝ) := p + x / 4 - a x / d x
    have df (x : ℝ) : HasDerivAt f (1/4 - (a x * d x - a x * a x) / d x ^ 2) x := by
      exact (((hasDerivAt_id' x).div_const 4).const_add p).sub
        ((da x).div (dd x) (dpos x).ne')
    have fmono : Monotone f := by
      have m := monotoneOn_of_deriv_nonneg (convex_univ (𝕜 := ℝ) (E := ℝ))
        (f := f) (fun x _ ↦ (df x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (df x).differentiableAt.differentiableWithinAt) (by
          intro x _
          rw [(df x).deriv, sub_nonneg]
          exact (div_le_iff₀ (pow_pos (dpos x) 2)).mpr (by nlinarith [sq_nonneg (d x - 2*a x)]))
      exact fun _ _ h ↦ m (Set.mem_univ _) (Set.mem_univ _) h
    let g (x : ℝ) := x*p + x^2/8 - log (d x)
    have dg (x : ℝ) : HasDerivAt g (f x) x := by
      convert (((hasDerivAt_id' x).mul_const p).add
        (((hasDerivAt_id' x).pow 2).div_const 8)).sub
        ((dd x).log (dpos x).ne') using 1
      all_goals first | rfl | (unfold f; ring)
    have ng : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (dg x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (dg x).differentiableAt.differentiableWithinAt)
      intro x hx
      rw [(dg x).deriv]
      have h := fmono (show 0 ≤ x from interior_subset hx)
      have f0 : f 0 = 0 := by simp [f, a, d, sub_add_cancel]
      rwa [f0] at h
    have g0 : g 0 = 0 := by simp [g, d, a, sub_add_cancel]
    have h := ng (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    rw [g0] at h
    exact (log_le_iff_le_exp (dpos s)).mp (sub_nonneg.mp h)
  let τ := √((T:ℝ)*I/2)
  let s := 4*τ/T
  have tpos : (0:ℝ) < T := by exact_mod_cast hT
  have hs : 0 < s := by unfold s τ; positivity
  let R (t : ℕ) (ω : Ω) := ∑ r ∈ range t, (x r ω - p r ω)
  let M (t : ℕ) (ω : Ω) := exp (s*R t ω - (t:ℝ)*s^2/8)
  let f (t : ℕ) (ω : Ω) := M t ω * ((exp s-1)/exp (s*p t ω + s^2/8))
  have bound (t : ℕ) (ht : t ≤ T) : ∑ ω, w ω * M t ω ≤ 1 := by
    induction t with
    | zero => simp [M, R, hnorm]
    | succ t ih =>
      have meas (ω η : Ω) (h : p t ω = p t η)
          (h' : ∀ r < t, x r ω = x r η ∧ p r ω = p r η) : f t ω = f t η := by
        have eq : R t ω = R t η := by
          apply sum_congr rfl
          intro r hr
          rw [(h' r (mem_range.mp hr)).1, (h' r (mem_range.mp hr)).2]
        unfold f M
        rw [eq, h]
      have step (ω : Ω) : M (t+1) ω ≤ M t ω + f t ω * (x t ω - p t ω) := by
        obtain ⟨hl,hu⟩ := hx t ht ω
        obtain ⟨pl,pu⟩ := hp t ht ω
        have ch := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ s)
          (sub_nonneg.mpr hu) hl (sub_add_cancel 1 (x t ω))
        simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at ch
        have hh : exp (s * x t ω) / exp (s * p t ω + s^2 / 8) ≤
            1 + (exp s - 1) / exp (s * p t ω + s^2 / 8) * (x t ω - p t ω) := by
          rw [mul_comm s (x t ω), div_mul_eq_mul_div (exp s - 1) (exp (s * p t ω + s^2 / 8)) (x t ω - p t ω), one_add_div (exp_pos _).ne']
          apply div_le_div_of_nonneg_right _ (exp_pos _).le
          linarith [mgf _ pl pu s hs.le]
        have eq : M (t+1) ω = M t ω * (exp (s * x t ω) / exp (s * p t ω + s^2 / 8)) := by
          unfold M R
          rw [sum_range_succ, Nat.cast_add, Nat.cast_one, ← exp_sub, ← exp_add]
          congr 1
          ring
        rw [eq]
        refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ M t ω from (exp_pos _).le)).trans ?_
        unfold f
        exact le_of_eq (by ring)
      refine (sum_le_sum (s := univ) (fun ω _ =>
        mul_le_mul_of_nonneg_left (step ω) (hw ω))).trans ?_
      have he : ∑ ω, w ω * (f t ω * (x t ω - p t ω)) = 0 := hmean t ht (f t) meas
      simp only [mul_add, sum_add_distrib, he, add_zero]
      exact ih (by omega)
  have th : s*τ - (T:ℝ)*s^2/8 = I := by
    have q : τ^2 = (T:ℝ)*I/2 := sq_sqrt (by positivity)
    unfold s
    field_simp
    linarith
  apply (mul_le_mul_iff_left₀ (exp_pos I)).mp
  rw [← exp_add, neg_add_cancel, exp_zero, sum_mul]
  refine le_trans (sum_le_sum ?_) (bound T le_rfl)
  intro ω _
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ (hw ω)
    apply Real.exp_le_exp.mpr
    rw [← th]
    exact sub_le_sub (mul_le_mul_of_nonneg_left h.le hs.le) le_rfl
  · rw [zero_mul]
    exact mul_nonneg (hw ω) (exp_pos _).le

variable [Fintype E]

/-- One episode's conditional expected loss minus its observed loss. -/
def fluctuation (s : Fin K → Stage E) (t : ℕ) :=
  (∑ h, ∑ e, (s h).q t e * (s h).ell t e) - ∑ h, (s h).z t

def Regular (s : Fin K → Stage E) (T : ℕ) (I κ : ℝ) : Prop :=
  (∀ h, (s h).Clean T I κ) ∧
    ∑ t ∈ range T, fluctuation s t ≤ K * √((T : ℝ) * I / 2)

namespace Stage

lemma Valid.predicted (s : Stage E) (a : s.Valid T I κ) {t : ℕ} (ht : t < T)
    (b : s.Balanced T (s.q t)) : (∑ e, s.q t e * s.ell t e) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg fun e _ ↦ mul_nonneg (b.box e).1 (a.hv t ht e).1,
    (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (a.hv t ht e).2.1 (b.box e).1).trans
      (b.mass t ht).le⟩

end Stage

variable [Fintype S] {P : History Ω S T} {x : Ω → Fin K → Stage E}

theorem sampling_tail (ht : 0 < T) (hi : 0 < I)
    (law : ∀ h, Stage.Sampling P (fun ω ↦ x ω h) I κ)
    (played : ∀ ω h t, t < T → (x ω h).Balanced T ((x ω h).q t)) :
    P.prob (fun ω ↦ K * √((T : ℝ) * I / 2) < ∑ t ∈ range T, fluctuation (x ω) t) ≤
      exp (-I) := by
  let X := fun t ω ↦ 1 - (∑ h, (x ω h).z t) / K
  let p := fun t ω ↦ 1 - (∑ h, ∑ e, (x ω h).q t e * (x ω h).ell t e) / K
  obtain ⟨bounds, mean⟩ := Foundations.RegretInputs.part1 P.w K T P.hist
    (fun h t ω ↦ (x ω h).pick t) (fun h t ω ↦ (x ω h).z t)
    (fun h e t ω ↦ (x ω h).q t e) (fun h e t ω ↦ (x ω h).ell t e)
    (fun t h ω η he r hr ↦ ⟨P.past t h ω η he r hr, fun j ↦ ((law j).record t h ω η he r hr).2⟩)
    (fun t h ω η he j e ↦ (law j).pred t h ω η he false e)
    (fun t h j ω ↦ ((law j).valid ω).hz t h)
    (fun t h j ω ↦ ((law j).valid ω).predicted _ h (played ω j t h))
    (fun j e t h σ ↦ (law j).cell false e t h σ)
  have tail := azuma P.w (fun ω ↦ (P.pos ω).le) P.norm ht hi X p
    (fun t h ω ↦ (bounds t h ω).1) (fun t h ω ↦ (bounds t h ω).2) mean
  have eq (t : ℕ) (ω : Ω) : fluctuation (x ω) t = K * (X t ω - p t ω) := by
    by_cases hk : K = 0
    · subst K
      simp [fluctuation]
    · unfold X p fluctuation
      field_simp
      ring
  refine (P.prob_mono (B := fun ω ↦ √((T : ℝ) * I / 2) <
    ∑ t ∈ range T, (X t ω - p t ω)) ?_).trans tail
  intro ω h
  simp only [eq, ← mul_sum] at h
  exact lt_of_mul_lt_mul_left h (by positivity)

theorem regular_failure {H : ℕ} (hk : K ≤ H) (ht : 0 < T) (hi : 0 < I)
    (law : ∀ h, Stage.Sampling P (fun ω ↦ x ω h) I κ)
    (played : ∀ ω h t, t < T → (x ω h).Balanced T ((x ω h).q t)) :
    P.prob (fun ω ↦ ¬ Regular (x ω) T I κ) ≤ failure H T I := by
  let A := fun ω ↦ ∃ h, ¬ (x ω h).Clean T I κ
  let B := fun ω ↦ K * √((T : ℝ) * I / 2) < ∑ t ∈ range T, fluctuation (x ω) t
  have ha : P.prob A ≤ H * (2 * (T : ℝ) * levels T * exp (-I)) := by
    have hc := P.prob_cover (A := A) (fun j ω ↦ ¬ (x ω j).Clean T I κ)
      (fun _ hh ↦ hh) (fun j ↦ (law j).concentration hi)
    rw [Fintype.card_fin] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))
  have hh : ∀ ω, ¬ Regular (x ω) T I κ → A ω ∨ B ω := by
    intro ω h
    by_contra! hb
    obtain ⟨h1, h2⟩ := hb
    exact h ⟨fun j ↦ by_contra fun hf ↦ h1 ⟨j, hf⟩, le_of_not_gt h2⟩
  refine (P.prob_mono hh).trans ((P.prob_or A B).trans
    ((add_le_add ha (sampling_tail ht hi law played)).trans ?_))
  unfold failure
  exact le_of_eq (by ring)

end
end AdaptiveFTRL
