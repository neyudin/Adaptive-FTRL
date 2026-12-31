import Mathlib

namespace AdaptiveFTRL.Foundations.Accounting
set_option autoImplicit false
open Finset
open scoped Classical

/- The mass and regret decomposition used in Regret.lean. Each coordinate
is local to a depth. The sampled set is enumerated without repetitions by
idx. q is the plan played, u a comparator, p the opponents' and chance reach,
a is the chosen coordinate, z the observed loss, g the offset, l the true
loss coefficient, and est the importance-weighted estimate. No events or
estimation inequalities are assumed. The proof drops only the negative
terms contributed by coordinates that were never sampled. -/
theorem result {E : Type*} [Fintype E] (T K : ℕ)
    (V : Fin K → ℕ) (idx : Fin K → ℕ → E)
    (a : ℕ → Fin K → E) (z : ℕ → Fin K → ℝ)
    (q p l g : ℕ → Fin K → E → ℝ) (u : Fin K → E → ℝ)
    (hu : ∀ h e, u h e ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ t < T, ∀ h e, 0 ≤ p t h e)
    (hl : ∀ t < T, ∀ h e, 0 ≤ l t h e)
    (mass : ∀ t < T, ∀ h, ∑ e, u h e*p t h e = 1)
    (inj : ∀ h, Set.InjOn (idx h) (Set.Iio (V h)))
    (covers : ∀ t < T, ∀ h, ∃ j < V h, idx h j = a t h) :
    let est := fun t h e => if e = a t h then z t h / (q t h e+g t h e) else 0
    let pred := fun t => ∑ h, ∑ e, q t h e*l t h e
    let obs := fun t => ∑ h, z t h
    let x := fun t => 1 - obs t / K
    let y := fun t => 1 - pred t / K
    let R := fun (c : ℕ → Fin K → E → ℝ) =>
      ∑ t ∈ range T, ∑ h, ∑ e, (q t h e - u h e) * c t h e
    let D := fun h => ∑ t ∈ range T,
      (z t h - q t h (a t h)*(z t h / (q t h (a t h) + g t h (a t h))))
    let P := fun h e => ∑ t ∈ range T, p t h e
    let err := fun h e => ∑ t ∈ range T, (est t h e - l t h e)
    (∀ h, (∀ j < V h, u h (idx h j) ∈ Set.Icc (0:ℝ) 1) ∧
        ∑ j ∈ range (V h), u h (idx h j) * P h (idx h j) ≤ T) ∧
    R l ≤ R est + K * (∑ t ∈ range T, (x t - y t)) +
       ∑ h, (D h + ∑ j ∈ range (V h), u h (idx h j)*err h (idx h j)) := by
  intro est pred obs x y R D P err
  let seen := fun h => (range (V h)).image (idx h)
  have reindex (h : Fin K) (f : E → ℝ) :
      ∑ e ∈ seen h, f e = ∑ j ∈ range (V h), f (idx h j) :=
    sum_image (by simpa using inj h)
  constructor
  · intro h
    refine ⟨fun _ _ => hu _ _, ?_⟩
    rw [← reindex h (fun e => u h e*P h e)]
    calc
      _ ≤ ∑ e, u h e * P h e := sum_le_univ_sum_of_nonneg fun e =>
        mul_nonneg (hu h e).1 (sum_nonneg fun t ht => hp t (mem_range.mp ht) h e)
      _ = T := by
        simp only [P,mul_sum]
        rw [sum_comm]
        rw [sum_congr rfl (fun t ht => mass t (mem_range.mp ht) h)]
        simp
  have restrictCost (h : Fin K) :
      ∑ e, u h e * err h e ≤ ∑ j ∈ range (V h), u h (idx h j) * err h (idx h j) := by
    rw [← reindex h (fun e => u h e*err h e)]
    rw [← sum_add_sum_compl (seen h) (fun e => u h e * err h e)]
    refine add_le_of_nonpos_right (sum_nonpos fun e he =>
      mul_nonpos_of_nonneg_of_nonpos (hu h e).1 (sum_nonpos fun t ht => ?_))
    have nt : e ≠ a t h := by
      obtain ⟨j,hj,hje⟩ := covers t (mem_range.mp ht) h
      intro eq
      exact mem_compl.mp he (mem_image.mpr ⟨j,mem_range.mpr hj,hje.trans eq.symm⟩)
    simp only [est, if_neg nt,zero_sub]
    exact neg_nonpos.mpr (hl t (mem_range.mp ht) h e)
  have per (t : ℕ) : (K:ℝ)*(x t-y t) = pred t - obs t := by
    by_cases h : K = 0
    · subst K; simp [pred,obs]
    · unfold x y
      have hk : (K:ℝ) ≠ 0 := by exact_mod_cast h
      field_simp
      ring
  have sparse (t : ℕ) (h : Fin K) :
      ∑ e, q t h e * est t h e =
        q t h (a t h) * (z t h / (q t h (a t h) + g t h (a t h))) := by
    simp [est,mul_ite]
  refine le_trans (b := R est + K * (∑ t ∈ range T, (x t - y t)) +
       ∑ h, (D h + ∑ e, u h e*err h e)) ?_
       (add_le_add le_rfl (sum_le_sum fun h _ => add_le_add le_rfl (restrictCost h)))
  apply le_of_eq
  rw [mul_sum]
  simp_rw [per]
  have swap (h : Fin K) :
      ∑ e, u h e * err h e = ∑ t ∈ range T, ∑ e, u h e * (est t h e-l t h e) := by
    simp only [err,mul_sum]
    rw [sum_comm]
  simp_rw [swap]
  unfold D
  simp_rw [← sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=range T)]
  unfold R pred obs
  simp_rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro h _
  rw [← sparse]
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  ring

end AdaptiveFTRL.Foundations.Accounting
