import Mathlib

namespace AdaptiveFTRL.Foundations.Variational
set_option autoImplicit false
open Filter Topology

/- Lemma 9, deterministic part, with time indexed from 0. For every finite
coordinate set E and convex feasible set Q of nonnegative plans, assume that
q t minimizes the displayed cumulative objective. The initial weights w 0
are zero. The new weights are nonnegative and become positive whenever a
loss is positive. No differentiability or first-order condition is assumed.

The conclusion includes the full comparator penalty, even for coordinates
off the sampled path. The stability cost uses w (t + 1), including on the
first visit. A term with zero loss and zero weight is zero by real division
in Lean. Count-dependent estimates of the two sums are separate steps. -/
set_option maxHeartbeats 1800000 in
theorem result {E : Type} [Fintype E] (T : ℕ) (Q : Set (E → ℝ)) (hQ : Convex ℝ Q)
    (hnn : ∀ x ∈ Q, ∀ i, 0 ≤ x i)
    (q ℓ w : ℕ → E → ℝ) (c : ℝ) (hc : 0 < c)
    (hq : ∀ t ≤ T, q t ∈ Q)
    (hw0 : ∀ i, w 0 i = 0)
    (hw : ∀ t < T, ∀ i, 0 ≤ w (t+1) i)
    (hl : ∀ t < T, ∀ i, 0 ≤ ℓ t i)
    (hvisit : ∀ t < T, ∀ i, 0 < ℓ t i → 0 < w (t+1) i) :
    let B := fun x v : ℝ => (x+c) * (Real.log (x+c) - Real.log (v+c)) - x + v
    let Δ := fun (t : ℕ) (i : E) => w (t+1) i - w t i
    let F := fun (t : ℕ) (x : E → ℝ) =>
      ∑ s ∈ Finset.range t, ∑ i, (x i * ℓ s i + Δ s i * B (x i) (q s i))
    (∀ t ≤ T, ∀ x ∈ Q, F t (q t) ≤ F t x) →
    ∀ u ∈ Q,
      (∑ t ∈ Finset.range T, ∑ i, (q t i - u i) * ℓ t i) ≤
        (∑ t ∈ Finset.range T, ∑ i, Δ t i * B (u i) (q t i)) +
        (∑ t ∈ Finset.range T, ∑ i, (q t i + c) * (ℓ t i)^2 / (2 * w (t+1) i)) := by
  intro B Δ F hmin u hu
  let G := fun x v : ℝ => Real.log (x+c) - Real.log (v+c)
  have diffB (x v : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun z => B z v) (G x v) x := by
    have H := (hasDerivAt_id' x).add_const c
    have hpos : 0 < x+c := by linarith
    have HH := (H.fun_mul ((H.log hpos.ne').sub_const (Real.log (v+c)))).fun_sub
      (hasDerivAt_id' x)
    convert HH.add_const v using 1
    all_goals first | rfl | (unfold G; field_simp; ring)
  /- One-sided quadratic lower bound. On [0,v] the derivative of
     B(z,v) - (z-v)^2/(2(v+c)) is log r - (r-1), r=(z+c)/(v+c). -/
  have lower (x v : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v) (hxv : x ≤ v) :
      (x-v)^2 / (2*(v+c)) ≤ B x v := by
    let f := fun z : ℝ => B z v - (z-v)^2 / (2*(v+c))
    let df := fun z : ℝ => G z v - (z-v)/(v+c)
    have hpos : 0 < v+c := by linarith
    have hd (z : ℝ) (hz : z ∈ Set.Icc x v) : HasDerivAt f (df z) z := by
      have hh := ((((hasDerivAt_id' z).sub_const v).fun_pow 2).div_const (2*(v+c)))
      convert (diffB z v (hx.trans hz.1)).fun_sub hh using 1
      all_goals first | rfl | (unfold df; norm_num; field_simp)
    have hm : AntitoneOn f (Set.Icc x v) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := df) (convex_Icc x v)
      · exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
      · exact fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt
      · intro z hz
        have hz' : 0 ≤ z := hx.trans (show z ∈ Set.Icc x v from interior_subset hz).1
        have hzp : 0 < z+c := by linarith
        have H := Real.log_le_sub_one_of_pos (div_pos hzp hpos)
        rw [Real.log_div hzp.ne' hpos.ne'] at H
        dsimp [df, G]
        have he : (z-v)/(v+c) = (z+c)/(v+c) - 1 := by field_simp; ring
        rw [he]
        linarith
    have H := hm (Set.left_mem_Icc.mpr hxv) (Set.right_mem_Icc.mpr hxv) hxv
    have h0 : f v = 0 := by simp [f, B]
    rw [h0] at H
    exact sub_nonneg.mp H
  have Bnn (x v : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v) : 0 ≤ B x v := by
    have hpos : 0 < x+c := by linarith
    have hpv : 0 < v+c := by linarith
    have H := Real.log_le_sub_one_of_pos (div_pos hpv hpos)
    rw [Real.log_div hpv.ne' hpos.ne'] at H
    have HH := mul_le_mul_of_nonneg_left H hpos.le
    rw [mul_sub _ (_ / _) 1, mul_div_cancel₀ _ hpos.ne'] at HH
    dsimp [B]
    linarith
  have scalar (x v l a : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v) (hl' : 0 ≤ l)
      (ha : 0 ≤ a) (hap : 0 < l → 0 < a) :
      (v-x)*l - a * B x v ≤ (v+c)*l^2/(2*a) := by
    by_cases hz : l = 0
    · simpa [hz] using (mul_nonneg ha (Bnn x v hx hv))
    have ha' := hap (lt_of_le_of_ne hl' (Ne.symm hz))
    rcases le_total x v with h | h
    · have hp : 0 < v+c := by linarith
      have H := mul_le_mul_of_nonneg_left (lower x v hx hv h) ha
      apply le_trans (sub_le_sub_left H ((v-x)*l))
      field_simp
      nlinarith only [sq_nonneg ((v-x)*a - (v+c)*l)]
    · have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hl'
      exact le_trans (sub_nonpos.mpr (hn.trans (mul_nonneg ha (Bnn x v hx hv)))) (by positivity)
  /- First-order condition along a feasible line from q t to q (t+1). -/
  have step (t : ℕ) (ht : t < T) :
      ∑ i, q t i * ℓ t i ≤ F (t+1) (q (t+1)) - F t (q t) +
        ∑ i, (q t i + c) * (ℓ t i)^2 / (2 * w (t+1) i) := by
    let x := q (t+1)
    let v := q t
    have hx : x ∈ Q := hq (t+1) ht
    have hv : v ∈ Q := hq t ht.le
    let p : ℝ → E → ℝ := fun y => v + y • (x-v)
    let grad := fun (s : ℕ) (i : E) => (x i - v i) * ℓ s i +
      Δ s i * (G (v i) (q s i) * (x i - v i))
    have hd : HasDerivAt (fun y => F t (p y))
        (∑ s ∈ Finset.range t, ∑ i, grad s i) 0 := by
      unfold F
      apply HasDerivAt.fun_sum
      intro s _
      apply HasDerivAt.fun_sum
      intro i _
      have hpi : HasDerivAt (fun y => p y i) (x i - v i) 0 := by
        simpa [p, smul_eq_mul] using
          (((hasDerivAt_id' (0 : ℝ)).mul_const (x i - v i)).const_add (v i))
      have hp0 : p 0 i = v i := by simp [p]
      have hbi : HasDerivAt (fun z => B z (q s i)) (G (v i) (q s i)) (p 0 i) := by
        rw [hp0]
        exact diffB _ _ (hnn _ hv i)
      have hbcomp := HasDerivAt.comp (h := fun y => p y i) (h₂ := fun z => B z (q s i)) 0 hbi hpi
      exact (hpi.mul_const (ℓ s i)).fun_add (hbcomp.const_mul (Δ s i))
    have hdir : 0 ≤ ∑ s ∈ Finset.range t, ∑ i, grad s i := by
      apply ge_of_tendsto hd.tendsto_slope_zero_right
      filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with y hy
      have hyQ : p y ∈ Q := hQ.add_smul_sub_mem hv hx ⟨hy.1.le, hy.2⟩
      have H := hmin t ht.le _ hyQ
      have hp0 : p 0 = q t := by simp [p,v]
      rw [zero_add, hp0, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hy.1.le) (sub_nonneg.mpr H)
    /- Expand every past divergence around v, then telescope weight changes. -/
    have hexpand : F t x - F t v =
        (∑ s ∈ Finset.range t, ∑ i, grad s i) + ∑ i, w t i * B (x i) (v i) := by
      have htel : (∑ i, w t i * B (x i) (v i)) =
          ∑ s ∈ Finset.range t, ∑ i, Δ s i * B (x i) (v i) := by
        rw [Finset.sum_comm (s := Finset.range t)]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul]
        unfold Δ
        rw [Finset.sum_range_sub (fun k => w k i),hw0,sub_zero]
      rw [htel]
      unfold F
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [grad,B,G]
      ring
    have hupp : F (t+1) x = F t x + ∑ i, (x i * ℓ t i + Δ t i * B (x i) (v i)) :=
      Finset.sum_range_succ _ t
    have hsum : (∑ i, v i * ℓ t i) ≤ (∑ i, w t i * B (x i) (v i)) +
        (∑ i, (x i * ℓ t i + Δ t i * B (x i) (v i))) +
        ∑ i, (v i + c) * (ℓ t i)^2 / (2 * w (t+1) i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have H := scalar (x i) (v i) (ℓ t i) (w (t+1) i)
        (hnn _ hx i) (hnn _ hv i) (hl t ht i) (hw t ht i) (hvisit t ht i)
      unfold Δ
      linarith only [H]
    change (∑ i, v i * ℓ t i) ≤ F (t+1) x - F t v +
      ∑ i, (v i + c) * (ℓ t i)^2 / (2 * w (t+1) i)
    linarith only [hdir, hexpand, hupp, hsum]
  /- The increments of the minimum telescope. Compare the last minimum to u. -/
  have hs := Finset.sum_le_sum (s := Finset.range T)
    (fun t ht => step t (Finset.mem_range.mp ht))
  rw [Finset.sum_add_distrib,
      Finset.sum_range_sub (fun t => F t (q t)) T] at hs
  have h0 : F 0 (q 0) = 0 := by simp [F]
  rw [h0, sub_zero] at hs
  have hcomp := hmin T le_rfl _ hu
  dsimp only [F] at hcomp
  rw [show (∑ s ∈ Finset.range T, ∑ i, (u i * ℓ s i + Δ s i * B (u i) (q s i))) =
      (∑ s ∈ Finset.range T, ∑ i, u i * ℓ s i) +
      (∑ s ∈ Finset.range T, ∑ i, Δ s i * B (u i) (q s i)) by
        simp only [Finset.sum_add_distrib]] at hcomp
  unfold F at hs
  simp only [sub_mul, Finset.sum_sub_distrib]
  linarith only [hs,hcomp]

end AdaptiveFTRL.Foundations.Variational
