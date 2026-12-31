import Mathlib

namespace AdaptiveFTRL.Foundations.IndexedCharges
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 10000
open Filter Topology Finset Real

/- Stability and penalty for the virtual-count variant on an arbitrary fixed trajectory. Time t
counts completed episodes. The argument constructs the first-visit ranks,
the injection into the product of depths and coordinates, and the full
cumulative reach identity from the per-episode law. The comparator and
stability inequalities follow directly from the FTRL minimization. Active
depths are indexed by Fin H, with no assumption that H is positive. -/
theorem result : ∀ {E : Type} [Fintype E] [DecidableEq E] (T H : ℕ) (I κ m : ℝ)
    (_hm1 : 1 ≤ m) (_hmI : m ≤ 4*I) (_hk : 0 ≤ κ) (_hT : 0 < T)
    (Q : Set (Fin H × E → ℝ)) (_hQ : Convex ℝ Q)
    (_hbox : ∀ x ∈ Q, ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (q n p : ℕ → Fin H × E → ℝ) (pick : ℕ → Fin H → E) (z : ℕ → Fin H → ℝ)
    (_hqn : ∀ t ≤ T, q t ∈ Q)
    (_hn0 : ∀ e, n 0 e = 0)
    (_hp : ∀ t < T, ∀ e, 0 ≤ p t e ∧ p t e ≤ 1)
    (_hmass : ∀ t < T, ∀ x ∈ Q, ∀ h, ∑ e, x (h,e)*p t (h,e) = 1)
    (_hz : ∀ t < T, ∀ h, 0 ≤ z t h ∧ z t h ≤ 1),
    let k := fun (h : Fin H) t => ((range t).image fun r => pick r h).card
    let V := fun h => k h T
    let c : ℝ := m/(3*m+2*(T:ℝ))
    let L := log (4+2*(T:ℝ)/m)
    let r := fun h t => √((1+(k h t:ℝ))/T)
    let b := fun h t => 4*I + κ / r h t
    let g := fun t (a : Fin H × E) => b a.1 t / (m + n t a)
    let d := fun t (a : Fin H × E) => if pick t a.1 = a.2 then 1/(q t a + g t a) else 0
    let ℓ := fun t (a : Fin H × E) => if a.2 = pick t a.1 then z t a.1/(q t a + g t a) else 0
    let B := fun x v : ℝ => (x+c)*(log (x+c) - log (v+c)) - x+v
    let w := fun t e => (if 0 < n t e then m else 0) + n t e
    let lam := fun t (e : Fin H × E) => r e.1 t * w t e
    let F := fun t (x : Fin H × E → ℝ) =>
      ∑ s ∈ range t, ∑ e, (x e * ℓ s e + (lam (s+1) e-lam s e)*B (x e) (q s e))
    (∀ t < T, ∀ e, n (t+1) e = n t e + d t e) →
    (∀ t ≤ T, ∀ x ∈ Q, F t (q t) ≤ F t x) →
    (∀ s < T, ∀ e, n (s+1) e ≤ 2*m+2*(∑ t ∈ range (s+1), p t e)) →
    (∀ h, m * V h ≤ T) →
    ∀ u ∈ Q, (∑ t ∈ range T, ∑ h, ∑ e, (q t (h,e)-u (h,e))*ℓ t (h,e)) ≤
      ∑ h, ((6*L+7)*T*√((1+(V h:ℝ))/T) + L*√((T:ℝ)*V h)) := by
  have charge {E : Type} [Fintype E] [DecidableEq E] (T H : ℕ) (m : ℝ) (hm1 : 1 ≤ m) (hT : 0 < T)
      (Q : Set (E → ℝ)) (hQ : Convex ℝ Q)
      (hbox : ∀ x ∈ Q, ∀ e, 0 ≤ x e ∧ x e ≤ 1)
      (q n P z : ℕ → E → ℝ) (b : Fin H → ℕ → ℝ)
      (depth : E → Fin H) (V : Fin H → ℕ)
      (idx : (Σ h : Fin H, Fin (V h)) → E)
      (hi : Function.Injective idx) (hdepth : ∀ h j, depth (idx ⟨h,j⟩) = h)
      (hit : ∀ h, ℕ → Fin (V h)) (k : Fin H → ℕ → ℕ)
      (hk : ∀ h, Monotone (k h)) (hkT : ∀ h, k h T = V h)
      (hV : ∀ h, m * V h ≤ T)
      (hrank : ∀ h t, t ≤ T → ∀ j : Fin (V h), 0 < n t (idx ⟨h,j⟩) ↔ j.val < k h t)
      (hqn : ∀ t ≤ T, q t ∈ Q)
      (hn0 : ∀ e, n 0 e = 0)
      (hcumul : ∀ t ≤ T, ∀ e, n t e ≤ 2*m+2*P t e ∧ 0 ≤ P t e ∧ P t e ≤ t)
      (hm : ∀ t ≤ T, ∀ x ∈ Q, ∀ h, ∑ e, (if depth e = h then x e*P t e else 0) = t)
      (hb : ∀ h t, t < T → m ≤ b h t)
      (hz : ∀ t < T, ∀ e, 0 ≤ z t e ∧ z t e ≤ 1) :
      let c : ℝ := m/(3*m+2*(T:ℝ))
      let L := log (4+2*(T:ℝ)/m)
      let g := fun t e => b (depth e) t / (m + n t e)
      let d := fun t e => if e = idx ⟨depth e, hit (depth e) t⟩ then 1/(q t e + g t e) else 0
      let ℓ := fun t e => z t e*d t e
      let B := fun x v : ℝ => (x+c)*(log (x+c) - log (v+c)) - x+v
      let r := fun h t => √((1+(k h t:ℝ))/T)
      let w := fun t e => (if 0 < n t e then m else 0) + n t e
      let lam := fun t e => r (depth e) t * w t e
      let F := fun t (x : E → ℝ) =>
        ∑ s ∈ range t, ∑ e, (x e * ℓ s e + (lam (s+1) e-lam s e)*B (x e) (q s e))
      (∀ t < T, ∀ e, n (t+1) e = n t e + d t e) →
      (∀ t ≤ T, ∀ x ∈ Q, F t (q t) ≤ F t x) →
      ∀ u ∈ Q, (∑ t ∈ range T, ∑ e, (q t e-u e)*ℓ t e) ≤
        ∑ h, ((6*L+7)*T*√((1+(V h:ℝ))/T) + L*√((T:ℝ)*V h)) := by
    have mp : 0 < m := lt_of_lt_of_le zero_lt_one hm1
    have variational {E : Type} [Fintype E] (T : ℕ) (Q : Set (E → ℝ)) (hQ : Convex ℝ Q)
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
    have charges (T V : ℕ) (hT : 0 < T) (hV : m * V ≤ T)
        (q n P g z : ℕ → Fin V → ℝ) (u : Fin V → ℝ)
        (hit : ℕ → Fin V) (k : ℕ → ℕ)
        (hk : Monotone k) (hkT : k T = V)
        (hrank : ∀ t ≤ T, ∀ i : Fin V, 0 < n t i ↔ i.val < k t)
        (hq : ∀ t < T, ∀ i, 0 ≤ q t i ∧ q t i ≤ 1)
        (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
        (hn0 : ∀ i, n 0 i = 0)
        (hcumul : ∀ t ≤ T, ∀ i, n t i ≤ 2*m+2*P t i ∧ P t i ≤ T)
        (hmass : ∀ t < T, ∑ i, q t i * P t i ≤ T)
        (hmassU : ∑ i, u i * P T i ≤ T)
        (hg : ∀ t < T, ∀ i, m/(m+n t i) ≤ g t i)
        (hz : ∀ t < T, ∀ i, 0 ≤ z t i ∧ z t i ≤ 1) :
        let c : ℝ := m/(3*m+2*(T:ℝ))
        let L := log (4+2*(T:ℝ)/m)
        let d := fun (t : ℕ) (i : Fin V) => if i = hit t then 1/(q t i + g t i) else 0
        let B := fun x v : ℝ => (x+c)*(log (x+c) - log (v+c)) - x+v
        let r := fun t => √((1+(k t:ℝ))/T)
        let w := fun t i => (if 0 < n t i then m else 0) + n t i
        let lam := fun t i => r t * w t i
        (∀ t < T, ∀ i, n (t+1) i = n t i + d t i) →
        (∑ t ∈ range T, ∑ i, (lam (t+1) i - lam t i) * B (u i) (q t i)) ≤
          (6*L+7)*T*r T ∧
        (∑ t ∈ range T, ∑ i, (q t i+c)*(z t i*d t i)^2 / (2*lam (t+1) i)) ≤
          L*√((T:ℝ)*V) := by
      intro c L d B r w lam hstep
      have tpos : (0:ℝ) < T := by exact_mod_cast hT
      have vT : m*(V:ℝ) ≤ T := hV
      have cp : 0 < c := by unfold c; positivity
      have lpos : 0 ≤ L := log_nonneg (by linarith [show 0 ≤ 2*(T:ℝ)/m by positivity])
      have rp (t : ℕ) : 0 < r t := by unfold r; positivity
      have rm : Monotone r := by
        intro t s h
        apply sqrt_le_sqrt
        exact div_le_div_of_nonneg_right (by gcongr; exact hk h) tpos.le
      have nn (t : ℕ) (ht : t ≤ T) (i : Fin V) : 0 ≤ n t i := by
        induction t with
        | zero => rw [hn0]
        | succ t ih =>
          have h : t < T := ht
          have pn := ih h.le
          have pg : 0 < g t i := lt_of_lt_of_le (by positivity) (hg t h i)
          have pq := (hq t h i).1
          rw [hstep t h i]
          unfold d
          split <;> positivity
      have upper (t : ℕ) (ht : t ≤ T) (i : Fin V) : m + n t i ≤ 3*m+2*(T:ℝ) := by
        obtain ⟨p,b⟩ := hcumul t ht i
        linarith only [p,b]
      have gg (t : ℕ) (ht : t < T) (i : Fin V) : c ≤ g t i :=
        (div_le_div_of_nonneg_left mp.le (by linarith [nn t ht.le i]) (upper t ht.le i)).trans (hg t ht i)
      have gp (t : ℕ) (ht : t < T) (i : Fin V) : 0 < q t i + g t i :=
        add_pos_of_nonneg_of_pos (hq t ht i).1 (cp.trans_le (gg t ht i))
      have dn (t : ℕ) (ht : t < T) (i : Fin V) : 0 ≤ d t i := by
        have := gp t ht i
        unfold d
        split <;> positivity
      let a := fun t i => if 0 < n t i then m else 0
      have an (t : ℕ) (i : Fin V) : 0 ≤ a t i ∧ a t i ≤ m := by
        unfold a; split <;> constructor <;> linarith
      have am (t : ℕ) (ht : t < T) (i : Fin V) : a t i ≤ a (t+1) i := by
        by_cases h : 0 < n t i
        · have h' : 0 < n (t+1) i := by rw [hstep t ht]; exact add_pos_of_pos_of_nonneg h (dn t ht i)
          simp [a,h,h']
        · simpa [a,h] using (an (t+1) i).1
      have wn (t : ℕ) (ht : t ≤ T) (i : Fin V) : 0 ≤ w t i :=
        add_nonneg (an t i).1 (nn t ht i)
      have wm (t : ℕ) (ht : t < T) (i : Fin V) : w t i ≤ w (t+1) i := by
        change a t i + n t i ≤ a (t+1) i + n (t+1) i
        rw [hstep t ht i]
        exact add_le_add (am t ht i) (le_add_of_nonneg_right (dn t ht i))
      have lm (t : ℕ) (ht : t < T) (i : Fin V) : 0 ≤ lam (t+1) i - lam t i :=
        sub_nonneg.mpr (mul_le_mul (rm (Nat.le_succ t)) (wm t ht i) (wn t ht.le i) (rp _).le)
      have wt (t : ℕ) (ht : t ≤ T) (x : Fin V → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
          (hm : ∑ i, x i * P t i ≤ T) : ∑ i, w t i * x i ≤ 3*m*(V:ℝ) + 2*T := by
        calc
          _ ≤ ∑ i : Fin V, (3*m + 2*(x i * P t i)) := by
            apply sum_le_sum
            intro i _
            have hh : w t i ≤ 3*m+2*P t i := add_le_add (an t i).2 (hcumul t ht i).1 |>.trans
              (by linarith)
            have hs := mul_le_mul_of_nonneg_right hh (hx i).1
            linarith only [hs,mul_le_mul_of_nonneg_left (hx i).2 mp.le]
          _ ≤ _ := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
            simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
            linarith
      have wc : ∑ i : Fin V, w T i * c ≤ m*V := by
        calc
          _ ≤ ∑ _ : Fin V, m := by
            apply sum_le_sum
            intro i _
            have hh := upper T le_rfl i
            have h : w T i ≤ 3*m+2*(T:ℝ) :=
              (add_le_add_left (an T i).2 (n T i)).trans hh
            unfold c
            rw [← mul_div_assoc, mul_comm, div_le_iff₀ (by positivity)]
            exact mul_le_mul_of_nonneg_left h mp.le
          _ = _ := by simp [mul_comm]
      have single (t : ℕ) (ht : t < T) : ∑ i, d t i * q t i ≤ 1 := by
        have hgp := gp t ht (hit t)
        have hgg := cp.trans_le (gg t ht (hit t))
        simp [d, ite_mul]
        rw [inv_mul_eq_div]
        exact (div_le_one hgp).mpr (by linarith)
      have old := wt T le_rfl u hu hmassU
      have coord (t : ℕ) (ht : t < T) (i : Fin V) :
          (lam (t+1) i - lam t i)*q t i ≤
            r T * ((a (t+1) i - a t i) + d t i * q t i) +
            (r (t+1) - r t)*(w t i * q t i) := by
        have h1 := mul_le_mul_of_nonneg_right (rm ht)
          (mul_nonneg (sub_nonneg.mpr (wm t ht i)) (hq t ht i).1)
        have h2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
          (sub_nonneg.mpr (am t ht i)) (hq t ht i).2) (rp T).le
        have h3 : w (t+1) i - w t i = a (t+1) i - a t i + d t i := by
          change a (t+1) i + n (t+1) i - (a t i + n t i) = _
          rw [hstep t ht i]
          ring
        rw [h3] at h1
        unfold lam
        linarith only [h1,h2,congrArg (fun x => r (t+1) * (x*q t i)) h3]
      have times (t : ℕ) (ht : t < T) :
          ∑ i, (lam (t+1) i - lam t i)*q t i ≤
            r T * ((∑ i, (a (t+1) i - a t i)) + 1) +
            (r (t+1) - r t)*(3*m*V+2*(T:ℝ)) := by
        refine le_trans (sum_le_sum (s := univ) (fun i _ => coord t ht i)) ?_
        rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (add_le_add_right (single t ht) _) (rp T).le
        · exact mul_le_mul_of_nonneg_left (wt t ht.le _ (hq t ht) (hmass t ht))
            (sub_nonneg.mpr (rm (Nat.le_succ t)))
      have count : (∑ t ∈ range T, ∑ i, (a (t+1) i - a t i)) = m*(V:ℝ) := by
        rw [sum_comm]
        have seen (i : Fin V) : a T i = m := by
          have hh := (hrank T le_rfl i).mpr (by rw [hkT]; exact i.isLt)
          simp [a,hh]
        have unseen (i : Fin V) : a 0 i = 0 := by simp [a,hn0]
        have tel (i : Fin V) : (∑ t ∈ range T, (a (t+1) i - a t i)) = m := by
          rw [sum_range_sub (fun k => a k i) T,seen,unseen,sub_zero]
        simp_rw [tel]
        simp [mul_comm]
      have centers : (∑ t ∈ range T, ∑ i, (lam (t+1) i - lam t i)*q t i) ≤
          r T * (m*V+T) + (r T-r 0)*(3*m*V+2*(T:ℝ)) := by
        refine le_trans (sum_le_sum (fun t ht => times t (mem_range.mp ht))) ?_
        rw [sum_add_distrib,← mul_sum,← sum_mul,sum_range_sub r,sum_add_distrib,count]
        simp
      have bupper (t : ℕ) (ht : t < T) (i : Fin V) :
          B (u i) (q t i) ≤ (u i+c)*L + q t i := by
        have hu0 := (hu i).1
        have hq0 := (hq t ht i).1
        have d1 : 0 < u i + c := by positivity
        have d2 : 0 < q t i + c := by positivity
        have h := Real.log_le_log (div_pos d1 d2)
          (div_le_div₀ (by linarith : 0 ≤ 1+c) (show u i+c ≤ 1+c by linarith [(hu i).2])
            cp (by linarith : c ≤ q t i+c))
        have cl : (1+c)/c = 4+2*(T:ℝ)/m := by unfold c; field_simp; ring
        rw [cl,Real.log_div d1.ne' d2.ne'] at h
        unfold B L
        linarith only [hu0, mul_le_mul_of_nonneg_left h d1.le]
      have telesc : (∑ t ∈ range T, ∑ i, (lam (t+1) i - lam t i)*(u i+c)) ≤
          r T * (4*m*V+2*(T:ℝ)) := by
        rw [sum_comm]
        have hel (i : Fin V) : (∑ t ∈ range T, (lam (t+1) i - lam t i)*(u i+c)) =
            r T*(w T i*u i+w T i*c) := by
          rw [← sum_mul,sum_range_sub (fun k => lam k i)]
          have h0 : lam 0 i = 0 := by simp [lam,w,hn0]
          rw [h0,sub_zero]
          dsimp [lam]
          ring
        simp_rw [hel]
        rw [← mul_sum,sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (by linarith only [wc,old]) (rp T).le
      have penalty : (∑ t ∈ range T, ∑ i, (lam (t+1) i - lam t i) * B (u i) (q t i)) ≤
          (6*L+7)*T*r T := by
        calc
          _ ≤ ∑ t ∈ range T, ∑ i, ((lam (t+1) i - lam t i)*(u i+c)*L +
              (lam (t+1) i - lam t i)*q t i) := by
            apply sum_le_sum
            intro t ht
            apply sum_le_sum
            intro i _
            rw [mul_assoc, ← mul_add]
            exact mul_le_mul_of_nonneg_left (bupper t (mem_range.mp ht) i) (lm t (mem_range.mp ht) i)
          _ ≤ _ := by
            simp_rw [sum_add_distrib,← sum_mul]
            have h1 := mul_le_mul_of_nonneg_right telesc lpos
            have h2 := mul_le_mul_of_nonneg_left vT (rp T).le
            have h3 := mul_le_mul_of_nonneg_right h2 lpos
            have h4 : 0 ≤ r 0 * (3*m*V + 2*(T:ℝ)) := mul_nonneg (rp 0).le (by positivity)
            linarith only [centers,h1,h2,h3,h4]
      have singleCost (t : ℕ) (ht : t < T) (i : Fin V) :
          (q t i+c)*(z t i*d t i)^2 / (2*lam (t+1) i) ≤
            (√(T:ℝ)/2) * (1 / √(↑(i.val+1):ℝ)) * (d t i / (m+n (t+1) i)) := by
        rcases (dn t ht i).eq_or_lt with he | hp
        · simp [← he]
        have hn' := nn t ht.le i
        have hg' := gp t ht i
        have hn : 0 < n (t+1) i := by rw [hstep t ht]; exact add_pos_of_nonneg_of_pos hn' hp
        have hl : lam (t+1) i = r (t+1) * (m+n (t+1) i) := by simp [lam,w,hn]
        have rq : q t i + c ≤ q t i + g t i := add_le_add_right (gg t ht i) _
        have hq0 := (hq t ht i).1
        have zv := hz t ht i
        have ds : d t i = 1/(q t i + g t i) := by
          by_cases hh : i = hit t
          · simp [d, hh]
          · simp [d,hh] at hp
        have hnum : (q t i+c)*(z t i*d t i)^2 ≤ d t i := by
          have zh : (z t i*d t i)^2 ≤ (d t i)^2 :=
            pow_le_pow_left₀ (mul_nonneg zv.1 hp.le) (mul_le_of_le_one_left hp.le zv.2) _
          calc
            _ ≤ (q t i + g t i)*(d t i)^2 := mul_le_mul rq zh (sq_nonneg _) hg'.le
            _ = d t i := by rw [ds]; field_simp
        have hrank' := (hrank (t+1) ht i).mp hn
        have hr : √(↑(i.val+1):ℝ) ≤ √(T:ℝ) * r (t+1) := by
          unfold r
          rw [sqrt_div (by positivity), mul_div_cancel₀ _ (show √(T:ℝ) ≠ 0 by positivity)]
          apply sqrt_le_sqrt
          have h : (↑(i.val+1):ℝ) ≤ k (t+1) := by exact_mod_cast hrank'
          linarith
        have rpos := rp (t+1)
        rw [hl]
        refine le_trans (div_le_div_of_nonneg_right hnum (by positivity)) ?_
        have s : 0 < √(↑(i.val+1):ℝ) := by positivity
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right hr hp.le, hr]
      have logTel (i : Fin V) :
          (∑ t ∈ range T, d t i / (m + n (t+1) i)) ≤ L := by
        calc
          _ ≤ ∑ t ∈ range T, (log (m+n (t+1) i) - log (m+n t i)) := by
            apply sum_le_sum
            intro t ht
            have h := mem_range.mp ht
            have A : 0 < m+n t i := by linarith [nn t h.le i]
            have R : 0 < m+n (t+1) i := by linarith [nn (t+1) h i]
            have h' := Real.log_le_sub_one_of_pos (div_pos A R)
            rw [Real.log_div A.ne' R.ne'] at h'
            have e : d t i / (m+n (t+1) i) + (m+n t i)/(m+n (t+1) i) = 1 := by
              rw [← add_div, div_eq_iff R.ne', hstep t h i]
              ring
            linarith
          _ ≤ L := by
            rw [sum_range_sub (fun k => log (m+n k i)), hn0,add_zero]
            have pp : 0 < m+n T i := add_pos_of_pos_of_nonneg mp (nn T le_rfl i)
            rw [← log_div pp.ne' mp.ne']
            unfold L
            apply log_le_log (div_pos pp mp)
            rw [div_le_iff₀ mp, add_mul, div_mul_cancel₀ _ mp.ne']
            linarith [upper T le_rfl i]
      have rankTel : (∑ i : Fin V, 1 / √(↑(i.val+1):ℝ)) ≤ 2 * √(V:ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun j => 1 / √(↑(j+1):ℝ)) V]
        calc
          _ ≤ ∑ j ∈ range V, (2 * √(↑(j+1):ℝ) - 2 * √(j:ℝ)) := by
            apply sum_le_sum
            intro j _
            have A := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
            have R := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (j+1))
            have K : (↑(j+1) : ℝ) = j + (1:ℝ) := by simp
            rw [div_le_iff₀ (by positivity : 0 < √(↑(j+1):ℝ))]
            nlinarith only [A,R,K,sq_nonneg (√(↑(j+1):ℝ) - √(j:ℝ))]
          _ = _ := by
            rw [sum_range_sub (fun j => 2 * √(j:ℝ))]
            simp
      refine ⟨penalty,?_⟩
      rw [sum_comm]
      calc
        _ ≤ ∑ i : Fin V, ((√(T:ℝ)/2) * (1 / √(↑(i.val+1):ℝ)) * L) := by
          apply sum_le_sum
          intro i _
          refine le_trans (sum_le_sum (fun t ht => singleCost t (mem_range.mp ht) i)) ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (logTel i) (by positivity)
        _ ≤ L*√((T:ℝ)*V) := by
          rw [← sum_mul,← mul_sum,sqrt_mul tpos.le]
          have h := mul_le_mul_of_nonneg_left rankTel (show 0 ≤ √(T:ℝ)/2 by positivity)
          linarith only [mul_le_mul_of_nonneg_right h lpos]
    intro c L g d ℓ B r w lam F hstep hmin u hu
    have tpos : (0:ℝ) < T := by exact_mod_cast hT
    have rpos (h : Fin H) (t : ℕ) : 0 < r h t := by unfold r; positivity
    have nn (t : ℕ) (ht : t ≤ T) (e : E) : 0 ≤ n t e := by
      induction t with
      | zero => rw [hn0]
      | succ t ih =>
        have h : t < T := ht
        have pn := ih h.le
        have bp : 0 < b (depth e) t := lt_of_lt_of_le mp (hb _ _ h)
        have pg : 0 < g t e := by unfold g; positivity
        have pq := (hbox _ (hqn t h.le) e).1
        rw [hstep t h e]
        unfold d
        split <;> positivity
    have dn (t : ℕ) (ht : t < T) (e : E) : 0 ≤ d t e := by
      have pq := (hbox _ (hqn t ht.le) e).1
      have bp : 0 < b (depth e) t := lt_of_lt_of_le mp (hb _ _ ht)
      have pn := nn t ht.le e
      have pg : 0 < g t e := by unfold g; positivity
      unfold d
      split <;> positivity
    have lnn (t : ℕ) (ht : t < T) (e : E) : 0 ≤ lam (t+1) e := by
      have hn := nn (t+1) ht e
      apply mul_nonneg (rpos _ _).le
      unfold w
      split <;> positivity
    have visit (t : ℕ) (ht : t < T) (e : E) (he : 0 < ℓ t e) : 0 < lam (t+1) e := by
      have dp : 0 < d t e := by
        by_contra! h
        exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (hz t ht e).1 h)) he
      have hn : 0 < n (t+1) e := by rw [hstep t ht]; exact add_pos_of_nonneg_of_pos (nn t ht.le e) dp
      apply mul_pos (rpos _ _)
      unfold w
      split <;> positivity
    have comp := variational T Q hQ (fun x hx e => (hbox x hx e).1) q ℓ lam c
      (by unfold c; positivity) hqn (by intro i; simp [lam,w,hn0]) lnn
      (fun t ht i => mul_nonneg (hz t ht i).1 (dn t ht i)) visit hmin u hu
    let A := fun t e => (lam (t+1) e-lam t e)*B (u e) (q t e)
    let S := fun t e => (q t e+c)*(ℓ t e)^2 / (2*lam (t+1) e)
    have reduce (t : ℕ) (ht : t < T) :
        ∑ e, (A t e + S t e) = ∑ h, ∑ j : Fin (V h), (A t (idx ⟨h,j⟩) + S t (idx ⟨h,j⟩)) := by
      rw [← Fintype.sum_sigma (fun p => A t (idx p) + S t (idx p))]
      symm
      refine Fintype.sum_of_injective idx hi _ _ ?_ (fun _ => rfl)
      intro e he
      have dz (s : ℕ) : d s e = 0 := by
        have H : e ≠ idx ⟨depth e, hit (depth e) s⟩ := fun a => he ⟨_, a.symm⟩
        simp [d,H]
      have nz (s : ℕ) (hs : s ≤ T) : n s e = 0 := by
        induction s with
        | zero => exact hn0 e
        | succ s ih => rw [hstep s hs, dz, ih (by omega), add_zero]
      simp [A,S,ℓ,dz,lam,w,nz t ht.le,nz (t+1) ht]
    have mass (h : Fin H) (t : ℕ) (ht : t ≤ T) (x : E → ℝ) (hx : x ∈ Q) :
        (∑ j : Fin (V h), x (idx ⟨h,j⟩)*P t (idx ⟨h,j⟩)) ≤ T := by
      let v := fun j : Fin (V h) => idx ⟨h,j⟩
      have vinj : Function.Injective v := by
        intro i j e
        simpa using hi (a₁ := ⟨h,i⟩) (a₂ := ⟨h,j⟩) e
      let f := fun e => if depth e = h then x e * P t e else 0
      have fe (j : Fin (V h)) : x (idx ⟨h,j⟩)*P t (idx ⟨h,j⟩) = f (v j) := by
        simp [f,v,hdepth]
      simp_rw [fe]
      rw [← sum_image vinj.injOn]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_) ?_
      · intro e _ _
        unfold f
        split
        · exact mul_nonneg (hbox _ hx e).1 (hcumul t ht e).2.1
        · exact le_rfl
      · change ∑ e, (if depth e = h then x e*P t e else 0) ≤ T
        rw [hm t ht x hx h]
        exact_mod_cast ht
    apply le_trans comp
    change (∑ t ∈ range T, ∑ e, A t e)+(∑ t ∈ range T, ∑ e, S t e) ≤ _
    rw [← sum_add_distrib]
    calc
      _ = ∑ t ∈ range T, ∑ h, ∑ j : Fin (V h), (A t (idx ⟨h,j⟩) + S t (idx ⟨h,j⟩)) := by
        apply sum_congr rfl
        intro t ht
        rw [← sum_add_distrib, reduce t (mem_range.mp ht)]
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro h _
        let v := fun j : Fin (V h) => idx ⟨h,j⟩
        have D (t : ℕ) (i : Fin (V h)) :
            (if i = hit h t then 1/(q t (v i) + g t (v i)) else 0) = d t (v i) := by
          let pick := fun a => idx ⟨a, hit a t⟩
          have hdp : pick (depth (v i)) = idx ⟨h,hit h t⟩ := congrArg pick (hdepth h i)
          change _ = if v i = pick (depth (v i)) then 1/(q t (v i)+g t (v i)) else 0
          rw [hdp]
          unfold v
          simp [hi.eq_iff]
        have J := charges T (V h) hT (hV h) (fun t j => q t (v j)) (fun t j => n t (v j))
          (fun t j => P t (v j)) (fun t j => g t (v j)) (fun t j => z t (v j)) (fun j => u (v j))
          (hit h) (k h) (hk h) (hkT h) (hrank h)
          (fun t ht j => hbox _ (hqn t ht.le) (v j)) (fun j => hbox _ hu (v j))
          (fun j => hn0 (v j))
          (fun t ht i => ⟨(hcumul t ht (v i)).1,(hcumul t ht (v i)).2.2.trans (by exact_mod_cast ht)⟩)
          (fun t ht => mass h t ht.le _ (hqn t ht.le)) (mass h T le_rfl _ hu)
          (fun t ht i => div_le_div_of_nonneg_right (hb _ _ ht) (by linarith [nn t ht.le (v i)]))
          (fun t ht i => hz t ht (v i))
          (fun t ht i => by dsimp only; rw [D,hstep t ht])
        have hJ := add_le_add J.1 J.2
        have hv (j : Fin (V h)) : depth (v j) = h := hdepth h j
        change ∑ t ∈ range T, ∑ j : Fin (V h), (A t (v j) + S t (v j)) ≤ _
        simp only [A,S,ℓ,B,c,lam,r,w,hv,sum_add_distrib,L]
        simp only [D,hkT h] at hJ
        exact hJ
  have rank {E : Type} [DecidableEq E] (T : ℕ) (pick : ℕ → E)
      (q n : ℕ → E → ℝ) (I κ m : ℝ)
      (ht : 0 < T) (hi : 0 < I) (hk : 0 ≤ κ) (hm : 0 < m)
      (hq : ∀ t < T, ∀ e, 0 ≤ q t e) (hinit : ∀ e, n 0 e = 0) :
      let S := fun t => (range t).image pick
      let k := fun t => (S t).card
      let b := fun t => 4*I + κ / √((1+(k t:ℝ))/T)
      let g := fun t e => b t / (m+n t e)
      let β := fun t => 4*I + κ * √(T:ℝ) / √((k t:ℝ)+1)
      (∀ t < T, ∀ e, n (t+1) e = n t e + if pick t = e then 1/(q t e+g t e) else 0) →
      Monotone k ∧ 1 ≤ k T ∧ k T ≤ T ∧
      ∃ idx : ℕ → E, ∃ A : ℕ → ℕ,
        Set.InjOn idx (Set.Iio (k T)) ∧
        (∀ t < T, A t < k T ∧ A t ≤ k t ∧ idx (A t) = pick t) ∧
        (∀ t ≤ T, ∀ j < k T, 0 < n t (idx j) ↔ j < k t) ∧
        (∀ e, e ∈ S T ↔ ∃ j < k T, idx j = e) ∧
        (∀ t < T, g t (pick t) = β t / (m*(1+n t (idx (A t))/m))) ∧
        (∀ j < k T, ∀ t < T,
          n (t+1) (idx j)/m = n t (idx j)/m + if A t = j then
            1 / (m*q t (pick t) + β t / (1 + n t (idx j)/m)) else 0) := by
    intro S k b g β update
    have rank (T : ℕ) (pick : ℕ → E)
        (d n : ℕ → E → ℝ)
        (hinit : ∀ e, n 0 e = 0)
        (hd : ∀ t < T, ∀ e, 0 < d t e)
        (hstep : ∀ t < T, ∀ e, n (t+1) e = n t e + if pick t = e then d t e else 0) :
        let S := fun t => (range t).image pick
        let k := fun t => (S t).card
        Monotone k ∧ k T ≤ T ∧
        ∃ idx : ℕ → E, ∃ A : ℕ → ℕ,
          Set.InjOn idx (Set.Iio (k T)) ∧
          (∀ t < T, A t < k T ∧ A t ≤ k t ∧ idx (A t) = pick t) ∧
          (∀ t ≤ T, ∀ j < k T, 0 < n t (idx j) ↔ j < k t) ∧
          (∀ e, e ∈ S T ↔ ∃ j < k T, idx j = e) := by
      intro S k
      have sm : Monotone S := fun _ _ h => image_mono pick (range_mono h)
      have km : Monotone k := fun _ _ h => card_le_card (sm h)
      have ss (t : ℕ) : S (t+1) = insert (pick t) (S t) := by
        simp [S, range_add_one]
      have small (t : ℕ) : k t ≤ t := card_image_le.trans (card_range t).le
      have add (t : ℕ) : k (t+1) ≤ k t + 1 := by
        unfold k
        rw [ss]
        exact card_insert_le _ _
      have enum (s : ℕ) : ∃ f : ℕ → E, ∀ t ≤ s, (range (k t)).image f = S t := by
        induction s with
        | zero =>
          refine ⟨pick, ?_⟩
          intro t ht
          have : t = 0 := by omega
          simp [this,S,k]
        | succ s ih =>
          obtain ⟨f,hf⟩ := ih
          by_cases existsAlready : pick s ∈ S s
          · have same : S (s+1) = S s := (ss s).trans (insert_eq_of_mem existsAlready)
            refine ⟨f,fun t ht => ?_⟩
            rcases ht.eq_or_lt with rfl | lt
            · unfold k; rw [same]; exact hf _ le_rfl
            exact hf _ (Nat.le_of_lt_succ lt)
          · let g := Function.update f (k s) (pick s)
            have eqold (t : ℕ) (ht : t ≤ s) : (range (k t)).image g = S t := by
              rw [← hf t ht]
              apply image_congr
              intro j hj
              exact Function.update_of_ne (ne_of_lt ((mem_range.mp hj).trans_le (km ht))) _ _
            refine ⟨g,fun t ht => ?_⟩
            rcases ht.eq_or_lt with rfl | lt
            · have next : k (s+1) = k s+1 := by
                unfold k; rw [ss,card_insert_of_notMem existsAlready]
              rw [next,range_add_one,image_insert,eqold s le_rfl,ss]
              simp [g]
            exact eqold _ (Nat.le_of_lt_succ lt)
      obtain ⟨f,hf⟩ := enum T
      have inj : Set.InjOn f (↑(range (k T))) := by
        apply card_image_iff.mp
        rw [hf T le_rfl,card_range]
      have loc (t : ℕ) (ht : t < T) : ∃ j, j < k (t+1) ∧ f j = pick t := by
        have mem : pick t ∈ S (t+1) := by rw [ss]; simp
        rw [← hf (t+1) ht] at mem
        simpa using mem_image.mp mem
      let A := fun t => if ht : t < T then (loc t ht).choose else 0
      have sign (t : ℕ) (ht : t ≤ T) (e : E) :
          0 ≤ n t e ∧ (0 < n t e ↔ e ∈ S t) := by
        induction t with
        | zero => simp [hinit,S]
        | succ t ih =>
          obtain ⟨pos,eq⟩ := ih (by omega)
          rw [hstep t ht,ss]
          by_cases hit : pick t = e
          · rw [if_pos hit,hit]
            simp only [mem_insert_self]
            exact ⟨add_nonneg pos (hd t ht e).le,iff_true_intro (add_pos_of_nonneg_of_pos pos (hd t ht e))⟩
          · simp [hit,Ne.symm hit,eq,pos]
      refine ⟨km,small T,f,A,by simpa using inj,?_,?_,?_⟩
      · intro t ht
        simp only [A,dif_pos ht]
        obtain ⟨hj,eq⟩ := (loc t ht).choose_spec
        exact ⟨hj.trans_le (km ht),Nat.le_of_lt_succ (hj.trans_le (add t)),eq⟩
      · intro t ht j hj
        rw [(sign t ht (f j)).2,← hf t ht,mem_image]
        constructor
        · rintro ⟨i,hi,eq⟩
          have h := inj (mem_range.mpr ((mem_range.mp hi).trans_le (km ht))) (mem_range.mpr hj) eq
          exact h ▸ mem_range.mp hi
        · intro lt; exact ⟨j,mem_range.mpr lt,rfl⟩
      · intro e
        rw [← hf T le_rfl,mem_image]
        simp
    let d := fun t e => 1/(q t e + g t e)
    have dp (t) (lt : t < T) (e) (hn : 0 ≤ n t e) : 0 < d t e := by
      have := hq t lt e
      unfold d g b
      positivity
    have pos (t : ℕ) (le : t ≤ T) (e) : 0 ≤ n t e := by
      induction t with
      | zero => rw [hinit]
      | succ t ih =>
        have hn := ih (by omega)
        rw [update t le]
        apply add_nonneg hn
        split
        · exact (dp t le e hn).le
        · exact le_rfl
    obtain ⟨mono,cap,idx,A,inj,hit,seen,full⟩ :=
      rank T pick d n hinit (fun t l e => dp t l e (pos t l.le e)) (by simpa only [d] using update)
    have eq (t) : b t = β t := by
      unfold b β
      rw [add_comm (1:ℝ), Real.sqrt_div (by positivity),div_div_eq_mul_div]
    refine ⟨mono,Nat.succ_le_iff.mpr (lt_of_le_of_lt (Nat.zero_le _) (hit 0 ht).1),cap,idx,A,inj,hit,seen,full,?_,?_⟩
    · intro t lt
      rw [(hit t lt).2.2]
      unfold g
      rw [eq,mul_add,mul_one,mul_div_cancel₀ _ hm.ne']
    · intro j hj t lt
      have iff : pick t = idx j ↔ A t = j := by
        rw [← (hit t lt).2.2]
        exact ⟨fun h => inj (hit t lt).1 hj h,congrArg idx⟩
      rw [update t lt,add_div]
      simp only [iff]
      by_cases h : A t = j
      · have he := iff.mpr h
        rw [if_pos h,if_pos h,he]
        unfold g
        have hn := pos t lt.le (idx j)
        have rat : β t / (1+n t (idx j)/m) = m*(β t/(m+n t (idx j))) := by
          field_simp
        rw [eq,rat,← mul_add,div_div,mul_comm m]
      · simp [h]
  intro E _ _ T H I κ m hm1 hmI hk hT Q hQ hbox q n p pick z hqn hn0 hp hmass hz
    k V c L r b g d ℓ B w lam F hstep hmin hc hV u hu
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hi : 0 < I := by linarith only [hm,hmI]
  have hb (h t) (_ : t < T) : m ≤ b h t := by
    refine le_trans hmI (le_add_of_nonneg_right ?_)
    unfold r
    positivity
  have ranked (h : Fin H) :
      Monotone (k h) ∧ 1 ≤ V h ∧
        ∃ f : ℕ → E, ∃ a : ℕ → ℕ,
          Set.InjOn f (Set.Iio (V h)) ∧
          (∀ t < T, a t < V h ∧ f (a t) = pick t h) ∧
          (∀ t ≤ T, ∀ j < V h, 0 < n t (h,f j) ↔ j < k h t) := by
    obtain ⟨mono,one,_,f,a,inj,hit,seen,_⟩ :=
      rank T (fun t => pick t h) (fun t e => q t (h,e)) (fun t e => n t (h,e))
        I κ m hT hi hk hm (fun t ht e => (hbox _ (hqn t ht.le) (h,e)).1)
        (fun e => hn0 (h,e)) (fun t ht e => hstep t ht (h,e))
    exact ⟨mono,one,f,a,inj,fun t ht => ⟨(hit t ht).1,(hit t ht).2.2⟩,seen⟩
  choose f A hs using fun h => (ranked h).2.2
  let idx := fun j : Σ h : Fin H, Fin (V h) => (j.1, f j.1 j.2.val)
  have inj : Function.Injective idx := by
    rintro ⟨h,i⟩ ⟨h',j⟩ e
    change (h,f h i.val) = (h',f h' j.val) at e
    obtain ⟨rfl,eq⟩ := Prod.mk.inj e
    have ij : i = j := Fin.ext ((hs h).1 i.isLt j.isLt eq)
    rw [ij]
  let hit := fun h t => if lt : t < T then
      (⟨A h t, ((hs h).2.1 t lt).1⟩ : Fin (V h)) else ⟨0,(ranked h).2.1⟩
  have seen (h t) (ht : t < T) : idx ⟨h,hit h t⟩ = (h,pick t h) := by
    simp only [idx, hit, dif_pos ht, ((hs h).2.1 t ht).2]
  let P := fun t i => ∑ s ∈ range t, p s i
  have cumul (t : ℕ) (ht : t ≤ T) (e : Fin H × E) :
      n t e ≤ 2*m+2*P t e ∧ 0 ≤ P t e ∧ P t e ≤ t := by
    refine ⟨?_, sum_nonneg (fun s hs => (hp s ((mem_range.mp hs).trans_le ht) e).1),?_⟩
    · cases t with
      | zero => simp [P, hn0, hm.le]
      | succ s => exact hc s ht e
    · simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
        sum_le_sum (s := range t) (fun s hs => (hp s ((mem_range.mp hs).trans_le ht) e).2)
  have mass (t : ℕ) (ht : t ≤ T) (x) (hx : x ∈ Q) (h : Fin H) :
      ∑ e : Fin H × E, (if e.1 = h then x e*P t e else 0) = t := by
    rw [Fintype.sum_prod_type, sum_eq_single h]
    · simp only [P,if_true,mul_sum]
      rw [sum_comm]
      rw [sum_congr rfl (fun s hs => hmass s ((mem_range.mp hs).trans_le ht) x hx h)]
      simp
    · intro a _ ha; simp [ha]
    · simp
  let D := fun t (e : Fin H × E) =>
    if e = idx ⟨e.1,hit e.1 t⟩ then 1/(q t e + g t e) else 0
  have dr (t) (ht : t < T) (e : Fin H × E) : d t e = D t e := by
    rcases e with ⟨a,y⟩
    simp only [d,D,seen a t ht,Prod.mk.injEq,true_and,eq_comm (a := y)]
  have lrel (t) (ht : t < T) (e : Fin H × E) : z t e.1*D t e = ℓ t e := by
    rw [← dr t ht e]
    unfold ℓ d
    by_cases h : pick t e.1 = e.2
    · simp [h,div_eq_mul_inv]
    · simp [h, Ne.symm h]
  let G := fun t (x : Fin H × E → ℝ) =>
    ∑ s ∈ range t, ∑ e, (x e * (z s e.1*D s e) + (lam (s+1) e-lam s e)*B (x e) (q s e))
  have geq (t) (ht : t ≤ T) (x) : G t x = F t x := by
    unfold G F
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro e _
    rw [lrel s ((mem_range.mp hs).trans_le ht)]
  have auxmin (t) (ht : t ≤ T) (x) (hx : x ∈ Q) : G t (q t) ≤ G t x := by
    rw [geq t ht,geq t ht]
    exact hmin t ht x hx
  have ans := charge T H m hm1 hT Q hQ hbox q n P (fun t e => z t e.1) b
    Prod.fst V idx inj (fun _ _ => rfl) hit k (fun h => (ranked h).1) (fun _ => rfl) hV
    (fun h t ht j => (hs h).2.2 t ht j.val j.isLt)
    hqn hn0 cumul mass hb (fun t ht e => hz t ht e.1)
    (fun t ht e => by rw [hstep t ht e,dr t ht e]) auxmin u hu
  refine le_trans (le_of_eq ?_) ans
  apply sum_congr rfl
  intro t ht
  change _ = ∑ e, (q t e - u e) * (z t e.1 * D t e)
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro e _
  rw [lrel t (mem_range.mp ht)]

end AdaptiveFTRL.Foundations.IndexedCharges
