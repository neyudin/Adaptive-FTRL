import Mathlib

namespace AdaptiveFTRL.Foundations.Regret
set_option autoImplicit false
set_option maxHeartbeats 4800000
open Finset Real
/- Regret for the virtual-count variant, simultaneous aggregation for both players.
   For K i > 0, x = 1-(sum of observed losses)/(K i) and
   p = 1-(conditional expected total loss)/(K i). R is the cumulative regret against a fixed
   comparator u and Rhat its estimated counterpart. hdiff gives the exact
   four-term decomposition, dropping only the nonpositive contributions
   of unsampled coordinates. hmass is the mass identity restricted to
   the V sampled coordinates in first-visit order. A is the zero-based
   rank of the observed coordinate and J the number of earlier distinct
   observations at that depth. Q is its mass and Z the observed loss.
   hDdef defines the loss removed by the offset. G, herr, hcnt and
   hest provide the inputs from concentration and stability. hgap is (3) at a
   maximizing comparator pair. The event below is uniform over all u.
   M is the virtual count and n the reach estimate divided by M.
   For the unit prior on all stages use M=1 and K i=H. Then hV automatically
   gives eligibility on every run. In the general case K i can restrict to
   the active suffix of depths and eligibility is tested on each path.
   K i=0 denotes an empty suffix (normalized losses can be identically zero).
   48 also suffices in place of 64 under the virtual-count hypotheses. -/
theorem result {Ω U : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
    (T H : ℕ) (hT : 0 < T) (hH : 0 < H)
    (K : Fin 2 → ℕ) (I L δ κ M : ℝ) (hM : 1 ≤ M) (hd : 0 < δ) (hd' : δ < 1)
    (eI : I = log (16 * H * ((T:ℝ)+1)^4 / δ)) (eL : L = log (4+2*(T:ℝ)/M))
    (hk : 1 ≤ κ)
    (x p : Fin 2 → ℕ → Ω → ℝ)
    (hx : ∀ i t, t < T → ∀ ω, x i t ω ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i t, t < T → ∀ ω, p i t ω ∈ Set.Icc (0:ℝ) 1)
    (hmean : ∀ i t, t < T → ∀ f : Ω → ℝ,
      (∀ ω η, p i t ω = p i t η →
        (∀ r < t, x i r ω = x i r η ∧ p i r ω = p i r η) → f ω = f η) →
      ∑ ω, w ω * (f ω * (x i t ω - p i t ω)) = 0)
    (V : (i : Fin 2) → Ω → Fin (K i) → ℕ)
    (hV : ∀ i ω h, 1 ≤ V i ω h ∧ V i ω h ≤ T)
    (R Rhat : Fin 2 → Ω → U → ℝ) (gap : Ω → ℝ)
    (hgap : ∀ ω, ∃ u : Fin 2 → U, T * gap ω = ∑ i, R i ω (u i))
    (D : (i : Fin 2) → Ω → Fin (K i) → ℝ)
    (m : (i : Fin 2) → Ω → U → Fin (K i) → ℕ → ℝ)
    (P err : (i : Fin 2) → Ω → Fin (K i) → ℕ → ℝ)
    (n : (i : Fin 2) → Ω → Fin (K i) → ℕ → ℕ → ℝ)
    (Q Z : (i : Fin 2) → Ω → Fin (K i) → ℕ → ℝ)
    (A J : (i : Fin 2) → Ω → Fin (K i) → ℕ → ℕ)
    (hhist : ∀ i ω h t, t < T → A i ω h t < V i ω h ∧
       A i ω h t ≤ J i ω h t ∧ 0 ≤ Q i ω h t ∧ Z i ω h t ∈ Set.Icc (0:ℝ) 1)
    (hinit : ∀ i ω h j, j < V i ω h → n i ω h j 0 = 0)
    (hupdate : ∀ i ω h j, j < V i ω h → ∀ t < T,
       let b := 4*I + κ*√(T:ℝ)/√((J i ω h t:ℝ)+1)
       n i ω h j (t+1) = n i ω h j t + if A i ω h t = j then
         1 / (M * Q i ω h t + b / (1 + n i ω h j t)) else 0)
    (hDdef : ∀ i ω h, D i ω h =
       ∑ t ∈ range T, (Z i ω h t - Q i ω h t * (Z i ω h t / (Q i ω h t +
         (4*I+κ*√(T:ℝ)/√((J i ω h t:ℝ)+1))/(M*(1+n i ω h (A i ω h t) t))))))
    (hmass : ∀ i ω u h, (∀ j < V i ω h, m i ω u h j ∈ Set.Icc (0:ℝ) 1) ∧
      ∑ j ∈ range (V i ω h), m i ω u h j * P i ω h j ≤ T)
    (hdiff : ∀ i ω u, R i ω u ≤ Rhat i ω u +
       K i * (∑ t ∈ range T, (x i t ω - p i t ω)) +
       ∑ h, (D i ω h + ∑ j ∈ range (V i ω h), m i ω u h j * err i ω h j))
    (G : Fin 2 → Ω → Prop) [∀ i ω, Decidable (G i ω)]
    (hG : ∀ i, (∑ ω, if G i ω then 0 else w ω) ≤
        2 * (H:ℝ) * T * (2*(T:ℝ)+1) * exp (-I))
    (hcnt : ∀ i ω, G i ω → ∀ h j, j < V i ω h →
       n i ω h j T ≤ 2+2*(T:ℝ)/M)
    (herr : ∀ i ω, G i ω → ∀ h j, j < V i ω h →
       err i ω h j ≤ 7 * I / (4 * I + κ / √((1+(V i ω h:ℝ))/T)) * (M+P i ω h j))
    (hest : ∀ i ω, G i ω → (∀ h, M * (V i ω h:ℝ) ≤ T) → ∀ u, Rhat i ω u ≤
       ∑ h, ((6*L+7) * T * √((1+(V i ω h:ℝ))/T) + L*√((T:ℝ)*V i ω h))) :
    let eligible := fun i ω => ∀ h, M * (V i ω h:ℝ) ≤ T
    let C := √2*(6*L+7)+L+√(8*I*L)+4*κ*L+14*√2*I/κ+√(I/2)
    let S := fun i ω => ∑ h, √((T:ℝ)*V i ω h)
    (κ = 1 → C ≤ 48*I) ∧ (κ = √(I/L) → C ≤ 48*√(I*L)) ∧
    (M = 1 → ∀ i ω, eligible i ω) ∧
    ∃ B : Fin 2 → Ω → Bool,
      (∀ i, (∑ ω, if B i ω then w ω else 0) ≤
        (2 * (H:ℝ) * T * (2*(T:ℝ)+1) + 1) * exp (-I)) ∧
      (∀ i ω, B i ω = false → eligible i ω → ∀ u, R i ω u ≤ C * S i ω) ∧
      (∑ ω, if B 0 ω || B 1 ω then w ω else 0) ≤ δ ∧
      (∀ ω, B 0 ω = false → B 1 ω = false → eligible 0 ω → eligible 1 ω →
         gap ω ≤ C / √(T:ℝ) * ∑ i, ∑ h, √(V i ω h:ℝ)) := by
  intro eligible C S
  have mp : 0 < M := by linarith
  have tpos : (0:ℝ) < T := by exact_mod_cast hT
  have hpos : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hl : 1 ≤ L := by
    rw [eL]
    exact (le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9, show (0:ℝ) ≤ 2*T/M by positivity])
  have hi : L ≤ I := by
    rw [eI,eL]
    apply log_le_log (by positivity)
    have cut : 2*(T:ℝ)/M ≤ 2*T := (div_le_iff₀ mp).mpr (by nlinarith)
    apply le_trans (add_le_add (le_refl _) cut)
    apply (le_div_iff₀ hd).mpr
    have hc := mul_le_mul_of_nonneg_left hd'.le (show 0 ≤ 4+2*(T:ℝ) by positivity)
    have hg := mul_le_mul_of_nonneg_right hpos (show 0 ≤ ((T:ℝ)+1)^4 by positivity)
    linarith [show (4:ℝ)+2*T ≤ 16*((T:ℝ)+1)^4 from by
      nlinarith [pow_nonneg tpos.le 3, pow_nonneg tpos.le 4]]
  have hI : 0 < I := by linarith
  have hL : 0 < L := by linarith
  have hκ : 0 < κ := by linarith
  have hIL : L ≤ √(I*L) := by
    exact (Real.le_sqrt hL.le (by positivity)).mpr (by nlinarith)
  have hLI : √(I*L) ≤ I := by
    exact Real.sqrt_le_iff.mpr ⟨hI.le,by nlinarith⟩
  have small : √(I/2) ≤ √(I*L) := sqrt_le_sqrt (by nlinarith)
  have bound (X : ℝ) (LX : L ≤ X) (sX : √(I*L) ≤ X)
      (k1 : κ*L ≤ X) (k2 : I/κ ≤ X) : C ≤ 48 * X := by
    have Xp : 0 ≤ X := by linarith
    have r2 : √2 ≤ (10:ℝ)/7 := Real.sqrt_le_iff.mpr (by norm_num)
    have r8 : √8 ≤ (3:ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    have l1 : √2*(6*L+7) ≤ (10:ℝ)/7 * (13*X) :=
      mul_le_mul r2 (by linarith) (by linarith) (by norm_num)
    have l2 : √(8*I*L) ≤ 3*X := by
      rw [mul_assoc, sqrt_mul (by norm_num)]
      exact mul_le_mul r8 sX (by positivity) (by norm_num)
    have l3 : 14 * √2 * I / κ ≤ 14 * (10:ℝ)/7 * X := by
      rw [mul_div_assoc, mul_div_assoc]
      have h := mul_le_mul r2 k2 (by positivity) (by norm_num : (0:ℝ) ≤ 10/7)
      linarith
    unfold C
    linarith
  constructor
  · intro he
    exact bound I hi hLI (by rw [he,one_mul]; exact hi) (by rw [he,div_one])
  constructor
  · intro he
    have hh : κ * L = √(I*L) := by
      rw [he, sqrt_div hI.le, sqrt_mul hI.le, div_mul_eq_mul_div,
        div_eq_iff (by positivity)]
      rw [mul_assoc, Real.mul_self_sqrt hL.le]
    have h2 : I/κ = √(I*L) := by
      rw [div_eq_iff hκ.ne', he, sqrt_div hI.le, sqrt_mul hI.le]
      field_simp
      nlinarith [sq_sqrt hI.le]
    exact bound _ hIL le_rfl hh.le h2.le
  constructor
  · intro hm i ω h
    rw [hm,one_mul]
    exact_mod_cast (hV i ω h).2
  have tail (i : Fin 2) :
    (∑ ω, if √((T:ℝ) * I / 2) < ∑ t ∈ range T, (x i t ω - p i t ω) then w ω else 0)
      ≤ exp (-I) := by
    let x := x i
    let p := p i
    have hx := hx i
    have hp := hp i
    have hmean := hmean i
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
          (f := f) (fun x _ => (df x).continuousAt.continuousWithinAt)
          (fun x _ => (df x).differentiableAt.differentiableWithinAt) (by
            intro x _
            rw [(df x).deriv, sub_nonneg]
            exact (div_le_iff₀ (pow_pos (dpos x) 2)).mpr (by nlinarith [sq_nonneg (d x - 2*a x)]))
        exact fun _ _ h => m (Set.mem_univ _) (Set.mem_univ _) h
      let g (x : ℝ) := x*p + x^2/8 - log (d x)
      have dg (x : ℝ) : HasDerivAt g (f x) x := by
        convert (((hasDerivAt_id' x).mul_const p).add
          (((hasDerivAt_id' x).pow 2).div_const 8)).sub
          ((dd x).log (dpos x).ne') using 1
        all_goals first | rfl | (unfold f; ring)
      have ng : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (dg x).continuousAt.continuousWithinAt)
          (fun x _ => (dg x).differentiableAt.differentiableWithinAt)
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
  let B (i : Fin 2) (ω : Ω) : Bool := decide (¬G i ω ∨
    √((T:ℝ)*I/2) < ∑ t ∈ range T, (x i t ω - p i t ω))
  have prob (i : Fin 2) : (∑ ω, if B i ω then w ω else 0) ≤
      (2*(H:ℝ)*T*(2*(T:ℝ)+1)+1) * exp (-I) := by
    rw [add_mul, one_mul]
    refine le_trans ?_ (add_le_add (hG i) (tail i))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro ω _
    simp only [B, decide_eq_true_eq]
    by_cases h : G i ω
    · simp [h]
    · simp [h]
      split <;> linarith [hw ω]
  have joint : (∑ ω, if B 0 ω || B 1 ω then w ω else 0) ≤ δ := by
    have h0 : (∑ ω, if B 0 ω || B 1 ω then w ω else 0) ≤
        (2*(H:ℝ)*T*(2*(T:ℝ)+1)+1) * exp (-I) +
        (2*(H:ℝ)*T*(2*(T:ℝ)+1)+1) * exp (-I) := by
      refine le_trans ?_ (add_le_add (prob 0) (prob 1))
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro ω _
      cases u : B 0 ω <;> cases v : B 1 ω <;> simp [hw ω]
    refine h0.trans ?_
    have h1 : (0:ℝ) < H := by positivity
    rw [← two_mul, ← mul_assoc, exp_neg, eI, exp_log (by positivity), inv_div,
      ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm δ]
    apply mul_le_mul_of_nonneg_right _ hd.le
    have h2 := mul_le_mul_of_nonneg_left (show 4*(T:ℝ)*(2*T+1)+2 ≤ 16*((T:ℝ)+1)^4 from by
      nlinarith [pow_nonneg tpos.le 3, pow_nonneg tpos.le 4]) h1.le
    linarith
  have account (N : ℕ) (Q Z : ℕ → ℝ) (A J : ℕ → ℕ) (n : ℕ → ℕ → ℝ)
      (hx : ∀ t < T, A t < N ∧ A t ≤ J t ∧ 0 ≤ Q t ∧ Z t ∈ Set.Icc (0:ℝ) 1)
      (init : ∀ j < N, n j 0 = 0)
      (recn : ∀ j < N, ∀ t < T,
        let b := 4*I + κ*√(T:ℝ)/√((J t:ℝ)+1)
        n j (t+1) = n j t + if A t = j then
          1 / (M * Q t + b / (1 + n j t)) else 0) :
      let d := ∑ t ∈ range T, (Z t - Q t*(Z t / (Q t +
        (4*I+κ*√(T:ℝ)/√((J t:ℝ)+1))/(M*(1+n (A t) t)))))
      d ≤ T ∧ d ≤ ∑ j ∈ range N, (4*I + κ*√(T:ℝ)/√((j:ℝ)+1)) *
        ∑ t ∈ range T, (n j (t+1) - n j t) / (1 + n j t) ∧
      (∀ j < N, ∀ t < T, 0 ≤ n j t ∧ n j t ≤ n j (t+1) ∧
        n j (t+1) - n j t ≤ 1 + n j t) := by
    intro d
    let B (j : ℕ) := 4*I + κ*√(T:ℝ)/√((j:ℝ)+1)
    have big (j : ℕ) : 1 ≤ B j := by
      unfold B
      exact le_add_of_le_of_nonneg (by linarith) (by positivity)
    have incr (j : ℕ) (hj : j < N) (t : ℕ) (ht : t < T) (nn : 0 ≤ n j t) :
        n j t ≤ n j (t+1) ∧ n j (t+1) - n j t ≤ 1 + n j t := by
      have q := (hx t ht).2.2.1
      have h : 0 < 1+n j t := by linarith
      have y : 0 < M * Q t + B (J t) / (1+n j t) := by unfold B; positivity
      have eq := recn j hj t ht
      dsimp only at eq
      rw [eq]
      split
      · refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
        rw [add_sub_cancel_left]
        apply (div_le_iff₀ y).mpr
        rw [mul_add, mul_div_cancel₀ _ h.ne']
        exact le_add_of_nonneg_of_le (by positivity) (big _)
      · simp; linarith
    have nonneg (j : ℕ) (hj : j < N) (t : ℕ) (ht : t ≤ T) : 0 ≤ n j t := by
      induction t with
      | zero => rw [init j hj]
      | succ t ih => exact (ih (by omega)).trans (incr j hj t ht (ih (by omega))).1
    refine ⟨?_,?_,fun j hj t ht => ⟨nonneg j hj t ht.le, incr j hj t ht (nonneg j hj t ht.le)⟩⟩
    · have h : (T:ℝ) = ∑ _t ∈ range T, (1:ℝ) := by simp
      apply le_trans _ h.ge
      refine sum_le_sum ?_
      intro t ht
      obtain ⟨ha,_,q,l,u⟩ := hx t (mem_range.mp ht)
      have n0 := nonneg _ ha t (mem_range.mp ht).le
      exact (sub_le_self _ (by positivity)).trans u
    · simp_rw [mul_sum]
      rw [sum_comm (s := range N)]
      refine sum_le_sum ?_
      intro t ht
      have ht' := mem_range.mp ht
      obtain ⟨ha,hj,q,l,u⟩ := hx t ht'
      have n0 := nonneg _ ha t ht'.le
      have z := (incr _ ha t ht' n0).1
      let k := A t
      have bl : B (J t) ≤ B k := by unfold B k; gcongr
      have h1 : Z t * B (J t) ≤ B k := by
        exact (mul_le_of_le_one_left (by unfold B; positivity) u).trans bl
      have hn : 0 < 1+n k t := by unfold k; linarith
      have hh : 0 < B (J t) := by linarith [big (J t)]
      have div1 : 0 < Q t + B (J t)/(M*(1+n k t)) := by positivity
      have div2 : 0 < M * Q t + B (J t) / (1+n k t) := by positivity
      apply le_trans _ (single_le_sum (f := fun j => B j *
          ((n j (t+1) - n j t) / (1+n j t))) (fun j hjj => by
        have a := nonneg j (mem_range.mp hjj) t ht'.le
        have b := sub_nonneg.mpr (incr j (mem_range.mp hjj) t ht' a).1
        unfold B; positivity) (mem_range.mpr ha))
      change Z t - Q t * (Z t / (Q t + B (J t) / (M*(1+n k t)))) ≤ _
      calc
        _ = Z t * B (J t) * ((n k (t+1) - n k t)/(1+n k t)) := by
          have re : n k (t+1) = n k t + 1/(M*Q t + B (J t)/(1+n k t)) := by
            simpa only [k,B,if_true] using recn k ha t ht'
          rw [re,add_sub_cancel_left]
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1
          (div_nonneg (sub_nonneg.mpr z) hn.le)
  have hD (i : Fin 2) (ω : Ω) (h : Fin (K i)) : D i ω h ≤ T ∧ D i ω h ≤
      ∑ j ∈ range (V i ω h), (4*I + κ*√(T:ℝ)/√((j:ℝ)+1)) *
        ∑ t ∈ range T, (n i ω h j (t+1) - n i ω h j t) / (1 + n i ω h j t) := by
    have H' := account (V i ω h) (Q i ω h) (Z i ω h) (A i ω h) (J i ω h) (n i ω h)
      (hhist i ω h) (hinit i ω h) (hupdate i ω h)
    rw [hDdef]
    exact ⟨H'.1, H'.2.1⟩
  have offset (i : Fin 2) (ω : Ω) (hgood : G i ω) (h : Fin (K i)) :
      D i ω h ≤ (√(8*I*L)+4*κ*L)*√((T:ℝ)*V i ω h) := by
    let N := V i ω h
    have charge (j : ℕ) (hj : j < N) :
        (∑ t ∈ range T, (n i ω h j (t+1) - n i ω h j t) / (1 + n i ω h j t)) ≤ 2*L := by
      have start := hinit i ω h j hj
      have cap := hcnt i ω hgood h j hj
      have step := (account (V i ω h) (Q i ω h) (Z i ω h) (A i ω h) (J i ω h) (n i ω h)
        (hhist i ω h) (hinit i ω h) (hupdate i ω h)).2.2 j hj
      let m := n i ω h j
      have nc : 0 ≤ m T := by
        rcases T with _|k
        · omega
        · exact le_trans (step k (by omega)).1 (step k (by omega)).2.1
      calc
        _ ≤ ∑ t ∈ range T, (2*log (1+m (t+1))-2*log (1+m t)) := by
          refine sum_le_sum ?_
          intro t ht
          obtain ⟨a,b,c⟩ := step t (mem_range.mp ht)
          change (m (t+1) - m t)/(1+m t) ≤ _
          have ap : 0 < 1+m t := by unfold m; linarith
          have bp : 0 < 1+m (t+1) := by unfold m; linarith
          have e := Real.log_le_sub_one_of_pos (div_pos ap bp)
          rw [Real.log_div ap.ne' bp.ne'] at e
          have q : (m (t+1) - m t)/(1+m t) ≤ 2*(1-(1+m t)/(1+m (t+1))) := by
            have sub : 1 - (1+m t)/(1+m (t+1)) = (m (t+1)-m t)/(1+m (t+1)) := by
              field_simp
              ring
            rw [sub, ← mul_div_assoc, div_le_div_iff₀ ap bp]
            have fact := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)
            unfold m
            linarith
          linarith
        _ = 2*log (1+m T) := by
          rw [sum_range_sub (fun k => 2*log (1+m k))]
          simp [m,start]
        _ ≤ 2*L := by
          rw [eL]
          exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
            (by unfold m; linarith)) (by norm_num)
    have series : ∑ j ∈ range N, 1 / √((j:ℝ)+1) ≤ 2 * √(N:ℝ) := by
      calc
        _ ≤ ∑ j ∈ range N, (2*√(↑(j+1):ℝ) - 2*√(j:ℝ)) := by
          refine sum_le_sum ?_
          intro j _
          have A := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
          have B := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (j+1))
          push_cast at B ⊢
          rw [div_le_iff₀ (by positivity : 0 < √((j:ℝ)+1))]
          nlinarith only [A, B, sq_nonneg (√((j:ℝ)+1) - √(j:ℝ))]
        _ = _ := by
          rw [sum_range_sub (fun k => 2 * √(k:ℝ))]
          simp
    have upper : D i ω h ≤ 8*I*L*N + 4*κ*L*√((T:ℝ)*N) := by
      apply (hD i ω h).2.trans
      calc
        _ ≤ ∑ j ∈ range N, (4*I + κ*√(T:ℝ)/√((j:ℝ)+1)) * (2*L) := by
          exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (charge j (mem_range.mp hj))
            (by positivity))
        _ = (4*I*N + κ*√(T:ℝ)*(∑ j ∈ range N, 1 / √((j:ℝ)+1))) * (2*L) := by
          rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
          congr 2
          · ring
          · apply sum_congr rfl
            intro j _
            ring
        _ ≤ (4*I*N + κ*√(T:ℝ)*(2*√(N:ℝ))) * (2*L) := by gcongr
        _ = _ := by rw [Real.sqrt_mul tpos.le]; ring
    have cap : min (T:ℝ) (8*I*L*N) ≤ √(8*I*L)*√((T:ℝ)*N) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply (le_sqrt (by positivity) (by positivity)).mpr
      rw [sq]
      refine (mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) tpos.le).trans ?_
      exact le_of_eq (by ring)
    rw [add_mul]
    apply (sub_le_iff_le_add).mp
    apply le_trans _ cap
    apply le_min
    · exact (sub_le_self _ (by positivity)).trans (hD i ω h).1
    · exact sub_le_iff_le_add.mpr upper
  have endrate (m : ℕ) (hm : 1 ≤ m) :
      T * √((1+(m:ℝ))/T) ≤ √2 * √((T:ℝ)*m) := by
    have mpos : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by norm_num), sq_sqrt (by positivity)]
    rw [sq, mul_assoc (T:ℝ) (T:ℝ), mul_div_cancel₀ _ tpos.ne']
    nlinarith
  have cmp (i : Fin 2) (ω : Ω) (hgood : G i ω) (safe : eligible i ω) (u : U) (h : Fin (K i)) :
      (∑ j ∈ range (V i ω h), m i ω u h j * err i ω h j) ≤
        14*√2*I/κ*√((T:ℝ)*V i ω h) := by
    let N := V i ω h
    let r := √((1+(N:ℝ))/T)
    let b := 4 * I + κ / r
    have rp : 0 < r := by unfold r; positivity
    have bp : 0 < b := by unfold b; positivity
    have tm : M * (N:ℝ) ≤ T := safe h
    have sm : ∑ j ∈ range N, m i ω u h j ≤ (N:ℝ) := by
      simpa using sum_le_sum (s := range N) (fun j hj => ((hmass i ω u h).1 j (mem_range.mp hj)).2)
    calc
      _ ≤ ∑ j ∈ range N, 7*I/b * (M * m i ω u h j + m i ω u h j * P i ω h j) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        exact (mul_le_mul_of_nonneg_left (herr i ω hgood h j hj')
          ((hmass i ω u h).1 j hj').1).trans (le_of_eq (by change _ * (7*I/b*(M+_)) = _; ring))
      _ ≤ 7*I/b * (2*T) := by
        rw [← mul_sum, sum_add_distrib]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [two_mul]
        rw [← mul_sum]
        exact add_le_add ((mul_le_mul_of_nonneg_left sm mp.le).trans tm) (hmass i ω u h).2
      _ ≤ 7*I/(κ/r) * (2*T) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by unfold b; linarith)
      _ = 14*I/κ * ((T:ℝ)*r) := by field_simp; ring
      _ ≤ 14*I/κ * (√2 * √((T:ℝ)*N)) := by
        exact mul_le_mul_of_nonneg_left (endrate N (hV i ω h).1) (by positivity)
      _ = _ := by unfold N; ring
  have reg (i : Fin 2) (ω : Ω) (hB : B i ω = false) (safe : eligible i ω) (u : U) : R i ω u ≤ C * S i ω := by
    simp only [B, decide_eq_false_iff_not, not_or, not_not, not_lt] at hB
    have samp : (K i:ℝ) * (∑ t ∈ range T, (x i t ω - p i t ω)) ≤
        ∑ h : Fin (K i), √(I/2) * √((T:ℝ)*V i ω h) := by
      have hh : (K i:ℝ)*√((T:ℝ)*I/2) =
          ∑ _h : Fin (K i), √((T:ℝ)*I/2) := by simp
      apply (mul_le_mul_of_nonneg_left hB.2 (by positivity : 0 ≤ (K i:ℝ))).trans
      rw [hh]
      apply sum_le_sum
      intro h _
      have hv : 1 ≤ (V i ω h : ℝ) := by exact_mod_cast (hV i ω h).1
      rw [← sqrt_mul (by positivity)]
      apply sqrt_le_sqrt
      nlinarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ (T:ℝ)*I by positivity)]
    apply (hdiff i ω u).trans
    apply (add_le_add (add_le_add (hest i ω hB.1 safe u) samp) (le_refl _)).trans
    unfold S
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro h _
    have a := mul_le_mul_of_nonneg_left (endrate _ (hV i ω h).1)
        (show 0 ≤ 6*L+7 by linarith)
    unfold C
    linarith only [a, offset i ω hB.1 h, cmp i ω hB.1 safe u h]
  refine ⟨B,prob,reg,joint,?_⟩
  intro ω h0 h1 e0 e1
  have safe : ∀ i, eligible i ω := by intro i; fin_cases i <;> assumption
  obtain ⟨u,he⟩ := hgap ω
  have good : ∀ i, B i ω = false := by intro i; fin_cases i <;> assumption
  apply le_of_mul_le_mul_left _ tpos
  rw [he]
  apply (sum_le_sum (s := univ) (fun i _ => reg i ω (good i) (safe i) (u i))).trans
  unfold S
  simp only [sqrt_mul tpos.le, ← mul_sum]
  have ts : 0 < √(T:ℝ) := by positivity
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt tpos.le]
  ring

end AdaptiveFTRL.Foundations.Regret
