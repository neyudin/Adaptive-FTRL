import Mathlib

namespace AdaptiveFTRL.Foundations.Inversion
set_option autoImplicit false
set_option maxHeartbeats 900000
open Finset Real

/- The confidence bound for the virtual-count variant, deterministic upper-bound implication with the exact ceiling,
   tuning, virtual count and logarithms. A i is the excess budget over H.
   S i contains all depths from the first choice of player i onwards.
   N i h are the numbers of reachable coordinates there. V i h are the sampled
   counts. htwo and hbudget are the counting consequences of perfect recall.
   The final implication starts from the virtual-count regret event and (3).
   No assumption about the size of the logarithms or the trial budget
   relative to the virtual count is used. -/
theorem result (H ε δ : ℝ) (A : Fin 2 → ℝ)
    (hH : 1 ≤ H) (hA : ∀ i, 0 ≤ A i)
    (hE : 1 ≤ max (A 0) (A 1)) (hε : 0 < ε)
    (hεd : ε < min (max (A 0) (A 1)) H / 2)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (S : Fin 2 → Finset ℕ) (N V : Fin 2 → ℕ → ℝ)
    (hsize : ∀ i, ((S i).card : ℝ) ≤ H)
    (htwo : ∀ i, ∀ h ∈ S i, 2 ≤ N i h)
    (hbudget : ∀ i, (∑ h ∈ S i, N i h) ≤ A i + (S i).card)
    (hV : ∀ i, ∀ h ∈ S i, 0 ≤ V i h ∧ V i h ≤ N i h) :
    let K := fun i => A i * min (A i) H
    let D := K 0 + K 1
    let ρ := if ε ≤ 1 then 1 else H
    let u := max 2 (D/ε^2)
    let L := log (8*ρ*u)
    let k := 2^28*u*L
    let s := log (32*H*k/δ)
    let T : ℝ := ↑⌈k*s⌉₊
    let I := log (16*H*(T+1)^4/δ)
    let m := max 1 (I/ρ)
    let M := log (4+2*T/m)
    (∀ i, ∀ h ∈ S i, V i h ≤ T → m*V i h ≤ T) ∧
    (∀ (R : Fin 2 → ℝ) (gap : ℝ), T * gap = R 0 + R 1 →
      (∀ i, R i ≤ 64*√(I*M)*∑ h ∈ S i, √(T*V i h)) → gap ≤ ε) := by
  intro K D ρ u L k s T I m M
  let E := max (A 0) (A 1)
  let d := min E H
  have H0 : 0 < H := by linarith only [hH]
  have E0 : 0 < E := by change 1 ≤ E at hE; linarith only [hE]
  have d1 : 1 ≤ d := le_min hE hH
  have d0 : 0 < d := by linarith only [d1]
  have r1 : 1 ≤ ρ := by unfold ρ; split <;> first | exact hH | exact le_rfl
  have r0 : 0 < ρ := by linarith only [r1]
  have K0 (i) : 0 ≤ K i := mul_nonneg (hA i) (le_min (hA i) H0.le)
  have D0 : 0 ≤ D := add_nonneg (K0 _) (K0 _)
  have DE : E*d ≤ D := by
    unfold D d E
    rcases le_total (A 0) (A 1) with l|l
    · rw [max_eq_right l]
      exact le_add_of_nonneg_left (K0 _)
    · rw [max_eq_left l]
      exact le_add_of_nonneg_right (K0 _)
  have u2 : 2 ≤ u := le_max_left _ _
  have u0 : 0 < u := by linarith only [u2]
  have ratio : D / ε^2 ≤ u := le_max_right _ _
  have eu : E / ρ ≤ u := by
    apply le_trans _ ratio
    apply (div_le_div_iff₀ r0 (by positivity)).mpr
    have ε2 : ε^2 ≤ d*ρ := by
      unfold ρ
      split
      · rename_i h
        nlinarith only [d1,h,hε]
      · have ed : ε < d/2 := hεd
        have dH : d ≤ H := min_le_right _ _
        nlinarith only [ed,hε,dH,d0]
    calc
      _ ≤ E*(d*ρ) := mul_le_mul_of_nonneg_left ε2 E0.le
      _ = E*d*ρ := by ring
      _ ≤ D*ρ := mul_le_mul_of_nonneg_right DE r0.le
  have L4 : 4*log 2 ≤ L := by
    have h : (2:ℝ)^4 ≤ 8*ρ*u := by nlinarith only [r1,u2]
    have w := log_le_log (by norm_num) h
    rw [log_pow] at w
    norm_num at w
    exact w
  have L1 : 1 ≤ L := by linarith only [L4,Real.log_two_gt_d9]
  have L0 : 0 < L := by linarith only [L1]
  have k2 : 2 ≤ k := by
    have xu := mul_le_mul_of_nonneg_left L1 u0.le
    unfold k
    linarith only [xu,u2]
  have k0 : 0 < k := by linarith only [k2]
  have s1 : 1 ≤ s := by
    have h : (2:ℝ)^2 ≤ 32*H*k/δ := by
      apply (le_div_iff₀ hδ).mpr
      nlinarith only [hH,k2,hδ1]
    have w := log_le_log (by norm_num) h
    rw [log_pow] at w
    norm_num at w
    unfold s
    linarith only [w,Real.log_two_gt_d9]
  have s0 : 0 < s := by linarith only [s1]
  have lower : k*s ≤ T := Nat.le_ceil _
  have kl : k ≤ T := by linarith only [lower,mul_le_mul_of_nonneg_left s1 k0.le]
  have Tl : 2 ≤ T := k2.trans kl
  have T0 : 0 < T := by linarith only [Tl]
  have upper : T+1 ≤ 2*k*s := by
    have h : T < k*s+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,mul_le_mul_of_nonneg_left s1 k0.le,k2]
  have Il : s ≤ I := by
    have T2 : 2*T ≤ (T+1)^2 := by nlinarith only [sq_nonneg T]
    have T4 : 2*k ≤ (T+1)^4 := by
      rw [show (T+1)^4 = ((T+1)^2)^2 by ring]
      nlinarith only [T2,Tl,kl]
    exact log_le_log (by positivity) (div_le_div_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left T4 H0.le]) hδ.le)
  have I0 : 0 < I := s0.trans_le Il
  have Iu : I ≤ 9*s := by
    have a1 : log (16*H/δ) ≤ s := by
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ hδ.le
      nlinarith only [k2,H0]
    have a2 : log (2*k) ≤ s := by
      apply log_le_log (by positivity)
      apply (le_div_iff₀ hδ).mpr
      nlinarith only [hH,k0,hδ1,mul_le_mul_of_nonneg_right hδ1.le k0.le]
    have a3 : log (T+1) ≤ 2*s := by
      refine (log_le_log (by positivity) upper).trans ?_
      rw [log_mul (by positivity) s0.ne']
      linarith only [a2, log_le_sub_one_of_pos s0]
    unfold I
    rw [show 16*H*(T+1)^4/δ = 16*H/δ*(T+1)^4 by ring,
      log_mul (by positivity) (by positivity),log_pow]
    norm_num
    linarith only [a1,a3]
  have TI : k * I ≤ 9*T := by
    linarith only [lower,mul_le_mul_of_nonneg_left Iu k0.le]
  have Im : I/ρ ≤ m := le_max_right _ _
  have m0 : 0 < m := (div_pos I0 r0).trans_le Im
  have M0 : 0 ≤ M := log_nonneg (by linarith only [show 0 ≤ 2*T/m by positivity])
  have M13 : M ≤ 13*L := by
    have bound : T/m ≤ 2*ρ*k := by
      apply (div_le_iff₀ m0).mpr
      have im := (div_le_iff₀ r0).mp Im
      linarith only [upper,mul_le_mul_of_nonneg_left (Il.trans im) k0.le]
    have h : 4+2*T/m ≤ 8*ρ*k := by
      rw [mul_div_assoc]
      nlinarith only [r1,k2,bound]
    refine (log_le_log (by positivity) h).trans ?_
    have eq : 8*ρ*k = (8*ρ*u) * (2:ℝ)^28 * L := by unfold k; ring
    rw [eq,log_mul (by positivity) L0.ne',log_mul (by positivity) (by positivity), log_pow]
    norm_num
    change L + 28 * log 2 + log L ≤ _
    linarith only [L4, L1,log_le_sub_one_of_pos L0]
  have nb (i : Fin 2) : ((S i).card : ℝ) ≤ min (A i) H := by
    have low := sum_le_sum (s := S i) (fun h hh => htwo i h hh)
    rw [sum_const,nsmul_eq_mul] at low
    exact le_min (by linarith only [low,hbudget i]) (hsize i)
  have vs (i : Fin 2) : (∑ h ∈ S i, V i h) ≤ 2*A i := by
    refine (sum_le_sum (fun h hh => (hV i h hh).2)).trans ?_
    linarith only [hbudget i,(nb i).trans (min_le_left (A i) H)]
  have scale : 18*u ≤ k := by
    unfold k
    linarith only [mul_le_mul_of_nonneg_left L1 u0.le,u0]
  have mm : 2*I*u ≤ T := by
    linarith only [TI,mul_le_mul_of_nonneg_right scale I0.le]
  constructor
  · intro i h hh ht
    have vh := single_le_sum (f := V i) (fun j hj => (hV i j hj).1) hh
    have ae : A i ≤ E := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have half : V i h ≤ 2*E := by linarith only [vh,vs i,ae]
    unfold m
    rcases le_total (I / ρ) 1 with hm | hm
    · simpa only [max_eq_left hm,one_mul] using ht
    rw [max_eq_right hm]
    calc
      _ ≤ I / ρ * (2*E) := mul_le_mul_of_nonneg_left half (by positivity)
      _ = 2*I*(E/ρ) := by ring
      _ ≤ 2*I*u := mul_le_mul_of_nonneg_left eu (by positivity)
      _ ≤ T := mm
  intro R gap hgap hreg
  have tie : 128^2*D*I*M ≤ T*ε^2 := by
    have t1 : (D/ε^2)*M ≤ u*(13*L) := mul_le_mul ratio M13 M0 u0.le
    have t2 : 9*128^2*((D/ε^2)*M) ≤ k := by
      unfold k
      linarith only [t1,mul_nonneg u0.le L0.le]
    apply (div_le_iff₀ (by positivity : 0 < ε^2)).mp
    rw [show 128^2*D*I*M/ε^2 = 128^2*((D/ε^2)*M)*I by ring]
    linarith only [TI,mul_le_mul_of_nonneg_right t2 I0.le]
  clear_value M I T
  have rad (i : Fin 2) :
      (∑ h ∈ S i, √(T*V i h)) ≤ √(2*T*K i) := by
    have l := sum_mul_sq_le_sq_mul_sq (S i) (fun _ => (1:ℝ)) (fun h => √(T*V i h))
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at l
    have sq : (∑ h ∈ S i, √(T*V i h)^2) = T*∑ h ∈ S i, V i h := by
      rw [mul_sum]
      exact sum_congr rfl fun h hh => sq_sqrt (mul_nonneg T0.le (hV i h hh).1)
    rw [sq] at l
    have ki := K0 i
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity)]
    refine l.trans ?_
    calc
      _ ≤ (S i).card * (T * (2*A i)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (vs i) T0.le) (Nat.cast_nonneg (α := ℝ) (S i).card)
      _ ≤ min (A i) H * (T * (2*A i)) := mul_le_mul_of_nonneg_right
          (nb i) (mul_nonneg T0.le (mul_nonneg (by norm_num) (hA i)))
      _ = 2 * T * K i := by unfold K; ring
  have both : √(2*T*K 0) + √(2*T*K 1) ≤ 2*√(T*D) := by
    have A0 := K0 0
    have A1 := K0 1
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by positivity)]
    unfold D
    nlinarith only [sq_nonneg (√(2*T*K 0) - √(2*T*K 1)),
      sq_sqrt (show 0 ≤ 2*T*K 0 by positivity),sq_sqrt (show 0 ≤ 2*T*K 1 by positivity)]
  apply le_of_mul_le_mul_left _ T0
  rw [hgap]
  refine (add_le_add (hreg 0) (hreg 1)).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left
    ((add_le_add (rad 0) (rad 1)).trans both) (by positivity : 0 ≤ 64*√(I*M))).trans ?_
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,sq_sqrt (mul_nonneg I0.le M0),sq_sqrt (mul_nonneg T0.le D0)]
  linarith only [mul_le_mul_of_nonneg_left tie T0.le]

end AdaptiveFTRL.Foundations.Inversion
