import Mathlib

namespace AdaptiveFTRL.Foundations.PublicConfidence
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
open Finset Real
open scoped Classical

/- The confidence bound for the virtual-count variant for the suffix selected by a public excess budget.
   The schedule may retain stages of width one. The proof bounds the
   length of the suffix by A i and its total width by twice A i. This
   yields eligibility for the confidence-dependent initial mass on all
   paths and the stated accuracy on the joint good event. -/
theorem result : ∀ (H : ℕ) (ε δ : ℝ) (A : Fin 2 → ℕ)
    (_hH : 1 ≤ H) (_hE : 1 ≤ max (A 0) (A 1)) (_he : 0 < ε)
    (_hed : ε < min (max (A 0:ℝ) (A 1:ℝ)) H / 2)
    (_hd : 0 < δ) (_hd1 : δ < 1)
    (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H)
    (_inj : ∀ i, Function.Injective (active i))
    (_schedule : ∀ i (j : Fin H), (∃ h, active i h = j) ↔ H - j.val ≤ A i)
    (width : Fin 2 → Fin H → ℕ)
    (_hw : ∀ i j, 1 ≤ width i j)
    (_cap : ∀ i, ∑ j, width i j ≤ H + A i),
    let D := (A 0:ℝ) * min (A 0:ℝ) H + (A 1:ℝ) * min (A 1:ℝ) H
    let ρ := if ε ≤ 1 then 1 else (H:ℝ)
    let u := max 2 (D/ε^2)
    let k := 2^28 * u * log (8*ρ*u)
    let T := ⌈k * log (32*H*k/δ)⌉₊
    let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
    let m := max 1 (I/ρ)
    let L := log (4+2*(T:ℝ)/m)
    let κ := √(I/L)
    let C := √2*(6*L+7)+L+√(8*I*L)+4*κ*L+14*√2*I/κ+√(I/2)
    (0 < T ∧ 1 ≤ m ∧ m ≤ 4*I ∧ 1 ≤ κ ∧ κ ≤ √(I/L)) ∧
    ∀ {Ω E : Type} [Fintype Ω] [DecidableEq E] (w : Ω → ℝ),
    (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
    ∀ (a : (i : Fin 2) → Ω → ℕ → Fin (K i) → E)
      (Reg : Fin 2 → Ω → ℝ) (gap : Ω → ℝ) (bad : Fin 2 → Ω → Bool),
    let V := fun i ω h => ((range T).image fun t => a i ω t h).card
    let ok := fun i ω => ∀ h, m * (V i ω h:ℝ) ≤ T
    (∀ i ω h, V i ω h ≤ width i (active i h)) →
    (∀ ω, (T:ℝ) * gap ω = ∑ i, Reg i ω) →
    (κ = √(I/L) → C ≤ 48 * √(I*L)) →
    (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ →
    (∀ i ω, bad i ω = false → ok i ω → Reg i ω ≤ C * ∑ h, √((T:ℝ)*V i ω h)) →
    (∀ i ω, ok i ω) ∧
    (∀ ω, bad 0 ω = false → bad 1 ω = false → gap ω ≤ ε) ∧
    (∑ ω, if ε < gap ω then w ω else 0) ≤ δ ∧
    1 - δ ≤ ∑ ω, if gap ω ≤ ε then w ω else 0 := by
  have inversion (H ε δ : ℝ) (A : Fin 2 → ℝ)
      (hH : 1 ≤ H) (hA : ∀ i, 0 ≤ A i)
      (hE : 1 ≤ max (A 0) (A 1)) (hε : 0 < ε)
      (hεd : ε < min (max (A 0) (A 1)) H / 2)
      (hδ : 0 < δ) (hδ1 : δ < 1)
      (ℓ : Fin 2 → ℕ) (S : (i : Fin 2) → Finset (Fin (ℓ i)))
      (N V : (i : Fin 2) → Fin (ℓ i) → ℝ)
      (hsize : ∀ i, ((S i).card : ℝ) ≤ H)
      (hcount : ∀ i, ((S i).card : ℝ) ≤ A i)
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
      (1 ≤ T ∧ 1 ≤ m ∧ m ≤ 4*I ∧ 1 ≤ √(I/M)) ∧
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
      exact le_min (hcount i) (hsize i)
    have vs (i : Fin 2) : (∑ h ∈ S i, V i h) ≤ 2*A i := by
      refine (sum_le_sum (fun h hh => (hV i h hh).2)).trans ?_
      linarith only [hbudget i,(nb i).trans (min_le_left (A i) H)]
    have scale : 18*u ≤ k := by
      unfold k
      linarith only [mul_le_mul_of_nonneg_left L1 u0.le,u0]
    have mm : 2*I*u ≤ T := by
      linarith only [TI,mul_le_mul_of_nonneg_right scale I0.le]
    have m1 : 1 ≤ m := le_max_left _ _
    have m4 : m ≤ 4*I := by
      refine max_le (by linarith only [s1,Il]) ?_
      apply (div_le_iff₀ r0).mpr
      nlinarith only [I0,r1]
    have Mpos : 0 < M := Real.log_pos (by linarith only [show 0 ≤ 2*T/m by positivity])
    have MI : M ≤ I := by
      refine Real.log_le_log (by positivity) ?_
      apply (le_div_iff₀ hδ).mpr
      have low : 2*T/m ≤ 2*T := div_le_self (by positivity) m1
      have t4 : T+1 ≤ (T+1)^4 := le_self_pow₀ (by linarith only [Tl]) (by decide)
      calc
        _ ≤ 4 + 2*T/m := mul_le_of_le_one_right (by positivity) hδ1.le
        _ ≤ 16 * (T+1) := by linarith only [Tl,low]
        _ ≤ 16 * H * (T+1)^4 := mul_le_mul (by linarith only [hH]) t4 (by positivity) (by positivity)
    have kp : 1 ≤ √(I/M) := by
      refine (Real.le_sqrt (by norm_num) (by positivity)).mpr ?_
      rw [one_pow,le_div_iff₀ Mpos,one_mul]
      exact MI
    refine ⟨⟨by linarith only [Tl],m1,m4,kp⟩,?_,?_⟩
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
  intro H ε δ A hH hE he hed hd hd1 K active inj schedule width hwidth cap
  let N := fun i h => width i (active i h)
  have excess (i) : ∑ j, (width i j-1) ≤ A i := by
    have eq : (∑ j, (width i j-1)) + H = ∑ j, width i j := calc
      _ = ∑ j, ((width i j-1)+1) := by rw [sum_add_distrib]; simp
      _ = _ := sum_congr rfl fun j _ => Nat.sub_add_cancel (hwidth i j)
    have h := cap i
    rw [← eq] at h
    omega
  have hbudget (i) : ∑ h, (N i h-1) ≤ A i := calc
    _ = ∑ j ∈ univ.image (active i), (width i j - 1) := (sum_image (inj i).injOn).symm
    _ ≤ ∑ j, (width i j - 1) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ ≤ A i := excess i
  have hcount (i) : K i ≤ A i := by
    let back : Fin (K i) → Fin (A i) := fun h =>
      ⟨H-1-(active i h).val,by
        have b := (schedule i _).mp ⟨h,rfl⟩
        have := (active i h).isLt
        omega⟩
    have hb : Function.Injective back := by
      intro a b e
      apply inj i
      apply Fin.ext
      have he := congrArg Fin.val e
      change H-1-(active i a).val = H-1-(active i b).val at he
      have := (active i a).isLt
      have := (active i b).isLt
      omega
    simpa using Fintype.card_le_of_injective back hb
  intro D ρ u k T I m L κ C
  have inv := inversion H ε δ (fun i => (A i:ℝ)) (by exact_mod_cast hH)
    (fun i => Nat.cast_nonneg _) (by exact_mod_cast hE) he hed hd hd1 K
    (fun _ => univ) (fun i h => (N i h:ℝ))
  have hs (i) : ((univ : Finset (Fin (K i))).card:ℝ) ≤ H := by
    exact_mod_cast (show (univ : Finset (Fin (K i))).card ≤ H by
      simpa using Fintype.card_le_of_injective (active i) (inj i))
  have hn (i) : ((univ : Finset (Fin (K i))).card:ℝ) ≤ A i := by
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast hcount i
  have hb (i) : (∑ h, (N i h:ℝ)) ≤ A i + (univ : Finset (Fin (K i))).card := by
    have hu := hbudget i
    rw [sum_tsub_distrib univ (fun h _ => (show 1 ≤ N i h from hwidth i _)),
      sum_const,smul_eq_mul,mul_one] at hu
    exact_mod_cast (show ∑ h, N i h ≤ A i + (univ : Finset (Fin (K i))).card by omega)
  have valid : 1 ≤ (T:ℝ) ∧ 1 ≤ m ∧ m ≤ 4*I ∧ 1 ≤ κ :=
    (inv (fun _ _ => 0) hs hn hb (fun _ _ _ => ⟨le_rfl, Nat.cast_nonneg _⟩)).1
  refine ⟨⟨by exact_mod_cast valid.1,valid.2.1,valid.2.2.1,valid.2.2.2,le_rfl⟩,?_⟩
  intro Ω E _ _ w hw norm a Reg gap bad V ok hv hgap coeff exceptional raw
  have path (ω) := (inv (fun i h => (V i ω h:ℝ)) hs hn hb
    (fun i h _ => ⟨Nat.cast_nonneg _,by exact_mod_cast hv i ω h⟩)).2
  have eligible (i ω) : ok i ω := by
    intro h
    have le : V i ω h ≤ T := card_image_le.trans (card_range _).le
    exact (path ω).1 i h (mem_univ _) (show (V i ω h:ℝ) ≤ T by exact_mod_cast le)
  have onEvent (ω) (h0 : bad 0 ω = false) (h1 : bad 1 ω = false) : gap ω ≤ ε := by
    have both (i : Fin 2) : bad i ω = false := by fin_cases i <;> assumption
    have eq := hgap ω
    rw [Fin.sum_univ_two] at eq
    refine (path ω).2 (fun i => Reg i ω) (gap ω) eq ?_
    intro i
    refine (raw i ω (both i) (eligible i ω)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    exact (coeff rfl).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  have failure : (∑ ω, if ε < gap ω then w ω else 0) ≤ δ := by
    refine le_trans (sum_le_sum ?_) exceptional
    intro ω _
    by_cases h : (bad 0 ω || bad 1 ω) = true
    · rw [if_pos h]
      split
      · exact le_rfl
      · exact hw _
    · rw [if_neg h]
      have both : bad 0 ω = false ∧ bad 1 ω = false := by simpa using h
      rw [if_neg (not_lt.mpr (onEvent ω both.1 both.2))]
  refine ⟨eligible,onEvent,failure,?_⟩
  rw [sub_le_comm,← norm,← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) failure
  intro ω _
  by_cases h : gap ω ≤ ε
  · rw [if_pos h,sub_self,if_neg (not_lt.mpr h)]
  · rw [if_neg h,sub_zero,if_pos (not_le.mp h)]

end AdaptiveFTRL.Foundations.PublicConfidence
