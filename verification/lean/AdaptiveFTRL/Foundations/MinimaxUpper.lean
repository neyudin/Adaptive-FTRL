import Mathlib

namespace AdaptiveFTRL.Foundations.MinimaxUpper
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
open Finset Real
open scoped Classical

/- Upper minimax transfer for Theorems 3, 15 and 18 and Corollary 16.
   Games G and learning rules D need not be finite. For each fixed rule, game
   and budget Ω carries the law of runs. A indexes reachable coordinates by
   player and reverse depth j, where j+1 is the remaining horizon and j=0
   is terminal. A and the lists of visits are extended arbitrarily beyond H.
   The real payoff is a function of the two terminal realization plans.
   The normalization law uses any fixed counterfactual reach vector.

   The only statistical input is the simultaneous gap estimate on active
   depths, for the two prescribed tunings (false for κ=1, true for the
   confidence-adjusted choice). The particular learner alg b T is chosen
   before g. Its visit totals are derived from the realized actions.

   Feasible F is the set of actual budgets for which some single rule is
   accurate in every game of the class F. The proof takes its least element,
   includes zero budget and obtains an explicit positive integer witness.
   It covers arbitrary subclasses of both upper and exact profile classes
   and the total-budget class. The same calculation works on pooled labels.
   The algorithmic gap estimate must be supplied by the regret analysis. -/
theorem result {G D : Type*} (H : ℕ) (hH : 1 ≤ H) (ε δ : ℝ) (he : 0 < ε)
    (hd : 0 < δ) (hd1 : δ < 1)
    (A : G → Fin 2 → ℕ → ℕ) (ha : ∀ g i j, j < H → 1 ≤ A g i j)
    (X : G → Fin 2 → Type*)
    (q : ∀ g i, X g i → Fin (A g i 0) → ℝ)
    (p : ∀ g i, Fin (A g i 0) → ℝ)
    (mass : ∀ g i x, ∑ e, q g i x e * p g i e = 1)
    (pay : ∀ g, (Fin (A g 0 0) → ℝ) → (Fin (A g 1 0) → ℝ) → ℝ)
    (Ω : G → ℕ → D → Type*) [∀ g t d, Fintype (Ω g t d)]
    (w : ∀ g t d, Ω g t d → ℝ)
    (hw : ∀ g t d ω, 0 ≤ w g t d ω)
    (norm : ∀ g t d, ∑ ω, w g t d ω = 1)
    (out : ∀ g t d, Ω g t d → ∀ i, X g i)
    (vis : ∀ g t d, Ω g t d → ∀ i j, Fin t → Fin (A g i j))
    (alg : Bool → ℕ → D)
    (u : Fin 2 → ℕ → ℕ) (E : Fin 2 → ℕ) :
    let gap := fun g (x : ∀ i, X g i) =>
      sSup (Set.range fun y => pay g (q g 0 y) (q g 1 (x 1))) -
      sInf (Set.range fun y => pay g (q g 0 (x 0)) (q g 1 y))
    let risk := fun g t d =>
      1 - ∑ ω, if gap g (out g t d ω) ≤ ε then w g t d ω else 0
    let feasible := fun F : G → Prop => {t : ℕ | ∃ d : D, ∀ g, F g → risk g t d ≤ δ}
    let I := fun t : ℕ => log (16 * H * ((t:ℝ)+1)^4 / δ)
    let L := fun t : ℕ => log (4+2*(t:ℝ))
    let Γ := fun (b : Bool) t => if b then 48 * √(I t * L t) else 48 * I t
    let V := fun g t d (ω : Ω g t d) i j => (univ.image (vis g t d ω i j)).card
    let W := fun (a v : Fin 2 → ℕ → ℕ) =>
      ∑ i, ∑ j ∈ range H, if 2 ≤ a i j then √(v i j : ℝ) else 0
    let scale : (Fin 2 → ℕ → ℕ) → ℕ := fun a =>
      (univ ×ˢ range H : Finset (Fin 2 × ℕ)).sup fun x => (a x.1 x.2 - 1) * (x.2+1)^2
    let Φ := scale u
    let Dsum := ∑ i, (E i : ℝ) * (min (E i) H : ℕ)
    let h := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
    let B := fun a : ℝ => max 1 (a / ε^2)
    let r := fun a => 1 + log (16 * H * B a / δ)
    let T := fun a => ⌈2^32 * B a * r a^4⌉₊
    let upper := fun g => ∀ i j, j < H → A g i j ≤ u i j
    let exactProfile := fun g => ∀ i j, j < H → A g i j = u i j
    let cap := fun g => ∀ i, ∑ j ∈ range H, A g i j ≤ H + E i
    let result := fun (F : G → Prop) (a c : ℝ) =>
      (∀ b t, 1 ≤ t → (Γ b t)^2*c*a/ε^2 ≤ t → ∀ g, F g → risk g t (alg b t) ≤ δ) ∧
      1 ≤ T a ∧ (T a : ℝ) ≤ 2^33 * B a * r a^4 ∧
      (∀ b g, F g → risk g (T a) (alg b (T a)) ≤ δ) ∧
      IsLeast (feasible F) (sInf (feasible F)) ∧ sInf (feasible F) ≤ T a ∧
      (a = 0 → sInf (feasible F) = 0 ∧ ∀ g, F g → ∀ x, gap g x = 0)
    (∀ g b t, 1 ≤ t →
      (∑ ω, if Γ b t / √(t:ℝ) * W (A g) (V g t (alg b t) ω) <
        gap g (out g t (alg b t) ω) then w g t (alg b t) ω else 0) ≤ δ) →
    result upper Φ (8*h^2) ∧ result exactProfile Φ (8*h^2) ∧
    result cap Dsum 4 ∧
    (∀ F : G → Prop, (∀ g, F g → upper g) → result F Φ (8*h^2)) ∧
    (∀ F : G → Prop, (∀ g, F g → cap g) → result F Dsum 4) := by
  intro gap risk feasible I L Γ V W scale Φ Dsum h B r T upper exactProfile cap result high
  have trial (H : ℕ) (B δ : ℝ) (hH : 1 ≤ H) (hB : 1 ≤ B)
      (hd : 0 < δ) (hd1 : δ ≤ 1) :
      let L := 1 + log (16 * H * B / δ)
      let T := ⌈2^32 * B * L^4⌉₊
      let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
      1 ≤ T ∧ (T:ℝ) ≤ 2^33 * B * L^4 ∧
        8 * (48*I)^2 * (∑ j ∈ range H, 1 / ((j:ℝ)+1))^2 * B ≤ T := by
    intro L T I
    have one : (1:ℝ) ≤ H := by exact_mod_cast hH
    have bp : 0 < B := by linarith
    have hp : (0:ℝ) < H := by linarith
    have z : 1 ≤ 16 * (H:ℝ) / δ := (le_div_iff₀ hd).mpr (by linarith)
    have lh : log H ≤ log (16*H*B/δ) :=
      log_le_log hp ((le_div_iff₀ hd).mpr (by nlinarith [mul_le_mul_of_nonneg_left hd1 hp.le]))
    have l1 : 1 ≤ L := by
      unfold L
      linarith [log_nonneg one]
    have lp : 0 < L := by linarith
    have t1 : 1 ≤ B * L^4 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ l1)
    have lo : 2^32 * B * L^4 ≤ (T:ℝ) := Nat.le_ceil _
    have hi : (T:ℝ) < 2^32 * B * L^4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have ub : (T:ℝ) + 1 ≤ 2^33 * B * L^4 := by linarith only [hi,t1]
    have tp : (1:ℝ) ≤ T := by linarith only [lo,t1]
    have lb : log B ≤ L := by
      have le : B ≤ 16 * H * B / δ := by
        rw [mul_div_right_comm]
        exact le_mul_of_one_le_left bp.le z
      unfold L
      linarith [log_le_log bp le]
    have ls : log (16 * H / δ) ≤ L := by
      have le : 16 * H / δ ≤ 16 * H * B / δ :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hB) hd.le
      unfold L
      linarith [log_le_log (by positivity) le]
    have lt : log ((T:ℝ)+1) ≤ 38*L := by
      apply (log_le_log (by positivity) ub).trans
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) bp.ne',log_pow,log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos lp,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have iz : 0 ≤ I := by
      apply log_nonneg
      rw [mul_div_right_comm]
      exact one_le_mul_of_one_le_of_one_le z (one_le_pow₀ (by linarith))
    have iu : I ≤ 153*L := by
      unfold I
      rw [mul_div_right_comm,log_mul (by positivity) (by positivity),log_pow]
      push_cast
      linarith
    have harmonic (n : ℕ) (hn : 1 ≤ n) :
        ∑ j ∈ range n, 1 / ((j:ℝ)+1) ≤ 1 + log n := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        have np : (0:ℝ) < n := by exact_mod_cast hn
        have low := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/(n+1))
        rw [log_div np.ne' (by positivity)] at low
        have eq : (n:ℝ)/(n+1)+1/(n+1)=1 := by field_simp
        rw [sum_range_succ,Nat.cast_succ]
        linarith only [low,ih,eq]
    have hu : ∑ j ∈ range H, 1 / ((j:ℝ)+1) ≤ L := (harmonic H hH).trans (add_le_add_right lh _)
    refine ⟨by exact_mod_cast tp, by linarith only [ub], ?_⟩
    apply le_trans _ lo
    calc
      _ ≤ 8*(48*(153*L))^2*L^2*B := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ B * L^4 by positivity]
  have h1 : (1:ℝ) ≤ h := by
    have le := single_le_sum (s := range H) (f := fun j : ℕ => 1 / ((j : ℝ)+1))
      (fun j _ => by positivity) (mem_range.mpr (show 0 < H from hH))
    simpa [h] using le
  have hp : (1:ℝ) ≤ H := by exact_mod_cast hH
  have gv (b : Bool) (t : ℕ) : 0 ≤ Γ b t ∧ Γ b t ≤ 48 * I t := by
    have l0 : 0 ≤ L t := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
    have li : L t ≤ I t := by
      refine Real.log_le_log (by positivity) ?_
      apply (le_div_iff₀ hd).mpr
      have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
      have t4 : (t:ℝ)+1 ≤ ((t:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by decide)
      calc
        _ ≤ 4 + 2*(t:ℝ) := mul_le_of_le_one_right (by positivity) hd1.le
        _ ≤ 16 * ((t:ℝ)+1) := by linarith only [t0]
        _ ≤ 16 * H * ((t:ℝ)+1)^4 := by gcongr; linarith
    have i0 := l0.trans li
    cases b
    · simp only [Γ, Bool.false_eq_true, if_false]
      exact ⟨by positivity, le_rfl⟩
    · simp only [Γ, if_true]
      refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (by norm_num)⟩
      exact sqrt_le_iff.mpr ⟨i0, by rw [sq]; exact mul_le_mul_of_nonneg_left li i0⟩
  have visited (g t d ω i j) : V g t d ω i j ≤ A g i j := by
    simpa [V] using card_le_univ (univ.image (vis g t d ω i j))
  have terminal (g) (onlyOne : ∀ i, A g i 0 = 1) (x : ∀ i, X g i) : gap g x = 0 := by
    have eq (i) (y : X g i) : q g i y = q g i (x i) := by
      funext a
      have sing (z : X g i) : q g i z a * p g i a = 1 := by
        have h0 := mass g i z
        rw [sum_eq_single a] at h0
        · exact h0
        · intro e _ ne
          exfalso
          apply ne
          exact Fin.ext (by have := onlyOne i; omega)
        · simp
      have nn : p g i a ≠ 0 := by intro hf; simpa [hf] using sing y
      exact mul_right_cancel₀ nn ((sing y).trans (sing (x i)).symm)
    let _ : Nonempty (X g 0) := ⟨x 0⟩
    let _ : Nonempty (X g 1) := ⟨x 1⟩
    have e0 : (fun y => pay g (q g 0 y) (q g 1 (x 1))) =
        (fun _ : X g 0 => pay g (q g 0 (x 0)) (q g 1 (x 1))) := by
      funext y
      rw [eq 0 y]
    have e1 : (fun y => pay g (q g 0 (x 0)) (q g 1 y)) =
        (fun _ : X g 1 => pay g (q g 0 (x 0)) (q g 1 (x 1))) := by
      funext y
      rw [eq 1 y]
    unfold gap
    rw [e0,e1,Set.range_const,Set.range_const,csSup_singleton,csInf_singleton,sub_self]
  have transfer (F : G → Prop) (a c : ℝ) (ha0 : 0 ≤ a) (hc0 : 0 ≤ c)
      (hc : c ≤ 8*h^2)
      (bound : ∀ g, F g → ∀ v : Fin 2 → ℕ → ℕ, (∀ i j, j < H → v i j ≤ A g i j) →
        (W (A g) v)^2 ≤ c*a) : result F a c := by
    have achieved (b t) (ht : 1 ≤ t) (size : (Γ b t)^2*c*a/ε^2 ≤ t)
        (g) (hg : F g) : risk g t (alg b t) ≤ δ := by
      let d := alg b t
      have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t from ht)
      have good (ω : Ω g t d) : Γ b t/√(t:ℝ) * W (A g) (V g t d ω) ≤ ε := by
        have lim := bound g hg (V g t d ω) (fun i j _ => visited g t d ω i j)
        have hnn : 0 ≤ W (A g) (V g t d ω) := by
          unfold W
          exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split <;> positivity))
        have γ := (gv b t).1
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : 0 < √(t:ℝ))).mpr
        apply (sq_le_sq₀ (mul_nonneg γ hnn) (mul_nonneg he.le (sqrt_nonneg _))).mp
        rw [mul_pow,mul_pow,Real.sq_sqrt tp.le]
        have hl := (div_le_iff₀ (by positivity : 0 < ε^2)).mp size
        rw [mul_comm (ε^2)]
        exact (mul_le_mul_of_nonneg_left lim (sq_nonneg (Γ b t))).trans
          (by rw [← mul_assoc]; exact hl)
      have hbad : risk g t d ≤
          ∑ ω, if Γ b t / √(t:ℝ) * W (A g) (V g t d ω) < gap g (out g t d ω)
            then w g t d ω else 0 := by
        unfold risk
        rw [← norm g t d, ← sum_sub_distrib]
        apply sum_le_sum
        intro ω _
        by_cases ok : gap g (out g t d ω) ≤ ε
        · rw [if_pos ok,sub_self]
          split
          · exact hw _ _ _ _
          · exact le_rfl
        · rw [if_neg ok,sub_zero,if_pos ((good ω).trans_lt (not_le.mp ok))]
      exact hbad.trans (high g b t ht)
    obtain ⟨pos,upperB,lowerB⟩ := trial H (B a) δ hH (le_max_left _ _) hd hd1.le
    have t1 : 1 ≤ T a := pos
    have t2 : (T a : ℝ) ≤ 2^33 * B a * r a^4 := upperB
    have t3 : 8 * (48*I (T a))^2 * h^2 * B a ≤ T a := lowerB
    have enough (b) : (Γ b (T a))^2*c*a/ε^2 ≤ T a := by
      obtain ⟨lp,up⟩ := gv b (T a)
      have ub : a / ε^2 ≤ B a := le_max_right _ _
      calc
        _ = (Γ b (T a))^2*c*(a/ε^2) := by ring
        _ ≤ (48 * I (T a))^2*(8*h^2)*B a := by
          exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ lp up _) hc hc0 (sq_nonneg _)) ub
            (div_nonneg ha0 (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (by positivity))
        _ = 8 * (48*I (T a))^2 * h^2 * B a := by ring
        _ ≤ _ := t3
    have success := fun b => achieved b (T a) t1 (enough b)
    have mem : T a ∈ feasible F := ⟨alg false (T a), success false⟩
    refine ⟨achieved,t1,t2,success,⟨Nat.sInf_mem ⟨_,mem⟩,fun _ n => Nat.sInf_le n⟩,
       Nat.sInf_le mem,?_⟩
    intro zero
    have eq (g) (hg : F g) : ∀ x, gap g x = 0 := by
      apply terminal
      intro i
      have g0 := ha g i 0 hH
      by_contra hf
      have active : 2 ≤ A g i 0 := by omega
      let f := fun i j => if 2 ≤ A g i j then √(1:ℝ) else 0
      have fp (i j) : 0 ≤ f i j := by unfold f; split <;> positivity
      have posW : 1 ≤ W (A g) (fun _ _ => 1) := by
        have le : 1 ≤ ∑ j ∈ range H, f i j := by
          have h0 := single_le_sum (s := range H) (f := f i) (fun j _ => fp i j)
            (mem_range.mpr (show 0 < H from hH))
          simpa only [f,active,if_true,Real.sqrt_one] using h0
        have h1' : 1 ≤ ∑ i, ∑ j ∈ range H, f i j :=
          le.trans (single_le_sum (fun i _ => sum_nonneg (fun j _ => fp i j)) (mem_univ i))
        simpa [f,W] using h1'
      have lim := bound g hg (fun _ _ => 1) (ha g)
      rw [zero,mul_zero] at lim
      exact (not_le_of_gt (show (0:ℝ) < 1 by norm_num)) ((one_le_pow₀ posW).trans lim)
    refine ⟨Nat.eq_zero_of_le_zero (Nat.sInf_le (s:=feasible F) ?_),eq⟩
    refine ⟨alg false 0,?_⟩
    intro g hg
    simpa [risk,eq g hg,he.le,norm] using hd.le
  have profAll (F : G → Prop) (sub : ∀ g, F g → upper g) : result F Φ (8*h^2) := by
    refine transfer F Φ (8*h^2) (by positivity) (by positivity) le_rfl ?_
    intro g hg v hv
    let s (i : Fin 2) := ∑ j ∈ range H, if 2 ≤ A g i j then √(v i j : ℝ) else 0
    have sn (i) : 0 ≤ s i := sum_nonneg (fun _ _ => by split <;> positivity)
    have side (i) : s i ≤ h * √(2*(Φ:ℝ)) := by
      unfold h s
      rw [sum_mul]
      apply sum_le_sum
      intro j hj
      have jh := mem_range.mp hj
      have dj : 0 < (j:ℝ)+1 := by positivity
      split_ifs with two
      · have au := sub g hg i j jh
        have vu := hv i j jh
        have less : (u i j - 1) * (j+1)^2 ≤ Φ :=
          le_sup (f:=fun x : Fin 2 × ℕ => (u x.1 x.2 - 1) * (x.2+1)^2)
            (mem_product.mpr ⟨mem_univ i,hj⟩ : (i,j) ∈ (univ ×ˢ range H))
        have vu' : v i j * (j+1)^2 ≤ 2*Φ := by
          calc
            _ ≤ (2*(u i j-1))*(j+1)^2 := Nat.mul_le_mul_right _ (by omega)
            _ = 2*((u i j-1)*(j+1)^2) := by ring
            _ ≤ _ := Nat.mul_le_mul_left 2 less
        rw [one_div, inv_mul_eq_div]
        apply (le_div_iff₀ dj).mpr
        apply (sq_le_sq₀ (by positivity) (by positivity)).mp
        rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
        exact_mod_cast vu'
      · positivity
    have sum_s : W (A g) v = s 0 + s 1 := Fin.sum_univ_two s
    rw [sum_s]
    calc
      _ ≤ (h * √(2*(Φ:ℝ)) + h * √(2*(Φ:ℝ)))^2 :=
        pow_le_pow_left₀ (add_nonneg (sn _) (sn _)) (add_le_add (side 0) (side 1)) _
      _ = _ := by
        rw [← two_mul, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
  have capAll (F : G → Prop) (sub : ∀ g, F g → cap g) : result F Dsum 4 := by
    refine transfer F Dsum 4 (by unfold Dsum; positivity) (by norm_num)
      (by linarith only [show 1 ≤ h^2 from one_le_pow₀ h1]) ?_
    intro g hg v hv
    let S := fun i => (range H).filter (fun j => 2 ≤ A g i j)
    let z := fun i => ∑ j ∈ S i, √(v i j : ℝ)
    let K := fun i => (E i : ℝ) * (min (E i) H : ℕ)
    have one (i) : z i ^ 2 ≤ 2*K i := by
      have inc : S i ⊆ range H := filter_subset _ _
      have hsingle : (∑ j ∈ S i, (A g i j - 1)) ≤ E i := by
        apply le_trans (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _))
        rw [sum_tsub_distrib (range H) (fun j hj => ha g i j (mem_range.mp hj)),sum_const,
            card_range,smul_eq_mul,mul_one]
        have := sub g hg i
        omega
      have hsize : (S i).card ≤ min (E i) H := by
        refine le_min ?_ (by simpa using card_le_card inc)
        have aux : ∑ _j ∈ S i, (1:ℕ) ≤ ∑ j ∈ S i, (A g i j - 1) := by
          apply sum_le_sum
          intro j hj
          have := (mem_filter.mp hj).2
          omega
        simpa using aux.trans hsingle
      have htotal : (∑ j ∈ S i, v i j) ≤ 2 * E i := by
        apply le_trans _ (Nat.mul_le_mul_left 2 hsingle)
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        have := (mem_filter.mp hj).2
        have := hv i j (mem_range.mp (inc hj))
        omega
      have cs := sum_mul_sq_le_sq_mul_sq (S i) (fun _ => (1:ℝ)) (fun j => √(v i j : ℝ))
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_sqrt (Nat.cast_nonneg _)] at cs
      refine le_trans cs ?_
      have hsize' : ((S i).card : ℝ) ≤ (min (E i) H : ℕ) := by exact_mod_cast hsize
      have htotal' : (∑ j ∈ S i, (v i j : ℝ)) ≤ 2 * E i := by exact_mod_cast htotal
      refine (mul_le_mul hsize' htotal' (by positivity) (by positivity)).trans_eq ?_
      unfold K
      ring
    have sum_z : W (A g) v = z 0 + z 1 := by
      simp only [W,z,S,Fin.sum_univ_two,sum_filter]
    change (W (A g) v)^2 ≤ 4 * ∑ i, K i
    rw [sum_z, Fin.sum_univ_two]
    nlinarith only [one 0,one 1,sq_nonneg (z 0 - z 1)]
  exact ⟨profAll upper (fun _ h => h), profAll exactProfile (fun _ a i j hj => (a i j hj).le),
    capAll cap (fun _ h => h),profAll,capAll⟩

end AdaptiveFTRL.Foundations.MinimaxUpper
