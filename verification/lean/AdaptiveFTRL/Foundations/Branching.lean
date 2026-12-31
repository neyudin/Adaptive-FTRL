import Mathlib

namespace AdaptiveFTRL.Foundations.Branching
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
open Finset Real
open scoped Classical

/- Corollary 19. A horizon of H=n+1 has depths 0,...,n. The set X i
indexes private information sets, D i is the finite set of own actions
distinguished by information set and own gives that set. An information
set has a unique previous own action par, or none. The sets reach
list the reachable information sets. Every reachable menu has at least
two actions, and every nonterminal reachable action has a reachable
child. No choice or disjointness of successors is supplied.

For tuning b and budget t, Ω b t carries the law of runs. The only
statistical estimate is the high-probability gap bound of the unit-prior variant. We derive the factor 32, simultaneous pathwise count bounds
and an explicit positive budget for both tunings. -/
theorem result : ∀ (n : ℕ) (X D : Fin 2 → Type) [∀ i, Fintype (D i)]
    (own : ∀ i, D i → X i) (par : ∀ i, X i → Option (D i))
    (reach : ∀ i, ℕ → Finset (X i))
    (Ω : Bool → ℕ → Type) [∀ b t, Fintype (Ω b t)]
    (vis : ∀ b t, Ω b t → ∀ i : Fin 2, ℕ → Fin t → D i)
    (w gap : ∀ b t, Ω b t → ℝ)
    (_hw : ∀ b t ω, 0 ≤ w b t ω)
    (_norm : ∀ b t, ∑ ω, w b t ω = 1)
    (δ ε : ℝ) (_hd : 0 < δ) (_hd1 : δ < 1) (_he : 0 < ε),
    let H := n+1
    let menu := fun i x => univ.filter (fun a => own i a = x)
    let available := fun i j => univ.filter (fun a => own i a ∈ reach i j)
    let A := fun i j => (available i j).card
    let C := ∑ i, ∑ j ∈ range H, (A i j : ℝ)
    let V := fun b t (ω : Ω b t) i j => (univ.image (vis b t ω i j)).card
    let S := fun b t ω => ∑ i, ∑ j ∈ range H, √(V b t ω i j : ℝ)
    let I := fun t : ℕ => log (16 * H * ((t:ℝ)+1)^4 / δ)
    let L := fun t : ℕ => log (4+2*(t:ℝ))
    let Γ := fun (b : Bool) t => if b then 48 * √(I t * L t) else 48 * I t
    let B := max 1 (C/ε^2)
    let r := 1 + log (16 * H * B / δ)
    let T := ⌈2^32 * B * r^2⌉₊
    let success := fun b t => ∑ ω, if gap b t ω ≤ ε then w b t ω else 0
    (∀ i j, j ≤ n → ∀ x ∈ reach i j, 2 ≤ (menu i x).card) →
    (∀ i j, j < n → ∀ a ∈ available i j, ∃ x ∈ reach i (j+1), par i x = some a) →
    (∀ b t ω i j, j ≤ n → ∀ s, vis b t ω i j s ∈ available i j) →
    (∀ b t, 1 ≤ t →
      (∑ ω, if Γ b t / √(t:ℝ) * S b t ω < gap b t ω then w b t ω else 0) ≤ δ) →
    (∀ i j, j < n → 2 * A i j ≤ A i (j+1)) ∧
    (∀ b t ω, S b t ω ≤ 4 * √(2 * C)) ∧
    (∀ b t, 1 ≤ t → 32 * (Γ b t)^2 * C / ε^2 ≤ t → 1 - δ ≤ success b t) ∧
    1 ≤ T ∧ (T:ℝ) ≤ 2^33 * B * r^2 ∧
    (∀ b, 32 * (Γ b T)^2 * C / ε^2 ≤ T ∧ 1 - δ ≤ success b T) := by
  have trial (H : ℕ) (B δ : ℝ) (hH : 1 ≤ H) (hB : 1 ≤ B)
      (hd : 0 < δ) (hd1 : δ ≤ 1) :
      let L := 1 + log (16 * H * B / δ)
      let T := ⌈2^32 * B * L^2⌉₊
      let I := log (16 * H * ((T:ℝ)+1)^4 / δ)
      1 ≤ T ∧ (T:ℝ) ≤ 2^33 * B * L^2 ∧
        32 * (48*I)^2 * B ≤ T := by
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
    have t1 : 1 ≤ B * L^2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ l1)
    have lo : 2^32 * B * L^2 ≤ (T:ℝ) := Nat.le_ceil _
    have hi : (T:ℝ) < 2^32 * B * L^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have ub : (T:ℝ) + 1 ≤ 2^33 * B * L^2 := by linarith only [hi,t1]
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
    refine ⟨by exact_mod_cast tp, by linarith only [ub], ?_⟩
    apply le_trans _ lo
    calc
      _ ≤ 32*(48*(153*L))^2*B := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ B * L^2 by positivity]
  have aggregate (n : ℕ) (A V : Fin 2 → ℕ → ℕ)
      (grow : ∀ i j, j < n → 2 * (A i j : ℝ) ≤ A i (j+1))
      (hvis : ∀ i j, j ≤ n → V i j ≤ A i j) :
      let C := ∑ i, ∑ j ∈ range (n+1), (A i j : ℝ)
      (∑ i, ∑ j ∈ range (n+1), √(V i j : ℝ)) ≤ 4 * √(2 * C) := by
    intro C
    have step (i : Fin 2) (j : ℕ) (hj : j < n) :
        4 * √(A i j : ℝ) ≤ 3 * √(A i (j+1) : ℝ) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith [grow i j hj, Nat.cast_nonneg (α := ℝ) (A i j)]
    have geometric (i : Fin 2) (k : ℕ) (hk : k ≤ n) :
        (∑ j ∈ range (k+1), √(V i j : ℝ)) ≤ 4 * √(A i k : ℝ) := by
      induction k with
      | zero =>
        rw [sum_range_succ, sum_range_zero, zero_add]
        have hv : (V i 0 : ℝ) ≤ A i 0 := by exact_mod_cast hvis i 0 hk
        linarith [Real.sqrt_le_sqrt hv, Real.sqrt_nonneg (A i 0 : ℝ)]
      | succ k ih =>
        rw [sum_range_succ]
        have hv : (V i (k+1) : ℝ) ≤ A i (k+1) := by exact_mod_cast hvis i (k+1) hk
        linarith [ih (by omega), step i k hk, Real.sqrt_le_sqrt hv]
    have hpos : 0 ≤ C := by unfold C; positivity
    have hlast : (A 0 n : ℝ) + A 1 n ≤ C := by
      unfold C
      rw [Fin.sum_univ_two, sum_range_succ, sum_range_succ]
      have h0 : 0 ≤ ∑ j ∈ range n, (A 0 j : ℝ) := by positivity
      have h1 : 0 ≤ ∑ j ∈ range n, (A 1 j : ℝ) := by positivity
      linarith
    have hroot : √(A 0 n : ℝ) + √(A 1 n : ℝ) ≤ √(2 * C) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * C)]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (A 0 n)),
        Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (A 1 n)),
        sq_nonneg (√(A 0 n : ℝ) - √(A 1 n : ℝ))]
    have bound : (∑ i, ∑ j ∈ range (n+1), √(V i j : ℝ)) ≤ 4 * √(2 * C) := by
      rw [Fin.sum_univ_two]
      linarith [geometric 0 n le_rfl, geometric 1 n le_rfl]
    exact bound
  intro n X D _ own par reach Ω _ vis w gap hw norm δ ε hd hd1 he
    H menu available A C V S I L Γ B r T success branch extend legal law
  have grow (i j) (hj : j < n) : 2 * A i j ≤ A i (j+1) := by
    let P := (available i j).image (@some (D i))
    let g := fun a => par i (own i a)
    let R := available i (j+1)
    have two (e) (he : e ∈ P) : 2 ≤ (R.filter (fun a => g a = e)).card := by
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      obtain ⟨x,hx,p⟩ := extend i j hj d hd
      refine le_trans (branch i (j+1) hj x hx) (card_le_card ?_)
      intro a ha
      have m := (mem_filter.mp ha).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rwa [m]
      · unfold g
        rwa [m]
    have pc : P.card = A i j := card_image_of_injective _ (fun _ _ h => Option.some.inj h)
    calc
      _ = ∑ _e ∈ P, (2:ℕ) := by rw [sum_const,smul_eq_mul,pc,mul_comm]
      _ ≤ ∑ e ∈ P, (R.filter fun a => g a = e).card := sum_le_sum two
      _ = (R.filter fun a => g a ∈ P).card := sum_card_fiberwise_eq_card_filter R P g
      _ ≤ _ := card_le_card (filter_subset _ R)
  have gr (i j) (hj : j < n) : 2 * (A i j : ℝ) ≤ A i (j+1) := by
    exact_mod_cast grow i j hj
  have path (b t ω) : S b t ω ≤ 4 * √(2 * C) := by
    refine aggregate n A (V b t ω) gr ?_
    intro i j hj
    apply card_le_card
    intro a ha
    obtain ⟨s,_,rfl⟩ := mem_image.mp ha
    exact legal b t ω i j hj s
  have hp : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by unfold H; omega)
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
  have cp : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have t2 : 1 ≤ H := by unfold H; omega
  have npr := trial H B δ t2 (le_max_left _ _) hd hd1.le
  have t1 : 1 ≤ T := npr.1
  have te : (T:ℝ) ≤ 2^33 * B * r^2 := npr.2.1
  have need : 32 * (48*I T)^2 * B ≤ T := npr.2.2
  have ub : C/ε^2 ≤ B := le_max_right _ _
  clear_value T Γ I S C
  have enough (b t) (ht : 1 ≤ t) (hb : 32 * (Γ b t)^2 * C / ε^2 ≤ t) :
      1 - δ ≤ success b t := by
    have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t from ht)
    have a := (gv b t).1
    have bound (ω) : Γ b t / √(t:ℝ) * S b t ω ≤ ε := by
      refine (mul_le_mul_of_nonneg_left (path b t ω)
        (div_nonneg a (Real.sqrt_nonneg _))).trans ?_
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < √(t:ℝ))).mpr
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      have e := (div_le_iff₀ (by positivity : 0 < ε^2)).mp hb
      simp only [mul_pow,Real.sq_sqrt tp.le,Real.sq_sqrt (by positivity : 0 ≤ 2*C)]
      linarith only [e]
    rw [sub_le_comm]
    refine le_trans ?_ (law b t ht)
    unfold success
    rw [← norm b t, ← sum_sub_distrib]
    apply sum_le_sum
    intro ω _
    by_cases ok : gap b t ω ≤ ε
    · rw [if_pos ok,sub_self]
      split
      · exact hw _ _ _
      · exact le_rfl
    · rw [if_neg ok,sub_zero,if_pos ((bound ω).trans_lt (not_le.mp ok))]
  refine ⟨grow,path,enough,t1,te,?_⟩
  intro b
  have ok : 32 * (Γ b T)^2 * C / ε^2 ≤ T := by
    rw [mul_div_assoc]
    obtain ⟨low,high⟩ := gv b T
    exact le_trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low high 2) (by norm_num))
      ub (div_nonneg cp (sq_nonneg _)) (by positivity)) need
  exact ⟨ok,enough b T t1 ok⟩

end AdaptiveFTRL.Foundations.Branching
