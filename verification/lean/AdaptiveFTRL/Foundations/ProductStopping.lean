import Mathlib

namespace AdaptiveFTRL.Foundations.ProductStopping
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Finset Filter Topology
open scoped Classical

/- Proposition 22. The deterministic cap J is chosen before quantifying
over the independent restarts. Each epoch may have a different finite
sample space and an arbitrary joint law for the two players. The inputs
are the marginal simultaneous regret bounds of the regret analysis, the regret
identity and the coordinate capacities. No common sample space, success
event or probability estimate for the selected epoch is assumed.

The proof constructs the product probability, verifies independence and
its marginals, and identifies the original regret threshold with the
one used by each private bit. The first joint pass is a stopping time
for the bit history. Its gap, total number of episodes and probability
of failure are bounded in the same statement. -/
theorem result (H : ℕ) (hH : 0 < H) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1)
    (A : Fin 2 → Fin H → ℕ) :
    let T := fun j : ℕ => (2 : ℝ)^j
    let α := fun j : ℕ => δ / (2 : ℝ)^(j+1)
    let b := fun j : ℕ =>
      48 * Real.sqrt (Real.log (4 + 2*T j) / T j *
        Real.log (16 * H * (T j + 1)^4 / α j))
    let ready := fun j => ∀ i, b j * (∑ h, Real.sqrt (A i h : ℝ)) ≤ ε / 2
    ∃ J, ready J ∧ (∀ j < J, ¬ ready j) ∧
      ∀ (X : Fin (J+1) → Type) [∀ j, Fintype (X j)]
        (p : ∀ j, X j → ℝ), (∀ j x, 0 ≤ p j x) → (∀ j, ∑ x, p j x = 1) →
      ∀ (V : ∀ j, X j → Fin 2 → Fin H → ℕ)
        (R : ∀ j, X j → Fin 2 → ℝ) (gap : ∀ j, X j → ℝ),
      (∀ j x i h, V j x i h ≤ A i h) →
      (∀ j x, T j.val * gap j x = ∑ i, R j x i) →
      let I := fun j => Real.log (16 * H * (T j + 1)^4 / α j)
      let L := fun j => Real.log (4 + 2*T j)
      let limit := fun (j : Fin (J+1)) x i => 48*Real.sqrt (I j.val * L j.val) *
        ∑ h, Real.sqrt (T j.val * V j x i h)
      let bad := fun j x => ∃ i, limit j x i < R j x i
      (∀ j, (∑ x, if bad j x then p j x else 0) ≤ α j.val) →
      let Ω := (j : Fin (J+1)) → X j
      let w := fun ω : Ω => ∏ j, p j (ω j)
      let bit := fun (j : Fin (J+1)) (v : Fin H → ℕ) =>
        decide (b j.val * (∑ h, Real.sqrt (v h : ℝ)) ≤ ε / 2)
      let pass := fun j (ω : Ω) => ∀ i, bit j (V j (ω j) i) = true
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω = 1) ∧
      (∀ B : ∀ j, X j → Prop, (∑ ω, if ∀ j, B j (ω j) then w ω else 0) =
        ∏ j, (∑ x, if B j x then p j x else 0)) ∧
      (∀ j (B : X j → Prop), (∑ ω, if B (ω j) then w ω else 0) =
        ∑ x, if B x then p j x else 0) ∧
      ∃ stop : Ω → Fin (J+1),
        (∀ ω, pass (stop ω) ω ∧ (∀ j < stop ω, ¬ pass j ω) ∧
          ∑ j ∈ range ((stop ω).val + 1), 2^j ≤ 2^(J+1) - (1:ℕ)) ∧
        (∀ j ω, stop ω ≤ j ↔ ∃ k ≤ j, pass k ω) ∧
        (∑ ω, if ε < gap (stop ω) (ω (stop ω)) then w ω else 0) ≤ δ := by
  intro T α b ready
  have epoch : (∀ j, 0 < α j ∧ α j < 1) ∧ (∀ j, 0 ≤ b j) ∧
      Tendsto b atTop (𝓝 0) ∧ ∃ J, ready J ∧ ∀ j < J, ¬ ready j := by
    have t1 (j : ℕ) : 1 ≤ T j := one_le_pow₀ (by norm_num)
    have tp (j : ℕ) : 0 < T j := lt_of_lt_of_le zero_lt_one (t1 j)
    have ap (j : ℕ) : 0 < α j := by unfold α; positivity
    have bp (j : ℕ) : 0 ≤ b j := by unfold b; positivity
    refine ⟨fun j => ⟨ap j, ?_⟩, bp, ?_⟩
    · exact (div_lt_one (tp (j+1))).mpr (lt_of_lt_of_le hδ' (t1 (j+1)))
    let C := 512 * (H : ℝ) / δ
    have cp : 0 < C := by unfold C; positivity
    have logT (j : ℕ) : Real.log (T j) ≤ j := by
      unfold T
      rw [Real.log_pow]
      have two : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
      exact mul_le_of_le_one_right (by positivity) two
    have upper (j : ℕ) (hj : 1 ≤ j) :
        b j ≤ 48 * Real.sqrt ((6 * (C + 5)) * ((j:ℝ)^2 / (2:ℝ)^j)) := by
      have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
      have ht := tp j
      have ha := ap j
      have L : Real.log (4 + 2*T j) ≤ 6 * j := by
        calc
          _ ≤ Real.log (6 * T j) := Real.log_le_log (by positivity) (by linarith [t1 j])
          _ = Real.log 6 + Real.log (T j) := Real.log_mul (by norm_num) ht.ne'
          _ ≤ 6 * j := by
            linarith [logT j, Real.log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)]
      have I : Real.log (16 * H * (T j + 1)^4 / α j) ≤ (C + 5) * j := by
        have αeq : α j = δ / (T j * 2) := by unfold α T; rw [pow_succ]
        calc
          _ ≤ Real.log (C * T j ^ 5) := by
            apply Real.log_le_log (by positivity)
            rw [αeq]
            calc
              _ ≤ 16 * H * (2 * T j)^4 / (δ / (T j * 2)) := by
                gcongr
                linarith [t1 j]
              _ = C * T j ^ 5 := by unfold C; field_simp; ring
          _ = Real.log C + 5 * Real.log (T j) := by
            rw [Real.log_mul cp.ne' (by positivity), Real.log_pow]; norm_num
          _ ≤ (C + 5) * j := by
            linarith [Real.log_le_sub_one_of_pos cp, logT j, mul_le_mul_of_nonneg_left hj' cp.le]
      have L0 : 0 ≤ Real.log (4 + 2*T j) := Real.log_nonneg (by linarith)
      unfold b
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ Real.log (4 + 2*T j) / T j * ((C + 5) * j) :=
          mul_le_mul_of_nonneg_left I (div_nonneg L0 ht.le)
        _ ≤ (6 * j / T j) * ((C + 5) * j) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right L ht.le) (by positivity)
        _ = _ := by unfold T; ring
    have bzero : Tendsto b atTop (𝓝 0) := by
      have ratio := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 2 by norm_num)
      have lim := ((ratio.const_mul (6 * (C + 5))).sqrt).const_mul 48
      rw [mul_zero, Real.sqrt_zero, mul_zero] at lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
        (Eventually.of_forall bp) ((eventually_ge_atTop 1).mono upper)
    have eventuallyReady : ∀ᶠ j in atTop, ready j := by
      unfold ready
      apply eventually_all.mpr
      intro i
      have lim := bzero.mul_const (∑ h, Real.sqrt (A i h : ℝ))
      rw [zero_mul] at lim
      exact (lim.eventually (gt_mem_nhds (show (0:ℝ) < ε / 2 by positivity))).mono
        (fun _ h => le_of_lt h)
    have yes : ∃ j, ready j := eventuallyReady.exists
    exact ⟨bzero, Nat.find yes, Nat.find_spec yes, fun _ hj => Nat.find_min yes hj⟩
  obtain ⟨_,hb,_,J,okJ,firstJ⟩ := epoch
  refine ⟨J,okJ,firstJ,?_⟩
  intro X _ p hp hmass V R gap hV hgap I L limit bad hbad Ω w bit pass
  have hw (ω : Ω) : 0 ≤ w ω := prod_nonneg fun _ _ => hp _ _
  have norm : ∑ ω, w ω = 1 := by
    unfold w
    rw [← Fintype.prod_sum p]
    simp [hmass]
  have independent (B : ∀ j, X j → Prop) :
      (∑ ω, if ∀ j, B j (ω j) then w ω else 0) =
        ∏ j, (∑ x, if B j x then p j x else 0) := by
    rw [Fintype.prod_sum (fun j x => if B j x then p j x else 0)]
    apply sum_congr rfl
    intro ω _
    by_cases h : ∀ j, B j (ω j)
    · rw [if_pos h]
      exact prod_congr rfl fun j _ => (if_pos (h j)).symm
    · rw [if_neg h]
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm
  have marginal (j) (B : X j → Prop) :
      (∑ ω, if B (ω j) then w ω else 0) = ∑ x, if B x then p j x else 0 := by
    let C : ∀ i, X i → Prop := fun i x => ∀ h : i = j, B (h ▸ x)
    have eq (ω : Ω) : (∀ i, C i (ω i)) ↔ B (ω j) := by
      constructor
      · exact fun h => h j rfl
      · intro h i hi
        subst i
        exact h
    have d := independent C
    simp_rw [eq] at d
    rw [d,prod_eq_single j]
    · simp [C]
    · intro i _ ne
      simp [C,ne,hmass]
    · simp
  refine ⟨hw,norm,independent,marginal,?_⟩
  let S := fun ω => univ.filter (fun j => pass j ω)
  have nonempty (ω : Ω) : (S ω).Nonempty := by
    let j : Fin (J+1) := ⟨J, Nat.lt_succ_self J⟩
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,fun i => decide_eq_true ?_⟩⟩
    refine le_trans ?_ (okJ i)
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => Real.sqrt_le_sqrt ?_) (hb J)
    exact_mod_cast hV j (ω j) i h
  let stop := fun ω => (S ω).min' (nonempty ω)
  have good (ω : Ω) : pass (stop ω) ω := (mem_filter.mp (min'_mem (S ω) (nonempty ω))).2
  have least (ω : Ω) (j) (hj : pass j ω) : stop ω ≤ j :=
    min'_le (S ω) _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
  refine ⟨stop, ?_, ?_, ?_⟩
  · intro ω
    refine ⟨good ω,fun j lt hj => lt.not_ge (least ω j hj),?_⟩
    have geom (n : ℕ) : (∑ j ∈ range n, 2^j) + (1:ℕ) = 2^n := by
      induction n with
      | zero => simp
      | succ k ih => rw [sum_range_succ,pow_succ]; omega
    have le : 2^((stop ω).val + 1) ≤ (2:ℕ)^(J+1) :=
      Nat.pow_le_pow_right (by decide) (stop ω).isLt
    have := geom ((stop ω).val+1)
    omega
  · intro j ω
    exact ⟨fun h => ⟨stop ω,h,good ω⟩,fun ⟨k,hk,h⟩ => (least ω k h).trans hk⟩
  · have scale (t : ℕ) : T t * b t = 48*Real.sqrt (I t * L t)*Real.sqrt (T t) := by
      have tp : 0 < T t := by unfold T; positivity
      have eq : T t * Real.sqrt (L t / T t * I t) =
          Real.sqrt (T t) * Real.sqrt (I t * L t) := by
        rw [← Real.sqrt_mul tp.le]
        have e : T t * (I t * L t) = (T t)^2 * (L t / T t * I t) := by
          field_simp
        rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq tp.le]
      change T t * (48 * Real.sqrt (L t / T t * I t)) = _
      rw [mul_left_comm,eq]
      ring
    have conversion (j : Fin (J+1)) x i :
        limit j x i = T j.val * (b j.val * ∑ h, Real.sqrt (V j x i h : ℝ)) := by
      unfold limit
      have tp : 0 < T j.val := by unfold T; positivity
      simp_rw [Real.sqrt_mul tp.le]
      rw [← mul_sum, ← mul_assoc (T j.val),scale]
      simp only [mul_assoc]
    have failure (ω : Ω) (hj : ε < gap (stop ω) (ω (stop ω))) :
        bad (stop ω) (ω (stop ω)) := by
      by_contra hn
      unfold bad at hn
      push Not at hn
      have tp : 0 < T (stop ω).val := by unfold T; positivity
      have le (i) : R (stop ω) (ω (stop ω)) i ≤ T (stop ω).val * (ε/2) := by
        apply (hn i).trans
        rw [conversion]
        exact mul_le_mul_of_nonneg_left (of_decide_eq_true (good ω i)) tp.le
      have g := mul_lt_mul_of_pos_left hj tp
      rw [hgap,Fin.sum_univ_two] at g
      linarith only [g,le 0,le 1]
    have geo (n : ℕ) : ∑ j ∈ range n, δ / (2:ℝ)^(j+1) = δ - δ / 2^n := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, ih, pow_succ]
        ring
    let cost := fun (j : Fin (J+1)) (ω : Ω) => if bad j (ω j) then w ω else 0
    have pos (j) (ω : Ω) : 0 ≤ cost j ω := by unfold cost; split <;> simp [hw]
    calc
      _ ≤ ∑ ω, ∑ j, cost j ω := by
        refine sum_le_sum fun ω _ => ?_
        split
        next h =>
          have hh := failure ω h
          have hs : cost (stop ω) ω = w ω := if_pos hh
          conv_lhs => rw [← hs]
          exact single_le_sum (f:=fun j => cost j ω) (fun j _ => pos j ω) (mem_univ _)
        next => exact sum_nonneg fun j _ => pos j ω
      _ = ∑ j, ∑ ω, cost j ω := sum_comm
      _ ≤ ∑ j : Fin (J+1), α j.val :=
        sum_le_sum fun j _ => by
          refine le_trans ?_ (hbad j)
          apply le_of_eq
          refine Eq.trans ?_ ((marginal j (bad j)).trans ?_)
          · apply sum_congr rfl
            intro ω _
            unfold cost
            by_cases h : bad j (ω j) <;> simp [h]
          · apply sum_congr rfl
            intro x _
            by_cases h : bad j x <;> simp [h]
      _ = ∑ j ∈ range (J+1), α j := Fin.sum_univ_eq_sum_range α _
      _ ≤ δ := by unfold α; rw [geo]; exact sub_le_self _ (by positivity)

end AdaptiveFTRL.Foundations.ProductStopping
