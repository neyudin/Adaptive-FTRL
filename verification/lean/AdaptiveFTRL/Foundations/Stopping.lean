import Mathlib

namespace AdaptiveFTRL.Foundations.Stopping
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Finset Filter Topology
open scoped Classical

/- Proposition 22. For the actual logarithmic schedule the proof finds the
first deterministic qualifying epoch before quantifying over the finite
space of runs up to this epoch. The statistical input is the bound for
each fixed epoch on either player missing its own regret bound. The
stopping rule uses only the two local tests. No independent-epoch
assumption or bound at a random stopping time is needed. -/
theorem result (H : ℕ) (hH : 0 < H) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1)
    (A : Fin 2 → Fin H → ℕ) :
    let T := fun j : ℕ => (2 : ℝ)^j
    let α := fun j : ℕ => δ / (2 : ℝ)^(j+1)
    let b := fun j : ℕ =>
      48 * Real.sqrt (Real.log (4 + 2*T j) / T j *
        Real.log (16 * H * (T j + 1)^4 / α j))
    let ready := fun j => ∀ i, b j * (∑ h, Real.sqrt (A i h : ℝ)) ≤ ε / 2
    ∃ J, ready J ∧ (∀ j < J, ¬ ready j) ∧
      ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) →
      ∀ (V : ℕ → Ω → Fin 2 → Fin H → ℕ)
        (R : ℕ → Ω → Fin 2 → ℝ) (gap : ℕ → Ω → ℝ),
      (∀ j ≤ J, ∀ ω i h, V j ω i h ≤ A i h) →
      (∀ j ≤ J, ∀ ω, gap j ω = ∑ i, R j ω i / 2^j) →
    let bound := fun j ω i => b j * ∑ h, Real.sqrt (V j ω i h : ℝ)
    let pass := fun j ω => ∀ i, bound j ω i ≤ ε / 2
    let bad := fun j ω => ∃ i, bound j ω i < R j ω i / 2^j
    (∀ j ≤ J, (∑ ω, if bad j ω then w ω else 0) ≤ δ / 2^(j+1)) →
    ∃ stop : Ω → ℕ,
      (∀ ω, stop ω ≤ J ∧ pass (stop ω) ω ∧ (∀ j < stop ω, ¬ pass j ω) ∧
        ∑ j ∈ range (stop ω + 1), 2^j ≤ 2^(J+1) - (1:ℕ)) ∧
      (∑ ω, if ε < gap (stop ω) ω then w ω else 0) ≤ δ := by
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
  intro Ω _ w hw V R gap hV hgap bound pass bad hbad
  have ok (ω : Ω) : ∃ j, pass j ω := by
    refine ⟨J, fun i => le_trans ?_ (okJ i)⟩
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => Real.sqrt_le_sqrt ?_) (hb J)
    exact_mod_cast hV J le_rfl ω i h
  let stop := fun ω => Nat.find (ok ω)
  have byJ (ω : Ω) : stop ω ≤ J := by
    apply Nat.find_min'
    intro i
    refine le_trans ?_ (okJ i)
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => Real.sqrt_le_sqrt ?_) (hb J)
    exact_mod_cast hV J le_rfl ω i h
  have good (ω : Ω) : pass (stop ω) ω := Nat.find_spec (ok ω)
  refine ⟨stop, ?_, ?_⟩
  · intro ω
    refine ⟨byJ ω,good ω,fun _ lt => Nat.find_min (ok ω) lt,?_⟩
    have geom (n : ℕ) : (∑ j ∈ range n, 2^j) + (1:ℕ) = 2^n := by
      induction n with
      | zero => simp
      | succ k ih => rw [sum_range_succ,pow_succ]; omega
    have le : 2^(stop ω + 1) ≤ (2:ℕ)^(J+1) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (byJ ω))
    have := geom (stop ω+1)
    omega
  · have failure (ω : Ω) (hj : ε < gap (stop ω) ω) : bad (stop ω) ω := by
      by_contra hn
      unfold bad at hn
      push Not at hn
      rw [hgap _ (byJ ω), Fin.sum_univ_two] at hj
      linarith [hn 0, hn 1, good ω 0, good ω 1]
    have geo (n : ℕ) : ∑ j ∈ range n, δ / (2:ℝ)^(j+1) = δ - δ / 2^n := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, ih, pow_succ]
        ring
    let cost := fun (j : ℕ) ω => if bad j ω then w ω else 0
    have pos (j : ℕ) (ω : Ω) : 0 ≤ cost j ω := by unfold cost; split <;> simp [hw]
    calc
      _ ≤ ∑ ω, ∑ j ∈ range (J+1), cost j ω := by
        refine sum_le_sum fun ω _ => ?_
        split
        next h =>
          have hh := failure ω h
          have hs : cost (stop ω) ω = w ω := if_pos hh
          conv_lhs => rw [← hs]
          exact single_le_sum (f:=fun j => cost j ω) (fun j _ => pos j ω)
            (mem_range.mpr (Nat.lt_succ_of_le (byJ ω)))
        next => exact sum_nonneg fun j _ => pos j ω
      _ = ∑ j ∈ range (J+1), ∑ ω, cost j ω := sum_comm
      _ ≤ ∑ j ∈ range (J+1), δ / (2:ℝ)^(j+1) :=
        sum_le_sum (fun j hj => hbad j (Nat.le_of_lt_succ (mem_range.mp hj)))
      _ ≤ δ := by rw [geo]; exact sub_le_self _ (by positivity)

end AdaptiveFTRL.Foundations.Stopping
