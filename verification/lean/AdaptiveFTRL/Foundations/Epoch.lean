import Mathlib

namespace AdaptiveFTRL.Foundations.Epoch
set_option autoImplicit false
open Filter Topology
open scoped Classical

/- Proposition 22, existence of the deterministic stopping epoch.
The only data are the positive horizon, a positive accuracy, a confidence
parameter in (0,1), and the two finite depth profiles. We derive convergence
for the exact schedule of the local test and the least index J satisfying
the hypothesis "ready" in Stopping.lean. -/
theorem result (H : ℕ) (hH : 0 < H) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1)
    (A : Fin 2 → Fin H → ℕ) :
    let T := fun j : ℕ => (2 : ℝ)^j
    let α := fun j : ℕ => δ / (2 : ℝ)^(j+1)
    let b := fun j : ℕ =>
      48 * Real.sqrt (Real.log (4 + 2*T j) / T j *
        Real.log (16 * H * (T j + 1)^4 / α j))
    let ready := fun j => ∀ i, b j * (∑ h, Real.sqrt (A i h : ℝ)) ≤ ε / 2
    (∀ j, 0 < α j ∧ α j < 1) ∧ (∀ j, 0 ≤ b j) ∧
    Tendsto b atTop (𝓝 0) ∧ ∃ J, ready J ∧ ∀ j < J, ¬ ready j := by
  intro T α b ready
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

end AdaptiveFTRL.Foundations.Epoch
