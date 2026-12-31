import Mathlib

namespace AdaptiveFTRL.Foundations.HiddenArm
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Finset Real MeasureTheory
open scoped Classical

/- Theorem 18, intermediate accuracies. The unknown prefix is j. One
   selected prefix is tested per episode. The seed includes all random
   choices and may have an arbitrary probability distribution. A learner
   may use each previous hit or miss in all its future actions. This proof
   constructs the binary record, counts the successes for each fixed seed
   and integrates the count. Only the success events need be measurable. -/
theorem result {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k d D N : ℕ) (hk : 2 ≤ k) (hd : 0 < d) (hD : D ≤ 2*k*d^2)
    (ε δ : ℝ) (he : (d:ℝ)/16 ≤ ε) (hδ : δ ≤ 1/8)
    (he' : ε < (1 - 1 / (((k/2 : ℕ) : ℝ) + 1)) * d)
    (act : Ω → ℕ → (ℕ → Bool) → Fin k)
    (out : Ω → (ℕ → Bool) → Fin k → ℝ)
    (hact : ∀ i t r s, (∀ a < t, r a = s a) → act i t r = act i t s)
    (hout : ∀ i r s, (∀ a < N, r a = s a) → out i r = out i s)
    (hpos : ∀ i r j, 0 ≤ out i r j)
    (hsum : ∀ i r, ∑ j, out i r j = 1)
    :
    let prefixBits := fun i j (n : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool)
      (fun _ => false) (fun t past => Function.update past t (decide (act i t past = j))) n
    let tr := fun i j => prefixBits i j N
    let pass := fun j => {i | (d:ℝ) * (1 - out i (tr i j) j) ≤ ε}
    (∀ i j t, t < N → (tr i j t = true ↔ act i t (tr i j) = j)) ∧
    ((∀ j, MeasurableSet (pass j)) → (∀ j, 1-δ ≤ μ.real (pass j)) →
      3 * (k:ℝ) / 8 ≤ N ∧ 3 * (D:ℝ) / (4096 * ε^2) ≤ N) := by
  intro prefixBits tr pass
  have stable (i j) (t n) (lt : t < n) :
      prefixBits i j n t = decide (act i t (prefixBits i j t) = j) := by
    induction n with
    | zero => omega
    | succ n ih =>
      change Function.update (prefixBits i j n) n (decide (act i n (prefixBits i j n) = j)) t = _
      by_cases eq : t = n
      · subst t
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne eq]
        exact ih (by omega)
  have hgame (i j t) (ht : t < N) : tr i j t = true ↔ act i t (tr i j) = j := by
    have past : ∀ a < t, prefixBits i j N a = prefixBits i j t a :=
      fun a ha => (stable i j a N (ha.trans ht)).trans (stable i j a t ha).symm
    unfold tr
    rw [stable _ _ _ _ ht,decide_eq_true_eq,hact i t _ _ past]
  refine ⟨hgame,?_⟩
  intro measurable hacc
  let z : ℕ → Bool := fun _ => false
  let tried (i : Ω) := (range N).image (fun t => act i t z)
  let good (i : Ω) (j : Fin k) := d * (1 - out i (tr i j) j) ≤ ε
  let m := k / 2
  let heavy (i : Ω) := univ.filter (fun j => 1 / ((m:ℝ)+1) < out i z j)
  have shadow (i : Ω) (j : Fin k) (hj : j ∉ tried i) :
      ∀ a < N, tr i j a = z a := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro ha
      have neq : act i a z ≠ j := fun heq =>
        hj (mem_image.mpr ⟨a,mem_range.mpr ha,heq⟩)
      have hh := hact i a (tr i j) z (fun t ht => ih t ht (ht.trans ha))
      have ht : tr i j a ≠ true := fun ht => neq (hh.symm.trans ((hgame i j a ha).mp ht))
      simpa [z] using ht
  have large (i : Ω) : (heavy i).card ≤ m := by
    by_contra! h
    have ne := card_pos.mp (Nat.zero_lt_of_lt h)
    have one : 1 ≤ ∑ _j ∈ heavy i, 1 / ((m:ℝ)+1) := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      apply (one_le_div (by positivity : 0 < (m:ℝ)+1)).mpr
      exact_mod_cast (show m+1 ≤ (heavy i).card from h)
    have lt : (∑ _j ∈ heavy i, 1 / ((m:ℝ)+1)) < ∑ j ∈ heavy i, out i z j :=
      sum_lt_sum_of_nonempty ne (fun j hj => (mem_filter.mp hj).2)
    have le : ∑ j ∈ heavy i, out i z j ≤ 1 :=
      (sum_le_univ_sum_of_nonneg (hpos i z)).trans_eq (hsum i z)
    exact (one.trans_lt lt).not_ge le
  have coeff (i : Ω) : (∑ j, if good i j then (1:ℝ) else 0) ≤ (N:ℝ) + m := by
    rw [sum_boole]
    have sub : univ.filter (good i) ⊆ tried i ∪ heavy i := by
      intro j hj
      have hg := (mem_filter.mp hj).2
      by_cases hjt : j ∈ tried i
      · exact mem_union_left _ hjt
      apply mem_union_right
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      unfold good at hg
      rw [hout i _ _ (shadow i j hjt)] at hg
      have dd : 0 < (d:ℝ) := by exact_mod_cast hd
      unfold m
      apply lt_of_mul_lt_mul_left _ dd.le
      linarith only [hg,he']
    have triedN : (tried i).card ≤ N := card_image_le.trans_eq (card_range N)
    have all := (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add triedN (large i)))
    exact_mod_cast all
  let f := fun j => (pass j).indicator (fun _ : Ω => (1:ℝ))
  have ok (j) : Integrable (f j) μ :=
    (integrable_const 1).indicator (measurable j)
  have exactP (j) : ∫ i, f j i ∂μ = μ.real (pass j) := by
    unfold f
    rw [integral_indicator_const _ (measurable j),smul_eq_mul,mul_one]
  have both : (k:ℝ) * (1 - δ) ≤ (N:ℝ) + m := by
    calc
      _ = ∑ _j : Fin k, (1 - δ) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ ∑ j, ∫ i, f j i ∂μ := sum_le_sum (fun j _ => (hacc j).trans_eq (exactP j).symm)
      _ = ∫ i, ∑ j, f j i ∂μ := (integral_finsetSum _ (fun j _ => ok j)).symm
      _ ≤ ∫ _i : Ω, ((N:ℝ) + m) ∂μ := by
        apply integral_mono (integrable_finsetSum _ (fun j _ => ok j)) (integrable_const _)
        intro i
        change (∑ j, f j i) ≤ _
        apply le_trans _ (coeff i)
        apply sum_le_sum
        intro j _
        by_cases h : good i j
        · rw [if_pos h,show f j i = 1 from Set.indicator_of_mem (show i ∈ pass j from h) _]
        · rw [if_neg h,show f j i = 0 from Set.indicator_of_notMem (show i ∉ pass j from h) _]
      _ = _ := by simp
  have mm : 2*(m:ℝ) ≤ k := by exact_mod_cast Nat.mul_div_le k 2
  have kk : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have need : 3 * (k:ℝ) / 8 ≤ N := by
    linarith only [both,mm,mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg k)]
  refine ⟨need,le_trans ?_ need⟩
  have dd : 0 < (d:ℝ) := by exact_mod_cast hd
  have ep : 0 < ε := by linarith only [dd,he]
  have d2 : (d:ℝ)^2 ≤ 256 * ε^2 := by
    nlinarith only [pow_le_pow_left₀ dd.le (show (d:ℝ) ≤ 16 * ε by linarith only [he]) 2]
  have dd' : (D:ℝ) ≤ 2 * (k:ℝ) * (d:ℝ)^2 := by exact_mod_cast hD
  apply (div_le_iff₀ (by positivity : 0 < 4096 * ε^2)).mpr
  linarith only [dd',mul_le_mul_of_nonneg_left d2 (Nat.cast_nonneg k)]

end AdaptiveFTRL.Foundations.HiddenArm
