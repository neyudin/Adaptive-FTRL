import Mathlib

namespace AdaptiveFTRL.Foundations.RareMenu
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Finset Filter Real Topology
open scoped Classical

/- The unnumbered lower bound on infrequently observed menus following
Proposition 23. Z contains all learner randomization. The two games use
the same random seed and stream of indicators for a binary menu. In the
singleton game τ is the stopping time and r the first-action probability
of the deployment rule at the rare menu. Deal with finite null stopping
almost surely. Otherwise its expectation is infinite. No bound on τ or
finite seed space is used.

test and out may depend on the entire stream of private observations
through the seed, indicators and game. Their only coupling restrictions
require the same decisions as in the singleton game whenever the rare
menu has never appeared. P can be outer probability. We use additivity
only when adding one disjoint cylinder and use the one-step missing-menu
probability on each null stopping class. The tail of the distribution
of τ may be arbitrarily heavy. -/
theorem two_errors {Z : Type} (H ε δ p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (pay : 2*ε < H*p)
    (P : Set (Z × (ℕ → Bool)) → ℝ)
    (empty : P ∅ = 0) (mono : Monotone P)
    (sub : ∀ A B, P (A ∪ B) ≤ P A + P B)
    (τ : Z → ℕ) (r : Z → ℝ)
    (test : Bool → Z → List Bool → Bool)
    (out : Bool → Z → List Bool → ℝ)
    (same : ∀ j a t, t ≤ τ a → test j a (List.replicate t false) = decide (t = τ a))
    (deploy : ∀ j a, out j a (List.replicate (τ a) false) = r a) :
    let hist := fun (x : Z × (ℕ → Bool)) (t : ℕ) => List.ofFn (fun i : Fin t => x.2 i.val)
    let gap := fun (j : Bool) a => H*p*(if j then a else 1-a)
    let miss := fun n t => {x : Z × (ℕ → Bool) | τ x.1 = n ∧ ∀ s < t, x.2 s = false}
    let bad := fun j => {x : Z × (ℕ → Bool) | ∃ t,
      test j x.1 (hist x t) = true ∧ (∀ s < t, test j x.1 (hist x s) ≠ true) ∧
      ε < gap j (out j x.1 (hist x t))}
    let μ := fun n => P {x | τ x.1 = n}
    let partialMean := fun N => ∑ n ∈ range N, μ n * n
    let missProbability := sSup (Set.range fun N : ℕ => ∑ n ∈ range N, μ n * (1-p)^n)
    (∀ n B, Disjoint (miss n n) B → P (miss n n ∪ B) = P (miss n n) + P B) →
    (∀ n t, P (miss n (t+1)) = P (miss n t) * (1-p)) →
    Tendsto (fun N => ∑ n ∈ range N, μ n) atTop (𝓝 1) →
    (∀ j, P (bad j) ≤ δ) →
    missProbability ≤ 2*δ ∧
      ∀ E : ℝ, (∀ N, partialMean N ≤ E) → (1-p)^E ≤ missProbability := by
  intro hist gap miss bad μ partialMean missProbability addCell hstep total accuracy
  have μpos (n) : 0 ≤ μ n := empty.symm.le.trans (mono (Set.empty_subset _))
  have missLaw (n t) : P (miss n t) = μ n * (1-p)^t := by
    induction t with
    | zero => simp [miss,μ]
    | succ t ih => rw [hstep n t,ih,pow_succ,mul_assoc]
  have cover (n) : miss n n ⊆ bad true ∪ bad false := by
    intro x hx
    obtain ⟨clock,absent⟩ := hx
    have histEq (t : ℕ) (le : t ≤ n) : hist x t = List.replicate t false := by
      have hh : (fun i : Fin t => x.2 i.val) = fun _ => false :=
        funext fun i => absent i.val (lt_of_lt_of_le i.isLt le)
      unfold hist
      rw [hh,List.ofFn_const]
    have fails (j) (high : ε < gap j (r x.1)) : x ∈ bad j := by
      refine ⟨τ x.1,?_,?_,?_⟩
      · rw [histEq _ clock.le,same j _ _ le_rfl]
        simp
      · intro s hs
        rw [histEq _ (hs.le.trans clock.le),same j _ _ hs.le]
        simp [hs.ne]
      · rw [histEq _ clock.le,deploy]
        exact high
    by_cases large : ε < gap true (r x.1)
    · exact Or.inl (fails _ large)
    · refine Or.inr (fails _ ?_)
      have both : gap true (r x.1) + gap false (r x.1) = H*p := by simp [gap]; ring
      linarith only [large,both,pay]
  have unionMass (N : ℕ) :
      P (⋃ n ∈ range N, miss n n) = ∑ n ∈ range N, μ n * (1-p)^n := by
    induction N with
    | zero => simp [empty]
    | succ N ih =>
      have dis : Disjoint (miss N N) (⋃ n ∈ range N, miss n n) := by
        apply Set.disjoint_left.mpr
        intro x hx h'
        obtain ⟨n,hn,hx'⟩ := Set.mem_iUnion₂.mp h'
        exact (mem_range.mp hn).ne (hx'.1.symm.trans hx.1)
      have union : (⋃ n ∈ range (N+1), miss n n) = miss N N ∪ ⋃ n ∈ range N, miss n n := by
        rw [range_add_one]
        ext x
        simp
      rw [union,addCell _ _ dis,ih,missLaw,sum_range_succ,add_comm]
  have cost (N : ℕ) : (∑ n ∈ range N, μ n * (1-p)^n) ≤ 2*δ := by
    rw [← unionMass,two_mul]
    exact (mono (Set.iUnion_subset (fun n => Set.iUnion_subset (fun _ => cover n)))).trans
      ((sub _ _).trans (add_le_add (accuracy _) (accuracy _)))
  have bounded : missProbability ≤ 2*δ :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨N,rfl⟩; exact cost N)
  refine ⟨bounded,?_⟩
  have partial_le (N : ℕ) : (∑ n ∈ range N, μ n * (1-p)^n) ≤ missProbability :=
    le_csSup ⟨2*δ, by rintro _ ⟨n,rfl⟩; exact cost n⟩ (Set.mem_range_self N)
  intro E upper
  have lp : 0 < 1-p := by linarith
  let d := log (1-p)
  have dn : d ≤ 0 := log_nonpos lp.le (by linarith)
  let a := Real.exp (E*d)
  have ap : 0 < a := Real.exp_pos _
  -- The supporting line at E is summed on every finite stopping class.
  have line (n : ℕ) :
      a * ((1-E*d)*μ n + d*(μ n*n)) ≤ μ n * (1-p)^n := by
    have e : (1-p)^n = a * Real.exp ((n:ℝ)*d - E*d) := by
      unfold a
      rw [← Real.exp_add,add_sub_cancel,Real.exp_nat_mul]
      exact (congrArg (fun x => x^n) (Real.exp_log lp)).symm
    rw [e]
    calc
      _ = μ n * (a * (((n:ℝ)*d - E*d) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ap.le) (μpos _)
  have low (N : ℕ) :
      a * ((1-E*d)*(∑ n ∈ range N, μ n) + d*E) ≤ missProbability := by
    have summed := (sum_le_sum (s := range N) (fun n _ => line n)).trans (partial_le N)
    rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at summed
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonpos_left (upper N) dn)) ap.le) summed
  have limit := (((total.const_mul (1-E*d)).add_const (d*E)).const_mul a)
  have le : a ≤ missProbability := by
    have h := le_of_tendsto limit (Eventually.of_forall low)
    rwa [show (1-E*d)*1+d*E = 1 by ring,mul_one] at h
  rw [Real.rpow_def_of_pos lp, mul_comm]
  exact le

/-- Set the discovery probability to 3ε/H and pass to the extended expectation. -/
theorem result {Z : Type} (H ε δ : ℝ) (hH : 0 < H) (he : 0 < ε) (he' : ε ≤ H/6)
    (hd : 0 < δ) (_hd' : δ < 1/2)
    (P : Set (Z × (ℕ → Bool)) → ℝ)
    (empty : P ∅ = 0) (mono : Monotone P)
    (sub : ∀ A B, P (A ∪ B) ≤ P A + P B)
    (τ : Z → ℕ) (r : Z → ℝ)
    (test : Bool → Z → List Bool → Bool)
    (out : Bool → Z → List Bool → ℝ)
    (same : ∀ j a t, t ≤ τ a → test j a (List.replicate t false) = decide (t = τ a))
    (deploy : ∀ j a, out j a (List.replicate (τ a) false) = r a) :
    let p := 3*ε/H
    let hist := fun (x : Z × (ℕ → Bool)) (t : ℕ) => List.ofFn (fun i : Fin t => x.2 i.val)
    let gap := fun (j : Bool) a => H*p*(if j then a else 1-a)
    let miss := fun n t => {x : Z × (ℕ → Bool) | τ x.1 = n ∧ ∀ s < t, x.2 s = false}
    let bad := fun j => {x : Z × (ℕ → Bool) | ∃ t,
      test j x.1 (hist x t) = true ∧ (∀ s < t, test j x.1 (hist x s) ≠ true) ∧
      ε < gap j (out j x.1 (hist x t))}
    let μ := fun n => P {x | τ x.1 = n}
    let partialMean := fun N => ∑ n ∈ range N, μ n * n
    let bound := H/(6*ε) * log (1/(2*δ))
    (∀ n B, Disjoint (miss n n) B → P (miss n n ∪ B) = P (miss n n) + P B) →
    (∀ n t, P (miss n (t+1)) = P (miss n t) * (1-p)) →
    Tendsto (fun N => ∑ n ∈ range N, μ n) atTop (𝓝 1) →
    (∀ j, P (bad j) ≤ δ) →
    (bound : EReal) ≤ ⨆ N, (partialMean N : EReal) := by
  intro p hist gap miss bad μ partialMean bound addCell hstep total accuracy
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1/2 := (div_le_iff₀ hH).mpr (by linarith)
  have pay : H*p = 3*ε := by unfold p; field_simp
  have missing := two_errors H ε δ p hp (by linarith) (by linarith)
    P empty mono sub τ r test out same deploy addCell hstep total accuracy
  have sufficient (E : ℝ) (upper : ∀ N, partialMean N ≤ E) : bound ≤ E := by
    have ep : 0 ≤ E := by simpa [partialMean] using upper 0
    have lp : 0 < 1-p := by linarith
    let d := log (1-p)
    let a := Real.exp (E*d)
    have ap : 0 < a := Real.exp_pos _
    have le : a ≤ 2*δ := by
      have b := (missing.2 E upper).trans missing.1
      rw [Real.rpow_def_of_pos lp,mul_comm] at b
      exact b
    have info : log (1/(2*δ)) ≤ E * (-d) := by
      rw [one_div,log_inv,mul_neg,neg_le_neg_iff]
      have h := Real.log_le_log ap le
      rwa [show log a = E*d from Real.log_exp _] at h
    have rate : -d ≤ 2*p := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr lp)
      rw [log_inv] at h
      apply h.trans
      rw [sub_le_iff_le_add, ← one_div,div_le_iff₀ lp]
      nlinarith
    unfold bound
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ ≤ H*(E*(2*p)) := mul_le_mul_of_nonneg_left
        (info.trans (mul_le_mul_of_nonneg_left rate ep)) hH.le
      _ = 2*E*(H*p) := by ring
      _ = _ := by rw [pay]; ring
  have upperBound (v : EReal) (hv : ∀ N, (partialMean N : EReal) ≤ v) : (bound : EReal) ≤ v := by
    cases v using EReal.rec with
    | bot => exact False.elim ((EReal.bot_lt_coe _).not_ge (hv 0))
    | top => exact le_top
    | coe x => exact EReal.coe_le_coe (sufficient x (fun N => EReal.coe_le_coe_iff.mp (hv N)))
  exact upperBound _ (fun N => le_iSup (fun n => (partialMean n : EReal)) N)

end AdaptiveFTRL.Foundations.RareMenu
