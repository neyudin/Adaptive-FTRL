import Mathlib

namespace AdaptiveFTRL.Foundations.Selfplay
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset

/- Equation (3) on the same active-depth coordinates as the regret proof.
   Z indexes leaves of the game. A missing terminal coordinate means unit
   realization mass, allowing a player with no active depths. Averages
   preserve this unit mass even though it is constant rather than linear.

   The coefficient identities require only that unilateral loss differences
   equal the expected changes in total reward. In particular, omitted
   losses that are independent of the comparator cancel. -/
theorem result : ∀ {E Z : Type} [Fintype E] [Fintype Z] (T _H : ℕ) (_ht : 0 < T)
    (K : Fin 2 → ℕ)
    (Q : (i : Fin 2) → Set (Fin (K i) × E → ℝ))
    (_cv : ∀ i, Convex ℝ (Q i)) (_cp : ∀ i, IsCompact (Q i))
    (ix : (i : Fin 2) → Z → Option (Fin (K i) × E)) (chance reward : Z → ℝ)
    (_law : ∀ u ∈ Q 0, ∀ v ∈ Q 1, ∑ z, chance z * (ix 0 z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) v = 1)
    (q ℓ : (i : Fin 2) → ℕ → Fin (K i) × E → ℝ)
    (_feas : ∀ i t, t < T → q i t ∈ Q i),
    let J := fun (u : Fin (K 0) × E → ℝ) (v : Fin (K 1) × E → ℝ) =>
      ∑ z, chance z * (ix 0 z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) v * reward z
    let loss := fun i t (u : Fin (K i) × E → ℝ) => ∑ h, ∑ e, u (h,e) * ℓ i t (h,e)
    let avg := fun i => ∑ t : Fin T, (T:ℝ)⁻¹ • q i t.val
    let gap := sSup ((fun w => J w (avg 1)) '' Q 0) - sInf (J (avg 0) '' Q 1)
    let R := fun i (u : Fin (K i) × E → ℝ) =>
      ∑ t ∈ range T, ∑ h, ∑ e, (q i t (h,e) - u (h,e))*ℓ i t (h,e)
    (∀ t < T, ∀ u ∈ Q 0, loss 0 t (q 0 t) - loss 0 t u = J u (q 1 t) - J (q 0 t) (q 1 t)) →
    (∀ t < T, ∀ v ∈ Q 1, loss 1 t (q 1 t) - loss 1 t v = J (q 0 t) (q 1 t) - J (q 0 t) v) →
    (∀ i, avg i ∈ Q i) ∧ (∃ u : (i : Fin 2) → ↥(Q i),
      (∀ i, IsGreatest ((R i) '' Q i) (R i (u i))) ∧
      (T:ℝ) * gap = ∑ i, R i (u i)) := by
  intro E Z _ _ T _H ht K Q cv cp ix chance reward _law q ℓ feas J loss avg gap R lx ly
  have pos : 0 < (T : ℝ) := by exact_mod_cast ht
  have norm : (∑ _t : Fin T, (T:ℝ)⁻¹) = 1 := by simp [pos.ne']
  have av (i) : avg i ∈ Q i :=
    (cv i).sum_mem (fun _ _ => by positivity) norm (fun t _ => feas i _ t.isLt)
  have readout (i) (z) :
      Continuous (fun p : Fin (K i) × E → ℝ => (ix i z).elim (1:ℝ) p) := by
    cases ix i z with
    | none => exact continuous_const
    | some e => exact continuous_apply e
  have cx : Continuous (fun w => J w (avg 1)) := by
    refine continuous_finsetSum _ fun z _ => ?_
    exact ((continuous_const.mul (readout 0 z)).mul continuous_const).mul continuous_const
  have cy : Continuous (J (avg 0)) := by
    refine continuous_finsetSum _ fun z _ => ?_
    exact (continuous_const.mul (readout 1 z)).mul continuous_const
  obtain ⟨u,hu,mx⟩ := (cp 0).exists_isMaxOn ⟨_,av 0⟩ cx.continuousOn
  obtain ⟨v,hv,mn⟩ := (cp 1).exists_isMinOn ⟨_,av 1⟩ cy.continuousOn
  have uj : IsGreatest ((fun w => J w (avg 1)) '' Q 0) (J u (avg 1)) := by
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact mx hw
  have vj : IsLeast (J (avg 0) '' Q 1) (J (avg 0) v) := by
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact mn hw
  have linear (i) (z) :
      (T:ℝ) * (ix i z).elim (1:ℝ) (avg i) =
        ∑ t : Fin T, (ix i z).elim (1:ℝ) (q i t.val) := by
    cases ix i z with
    | none => simp
    | some e =>
      change (T:ℝ) * avg i e = ∑ t : Fin T, q i t.val e
      simp only [avg,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← mul_sum]
      rw [← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
  have xb (w) : (T:ℝ)*J w (avg 1) = ∑ t : Fin T, J w (q 1 t.val) := by
    unfold J
    rw [mul_sum,sum_comm (s := (univ : Finset (Fin T)))]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul,← mul_sum,← linear]
    ring
  have ya (w) : (T:ℝ)*J (avg 0) w = ∑ t : Fin T, J (q 0 t.val) w := by
    unfold J
    rw [mul_sum,sum_comm (s := (univ : Finset (Fin T)))]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul,← sum_mul,← mul_sum,← linear]
    ring
  have rewriteR (i) (p : Fin (K i) × E → ℝ) :
      R i p = ∑ t : Fin T, (loss i t.val (q i t.val) - loss i t.val p) := by
    unfold R
    rw [sum_range]
    simp only [loss,sub_mul,sum_sub_distrib]
  let played := ∑ t : Fin T, J (q 0 t.val) (q 1 t.val)
  have rx (w) (hw : w ∈ Q 0) : R 0 w = T * J w (avg 1) - played := by
    unfold played
    rw [xb,rewriteR,← sum_sub_distrib]
    exact sum_congr rfl (fun t _ => lx _ t.isLt w hw)
  have ry (w) (hw : w ∈ Q 1) : R 1 w = played - T * J (avg 0) w := by
    unfold played
    rw [ya,rewriteR,← sum_sub_distrib]
    exact sum_congr rfl (fun t _ => ly _ t.isLt w hw)
  let best : (i : Fin 2) → ↥(Q i) :=
    Fin.cons ⟨u,hu⟩ (Fin.cons ⟨v,hv⟩ (fun i => Fin.elim0 i))
  refine ⟨av,best,?_,?_⟩
  · intro i
    refine ⟨⟨_,(best i).property,rfl⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    fin_cases i
    · change R 0 p ≤ R 0 u
      rw [rx _ hp,rx _ hu]
      exact sub_le_sub (mul_le_mul_of_nonneg_left (uj.2 ⟨p,hp,rfl⟩) pos.le) le_rfl
    · change R 1 p ≤ R 1 v
      rw [ry _ hp,ry _ hv]
      exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (vj.2 ⟨p,hp,rfl⟩) pos.le)
  · rw [Fin.sum_univ_two]
    change (T:ℝ)*gap = R 0 u + R 1 v
    unfold gap
    rw [uj.csSup_eq,vj.csInf_eq,rx _ hu,ry _ hv]
    ring

end AdaptiveFTRL.Foundations.Selfplay
