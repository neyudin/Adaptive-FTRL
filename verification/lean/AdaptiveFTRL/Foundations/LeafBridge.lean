import Mathlib

namespace AdaptiveFTRL.Foundations.LeafBridge
set_option autoImplicit false
set_option maxHeartbeats 3800000
open Finset

/- Attribute each stage reward to the prefix ending at that stage.
   For an active depth, the probability of a prefix under a unilateral
   deviation is the prefix's own realization mass times the remaining
   reach r. The coordinate can be a pooled label. The active indices
   can be different for the two players. At each omitted depth either
   the stage reward is constant or the deviator cannot change the
   prefix law. Thus the same proof handles fully forced initial moves,
   terminal-only training and empty sets of active depths.

   A local copy of the Selfplay argument then proves the exact gap
   identity and attainment by the best responses. There is no assumption
   on a total loss, an expected regret or a gap. -/
theorem result : ∀ {E Z X : Type} [Fintype E] [Fintype Z] [Fintype X] [DecidableEq E] [DecidableEq X]
    (T H : ℕ) (_ht : 0 < T) (K : Fin 2 → ℕ)
    (Q : (i : Fin 2) → Set (Fin (K i) × E → ℝ))
    (_cv : ∀ i, Convex ℝ (Q i)) (_cp : ∀ i, IsCompact (Q i))
    (ix : (i : Fin 2) → Z → Option (Fin (K i) × E)) (chance : Z → ℝ)
    (_law : ∀ u ∈ Q 0, ∀ v ∈ Q 1, ∑ z, chance z * (ix 0 z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) v = 1)
    (q : (i : Fin 2) → ℕ → Fin (K i) × E → ℝ)
    (_feas : ∀ i t, t < T → q i t ∈ Q i)
    (path : Fin H → Z → X) (pay : Fin H → X → ℝ)
    (active : ∀ i, Fin (K i) ↪ Fin H)
    (coord : ∀ i, Fin (K i) → X → E)
    (r : ∀ i, ℕ → Fin (K i) → X → ℝ),
    let prob := fun i t (u : Fin (K i) × E → ℝ) z =>
      if i = 0 then chance z * (ix i z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) (q 1 t)
      else chance z * (ix 0 z).elim (1:ℝ) (q 0 t) * (ix i z).elim (1:ℝ) u
    let reward := fun z => ∑ j, pay j (path j z)
    let J := fun (u : Fin (K 0) × E → ℝ) (v : Fin (K 1) × E → ℝ) =>
      ∑ z, chance z * (ix 0 z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) v * reward z
    let cost := fun (i : Fin 2) j x => if i = 0 then 1 - pay j x else pay j x
    let ℓ := fun i t (a : Fin (K i) × E) =>
      ∑ x with coord i a.1 x = a.2, r i t a.1 x * cost i (active i a.1) x
    let loss := fun i t (u : Fin (K i) × E → ℝ) => ∑ h, ∑ e, u (h,e) * ℓ i t (h,e)
    let avg := fun i => ∑ t : Fin T, (T:ℝ)⁻¹ • q i t.val
    let gap := sSup ((fun w => J w (avg 1)) '' Q 0) - sInf (J (avg 0) '' Q 1)
    let R := fun i (u : Fin (K i) × E → ℝ) =>
      ∑ t ∈ range T, ∑ h, ∑ e, (q i t (h,e) - u (h,e))*ℓ i t (h,e)
    (∀ i t, t < T → ∀ u ∈ Q i, ∀ h x,
      (∑ z with path (active i h) z = x, prob i t u z) = u (h, coord i h x) * r i t h x) →
    (∀ i t, t < T → ∀ j, (∀ h, active i h ≠ j) →
      (∃ c, ∀ x, pay j x = c) ∨ (∀ u ∈ Q i, ∀ x,
        (∑ z with path j z = x, prob i t u z) =
        ∑ z with path j z = x, prob i t (q i t) z)) →
    (∀ t < T, ∀ u ∈ Q 0, loss 0 t (q 0 t) - loss 0 t u = J u (q 1 t) - J (q 0 t) (q 1 t)) ∧
    (∀ t < T, ∀ v ∈ Q 1, loss 1 t (q 1 t) - loss 1 t v = J (q 0 t) (q 1 t) - J (q 0 t) v) ∧
    (∀ i, avg i ∈ Q i) ∧ (∃ u : (i : Fin 2) → ↥(Q i),
      (∀ i, IsGreatest ((R i) '' Q i) (R i (u i))) ∧
      (T:ℝ) * gap = ∑ i, R i (u i)) := by
  have selfplay : ∀ {E Z : Type} [Fintype E] [Fintype Z] (T _H : ℕ) (_ht : 0 < T)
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
  intro E Z X _ _ _ _ _ T H ht K Q cv cp ix chance law q feas path pay active coord r
    prob reward J cost ℓ loss avg gap R reach skipLaw
  let stage := fun i t (u : Fin (K i) × E → ℝ) j =>
    ∑ z, prob i t u z * cost i j (path j z)
  have total (i t) (ht : t < T) (u) (hu : u ∈ Q i) : ∑ z, prob i t u z = 1 := by
    fin_cases i
    · exact law u hu _ (feas 1 _ ht)
    · exact law _ (feas 0 _ ht) u hu
  have regroup (i t) (u : Fin (K i) × E → ℝ) (j) :
      stage i t u j =
        ∑ x, (∑ z with path j z = x, prob i t u z) * cost i j x := by
    unfold stage
    rw [← sum_fiberwise univ (path j)]
    apply sum_congr rfl
    intro x _
    rw [sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [(mem_filter.mp hz).2]
  have keep (i t) (ht : t < T) (u) (hu : u ∈ Q i) (h) :
      (∑ e, u (h,e) * ℓ i t (h,e)) = stage i t u (active i h) := by
    rw [regroup]
    simp_rw [reach i t ht u hu]
    rw [← sum_fiberwise univ (coord i h)
      (fun x => u (h,coord i h x) * r i t h x * cost i (active i h) x)]
    refine sum_congr rfl fun e _ => ?_
    unfold ℓ
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2,mul_assoc]
  have drop (i t) (ht : t < T) (u) (hu : u ∈ Q i) j
      (out : ∀ h, active i h ≠ j) :
      stage i t (q i t) j - stage i t u j = 0 := by
    rcases skipLaw i t ht j out with ⟨c,hc⟩|same
    · simp only [stage,cost,hc,← sum_mul,total i t ht u hu,
        total i t ht _ (feas i t ht),sub_self]
    · rw [regroup,regroup i t u]
      simp only [same u hu,sub_self]
  have allStages (i t) (ht : t < T) (u) (hu : u ∈ Q i) :
      loss i t (q i t) - loss i t u =
        (∑ j, stage i t (q i t) j) - ∑ j, stage i t u j := by
    let f := fun j => stage i t (q i t) j - stage i t u j
    have ext : ∑ j ∈ univ.image (active i), f j = ∑ j, f j := by
      refine sum_subset (subset_univ _) ?_
      intro j _ hj
      exact drop i t ht u hu j (fun h eq => hj (mem_image.mpr ⟨h,mem_univ _,eq⟩))
    rw [sum_image (active i).injective.injOn] at ext
    unfold loss
    simp_rw [keep i t ht _ (feas i t ht), keep i t ht u hu]
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact ext
  have row (t) (ht : t < T) (u) (hu : u ∈ Q 0) :
      (∑ j, stage 0 t u j) = (H:ℝ) - J u (q 1 t) := by
    unfold stage
    rw [sum_comm]
    simp only [← mul_sum,cost,if_true,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,mul_sub,total 0 t ht u hu]
    rfl
  have col (t) (v : Fin (K 1) × E → ℝ) :
      (∑ j, stage 1 t v j) = J (q 0 t) v := by
    unfold stage
    rw [sum_comm]
    simp only [← mul_sum,cost,one_ne_zero,if_false]
    rfl
  have lx : ∀ t < T, ∀ u ∈ Q 0, loss 0 t (q 0 t) - loss 0 t u = J u (q 1 t) - J (q 0 t) (q 1 t) := by
    intro t h u hu
    rw [allStages 0 t h u hu, row t h _ (feas 0 _ h), row t h u hu]
    ring
  have ly : ∀ t < T, ∀ v ∈ Q 1, loss 1 t (q 1 t) - loss 1 t v = J (q 0 t) (q 1 t) - J (q 0 t) v := by
    intro t h v hv
    rw [allStages 1 t h v hv,col,col]
  exact ⟨lx,ly,selfplay T H ht K Q cv cp ix chance reward law q ℓ feas lx ly⟩

end AdaptiveFTRL.Foundations.LeafBridge
