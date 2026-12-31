import Mathlib

namespace AdaptiveFTRL.Foundations.Moments
set_option autoImplicit false
set_option maxHeartbeats 4400000
open Finset
open scoped Classical

/- The hypotheses describe a finite two-player experiment. Draw is the
   leaf reached in episode t on the common run ω. The history records
   the past leaves. At every retained depth, the prefix law factors for
   each feasible unilateral plan. A zero-parent menu never needs a ratio.
   The omitted stages can have constant reward or a prefix law that the
   player cannot affect. Thus active depths may differ between players.

   This proves together the range, ordering, mass, record, predictability,
   conditional moment and two unilateral deviation identities for that
   same experiment. The only conditional sampling assumption concerns
   individual leaves of the complete game. -/
theorem result : ∀ {Ω S E Z X : Type} [Fintype Ω] [Fintype S] [Fintype E] [Fintype Z] [Fintype X]
    [DecidableEq E] [DecidableEq X] (w : Ω → ℝ)
    (T H : ℕ) (K : Fin 2 → ℕ)
    (Q : (i : Fin 2) → Set (Fin (K i) × E → ℝ))
    (_box : ∀ i, ∀ x ∈ Q i, ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (ix : (i : Fin 2) → Z → Option (Fin (K i) × E)) (chance : Z → ℝ)
    (_law : ∀ u ∈ Q 0, ∀ v ∈ Q 1,
      ∑ z, chance z * (ix 0 z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) v = 1)
    (hist : ℕ → Ω → S) (draw : Ω → ℕ → Z)
    (q : (i : Fin 2) → Ω → ℕ → Fin (K i) × E → ℝ)
    (_feas : ∀ i ω t, t ≤ T → q i ω t ∈ Q i)
    (path : Fin H → Z → X) (pay : Fin H → X → ℝ)
    (_bounded : ∀ j x, 0 ≤ pay j x ∧ pay j x ≤ 1)
    (active : ∀ i, Fin (K i) ↪ Fin H)
    (coord : ∀ i, Fin (K i) → X → E)
    (reach : ∀ i, Ω → ℕ → Fin (K i) → X → ℝ)
    (_nn : ∀ i ω t, t < T → ∀ h x, 0 ≤ reach i ω t h x)
    (_witness : ∀ i h x, ∃ u ∈ Q i, u (h,coord i h x) = 1)
    (_record : ∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ r < t, hist r ω = hist r η ∧
        draw ω r = draw η r)
    (_pred : ∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ i,
        q i ω t = q i η t ∧ reach i ω t = reach i η t),
    let prob := fun i ω t (u : Fin (K i) × E → ℝ) j =>
      if i = 0 then chance j * (ix i j).elim (1:ℝ) u * (ix 1 j).elim (1:ℝ) (q 1 ω t)
      else chance j * (ix 0 j).elim (1:ℝ) (q 0 ω t) * (ix i j).elim (1:ℝ) u
    let reward := fun j => ∑ h, pay h (path h j)
    let cost := fun (i : Fin 2) j x => if i = 0 then 1 - pay j x else pay j x
    let a := fun i ω t h => coord i h (path (active i h) (draw ω t))
    let z := fun i ω t h => cost i (active i h) (path (active i h) (draw ω t))
    let v := fun (k : Bool) i ω t (b : Fin (K i) × E) =>
      if k then (∑ x with coord i b.1 x = b.2, reach i ω t b.1 x)
      else ∑ x with coord i b.1 x = b.2, reach i ω t b.1 x * cost i (active i b.1) x
    let J := fun (u : Fin (K 0) × E → ℝ) (y : Fin (K 1) × E → ℝ) =>
      ∑ j, chance j * (ix 0 j).elim (1:ℝ) u * (ix 1 j).elim (1:ℝ) y * reward j
    let loss := fun i ω t (u : Fin (K i) × E → ℝ) => ∑ h, ∑ e, u (h,e) * v false i ω t (h,e)
    (∀ i ω t, t < T → ∀ u ∈ Q i, ∀ h x,
      (∑ j with path (active i h) j = x, prob i ω t u j) = u (h, coord i h x) * reach i ω t h x) →
    (∀ i ω t, t < T → ∀ j, (∀ h, active i h ≠ j) →
      (∃ c, ∀ x, pay j x = c) ∨ (∀ u ∈ Q i, ∀ x,
        (∑ l with path j l = x, prob i ω t u l) =
        ∑ l with path j l = x, prob i ω t (q i ω t) l)) →
    (∀ t < T, ∀ σ j,
      (∑ ω with hist t ω = σ, w ω * (if draw ω t = j then (1:ℝ) else 0)) =
      ∑ ω with hist t ω = σ, w ω * (prob 0 ω t (q 0 ω t) j)) →
    (∀ i ω t, t < T → ∀ h, 0 ≤ z i ω t h ∧ z i ω t h ≤ 1) ∧
    (∀ i ω t, t < T → ∀ e,
      0 ≤ v false i ω t e ∧ v false i ω t e ≤ v true i ω t e ∧ v true i ω t e ≤ 1) ∧
    (∀ i ω t, t < T → ∀ x ∈ Q i, ∀ h, ∑ e, x (h,e)*v true i ω t (h,e) = 1) ∧
    (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ r < t, hist r ω = hist r η ∧
        ∀ i, ∀ h, a i ω r h = a i η r h ∧ z i ω r h = z i η r h) ∧
    (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ i k e,
        q i ω t e = q i η t e ∧ v k i ω t e = v k i η t e) ∧
    (∀ i k h e t, t < T → ∀ σ,
        ∑ ω with hist t ω = σ, w ω * (if a i ω t h = e then (if k then (1:ℝ) else z i ω t h) else 0) =
        ∑ ω with hist t ω = σ, w ω * (q i ω t (h,e) * v k i ω t (h,e))) ∧
    (∀ ω t, t < T → ∀ u ∈ Q 0, loss 0 ω t (q 0 ω t) - loss 0 ω t u =
      J u (q 1 ω t) - J (q 0 ω t) (q 1 ω t)) ∧
    (∀ ω t, t < T → ∀ u ∈ Q 1, loss 1 ω t (q 1 ω t) - loss 1 ω t u =
      J (q 0 ω t) (q 1 ω t) - J (q 0 ω t) u) := by
  have deviation : ∀ {E Z X : Type} [Fintype E] [Fintype Z] [Fintype X] [DecidableEq E] [DecidableEq X]
      (T H : ℕ) (K : Fin 2 → ℕ)
      (Q : (i : Fin 2) → Set (Fin (K i) × E → ℝ))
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
      (∀ i t, t < T → ∀ u ∈ Q i, ∀ h x,
        (∑ z with path (active i h) z = x, prob i t u z) = u (h, coord i h x) * r i t h x) →
      (∀ i t, t < T → ∀ j, (∀ h, active i h ≠ j) →
        (∃ c, ∀ x, pay j x = c) ∨ (∀ u ∈ Q i, ∀ x,
          (∑ z with path j z = x, prob i t u z) =
          ∑ z with path j z = x, prob i t (q i t) z)) →
      (∀ t < T, ∀ u ∈ Q 0, loss 0 t (q 0 t) - loss 0 t u = J u (q 1 t) - J (q 0 t) (q 1 t)) ∧
      (∀ t < T, ∀ v ∈ Q 1, loss 1 t (q 1 t) - loss 1 t v = J (q 0 t) (q 1 t) - J (q 0 t) v) := by
    intro E Z X _ _ _ _ _ T H K Q ix chance law q feas path pay active coord r
      prob reward J cost ℓ loss reach skipLaw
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
    constructor
    · intro t ht u hu
      rw [allStages 0 t ht u hu, row t ht _ (feas 0 _ ht), row t ht u hu]
      ring
    · intro t ht v hv
      rw [allStages 1 t ht v hv,col,col]
  intro Ω S E Z X _ _ _ _ _ _ _ w T H K Q box ix chance law hist draw q feas path pay bounded
    active coord reach nn witness record pred prob reward cost a z v J loss pref skipLaw cell
  have bounds (i j x) : 0 ≤ cost i j x ∧ cost i j x ≤ 1 := by
    unfold cost
    split
    · constructor <;> linarith [(bounded j x).1,(bounded j x).2]
    · exact bounded j x
  have total (i ω t) (ht : t < T) (u) (hu : u ∈ Q i) : ∑ j, prob i ω t u j = 1 := by
    fin_cases i
    · exact law u hu _ (feas 1 ω _ ht.le)
    · exact law _ (feas 0 ω _ ht.le) u hu
  have vp (i ω t) (ht : t < T) (h e) : 0 ≤ v true i ω t (h,e) :=
    sum_nonneg fun x _ => nn i ω t ht h x
  have mass (i ω t) (ht : t < T) (u) (hu : u ∈ Q i) (h) :
      ∑ e, u (h,e) * v true i ω t (h,e) = 1 := by
    calc
      _ = ∑ x, u (h,coord i h x) * reach i ω t h x := by
        rw [← sum_fiberwise univ (coord i h) (fun x => u (h,coord i h x) * reach i ω t h x)]
        refine sum_congr rfl fun e _ => ?_
        change u (h,e) * (∑ x with coord i h x = e, reach i ω t h x) = _
        rw [mul_sum]
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.mp hx).2]
      _ = ∑ j, prob i ω t u j := by
        simp_rw [← pref i ω t ht u hu h]
        exact sum_fiberwise univ (path (active i h)) (prob i ω t u)
      _ = 1 := total i ω t ht u hu
  have cellWeighted (t) (ht : t < T) (σ) (f : Z → ℝ) :
      (∑ ω with hist t ω = σ, w ω * f (draw ω t)) =
      ∑ ω with hist t ω = σ, w ω * ∑ j, prob 0 ω t (q 0 ω t) j * f j := by
    have expand (ω) : f (draw ω t) =
        ∑ j, (if draw ω t = j then (1:ℝ) else 0) * f j := by simp
    simp_rw [expand, mul_sum]
    rw [sum_comm, sum_comm (s := univ.filter fun ω => hist t ω = σ)
      (f := fun ω j => w ω * (prob 0 ω t (q 0 ω t) j * f j))]
    apply sum_congr rfl
    intro j _
    simp only [← mul_assoc, ← sum_mul,cell t ht σ j]
  have played (i ω t j) : prob 0 ω t (q 0 ω t) j = prob i ω t (q i ω t) j := by
    fin_cases i <;> rfl
  have both (i : Fin 2) (k : Bool) h e t (ht : t < T) (ω) :
      let F := fun x => if coord i h x = e then (if k then (1:ℝ) else cost i (active i h) x) else 0
      (∑ j, prob 0 ω t (q 0 ω t) j * F (path (active i h) j)) =
        q i ω t (h,e) * v k i ω t (h,e) := by
    intro F
    simp_rw [played i ω t]
    rw [← sum_fiberwise univ (path (active i h))]
    calc
      _ = ∑ x, q i ω t (h,coord i h x) * reach i ω t h x * F x := by
        apply sum_congr rfl
        intro x _
        rw [← pref i ω t ht _ (feas i ω t ht.le) h x,sum_mul]
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]
      _ = _ := by
        have vk : v k i ω t (h,e) = ∑ x with coord i h x = e,
            reach i ω t h x * (if k then (1:ℝ) else cost i (active i h) x) := by
          cases k <;> simp [v]
        rw [vk,mul_sum,sum_filter]
        apply sum_congr rfl
        intro x _
        by_cases hit : coord i h x = e
        · simp [F,hit,mul_assoc]
        · simp [F,hit]
  have pair (ω) := deviation T H K Q ix chance law (fun i => q i ω)
    (fun i t lt => feas i ω t lt.le) path pay active coord (fun i => reach i ω)
    (fun i t ht => pref i ω t ht) (fun i t ht => skipLaw i ω t ht)
  refine ⟨fun i ω t _ h => bounds i _ _,?_,mass,?_,?_,?_,fun ω => (pair ω).1,fun ω => (pair ω).2⟩
  · intro i ω t ht e
    rcases e with ⟨h,e⟩
    refine ⟨?_,?_,?_⟩
    · exact sum_nonneg fun x _ =>
        mul_nonneg (nn i ω t ht h x) (bounds i (active i h) x).1
    · exact sum_le_sum fun x _ =>
        mul_le_of_le_one_right (nn i ω t ht h x) (bounds i (active i h) x).2
    · by_cases used : ∃ x, coord i h x = e
      · obtain ⟨x,rfl⟩ := used
        obtain ⟨u,hu,one⟩ := witness i h x
        have le := single_le_sum (f := fun b => u (h,b) * v true i ω t (h,b))
          (fun b _ => mul_nonneg (box i u hu _).1 (vp i ω t ht h b)) (mem_univ (coord i h x))
        rwa [mass i ω t ht u hu h,one,one_mul] at le
      · push Not at used
        simp [v, used]
  · intro t ht ω η eq r hr
    obtain ⟨prev,leaf⟩ := record t ht ω η eq r hr
    exact ⟨prev,fun i h => by simp [a,z,leaf]⟩
  · intro t ht ω η eq i k e
    obtain ⟨plan,other⟩ := pred t ht ω η eq i
    exact ⟨congrFun plan e,by simp [v,other]⟩
  · intro i k h e t ht σ
    let F := fun x => if coord i h x = e then (if k then (1:ℝ) else cost i (active i h) x) else 0
    exact (cellWeighted t ht σ (fun j => F (path (active i h) j))).trans
      (sum_congr rfl (fun ω _ => congrArg (w ω * ·) (both i k h e t ht ω)))

end AdaptiveFTRL.Foundations.Moments
