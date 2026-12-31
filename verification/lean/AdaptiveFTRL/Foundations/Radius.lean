import Mathlib

namespace AdaptiveFTRL.Foundations.Radius
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Finset

/- Theorem 24 in its finite path representation. Depths start at zero.
   P k is the set of action tapes along a path with menu sizes k j + 1.
   For an arbitrary pair of pure deviations, Ω encodes chance outcomes.
   The path of prescribed moves and menu sizes may depend on the outcome.
   A first departure has a distinct coordinate at every later depth,
   expressed by the injections in admissible. f and g are the expected
   rewards when only X, respectively only Y, plays uniformly, conditional
   on that player's tape along the path. Conditional rewards off the path
   are arbitrary in [0,1]. Coincidence through h fixes the reward.

   For the lower bound a tape is a hidden sequence. Until the first
   departure the full menus are shown, thereafter actions are forced.
   A finite random recommendation is a mixture of pure paths along
   full menus fixed before either hidden sequence is known. The adversary
   chooses a single pair of hidden sequences for the whole mixture.
   The displayed payoff difference uses the two deviations that follow
   the hidden sequences. It is a lower bound on the best-response gap.
   This statement uses finite tapes directly. The translation from a
   general extensive-form game to this representation lies outside it. -/
theorem result (H X Y : ℕ) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    let B := fun k : Fin H → ℕ => ∑ j, (H-j.val)*k j
    let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
    let p := fun (k : Fin H → ℕ) (h : Fin H) =>
      ∏ j : Fin H, if j ≤ h then 1 / ((k j : ℝ)+1) else 1
    let R := fun k l => ∑ h : Fin H, (1 - min (p k h) (p l h))
    let same := fun (k : Fin H → ℕ) (x y : P k) (h : Fin H) =>
      ∀ j ≤ h, x j = y j
    let A := fun (k : Fin H → ℕ) (f : P k → ℝ) =>
      (∑ x, f x) / Fintype.card (P k)
    let N := fun (k : Fin H → ℕ) (h : Fin H) =>
      Option ((j : Fin H) × Fin (if j ≤ h then k j else 0))
    let admissible := fun (k : Fin H → ℕ) (E : ℕ) =>
      ∃ a : Fin H → ℕ, (∑ h, a h) ≤ H + E ∧
        ∀ h, ∃ f : N k h → Fin (a h), Function.Injective f
    ∃ k l, B k ≤ X ∧ B l ≤ Y ∧
     (∀ u v, B u ≤ X → B v ≤ Y → R u v ≤ R k l) ∧
     (∑ h, Fintype.card (N k h)) ≤ H + X ∧
     (∑ h, Fintype.card (N l h)) ≤ H + Y ∧
     (∀ (u v : Ω → Fin H → ℕ) (x : ∀ i, P (u i)) (y : ∀ i, P (v i))
        (f : ∀ i, P (u i) → Fin H → ℝ) (g : ∀ i, P (v i) → Fin H → ℝ),
        (∀ i, admissible (u i) X) → (∀ i, admissible (v i) Y) →
        (∀ i a h, f i a h ∈ Set.Icc (0:ℝ) 1) →
        (∀ i b h, g i b h ∈ Set.Icc (0:ℝ) 1) →
        (∀ i a b h, same (u i) (x i) a h → same (v i) (y i) b h → f i a h = g i b h) →
        (∑ i, w i * ∑ h, (A (v i) (fun b => g i b h) - A (u i) (fun a => f i a h))) ≤ R k l) ∧
     (let payoff := fun (s : P k) (t : P l) (a : P k) (b : P l) (h : Fin H) =>
        if p k h ≤ p l h then (if same k a s h then (1:ℝ) else 0)
        else (if same l b t h then (0:ℝ) else 1)
      ∀ (x : Ω → P k) (y : Ω → P l), ∃ (s : P k) (t : P l),
        R k l ≤ ∑ i, w i * ∑ h, (payoff s t s (y i) h - payoff s t (x i) t h)) := by
  classical
  intro B P p R same A N admissible
  have count (k : Fin H → ℕ) : (∑ h, Fintype.card (N k h)) = H + B k := by
    simp only [N, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin, sum_add_distrib,
      sum_const, card_univ, smul_eq_mul, mul_one]
    rw [add_comm, sum_comm]
    unfold B
    congr 1
    apply sum_congr rfl
    intro j _
    rw [← sum_filter]
    have eq : univ.filter (fun h : Fin H => j ≤ h) = Ici j := by ext; simp
    rw [eq, sum_const, Fin.card_Ici, smul_eq_mul]
  have cost (k : Fin H → ℕ) (E : ℕ) (ha : admissible k E) : B k ≤ E := by
    obtain ⟨a, ha, hi⟩ := ha
    suffices H + B k ≤ H + E by omega
    rw [← count k]
    apply le_trans _ ha
    apply sum_le_sum
    intro h _
    obtain ⟨f, hf⟩ := hi h
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  let allowed (E : ℕ) : Finset (Fin H → ℕ) :=
    (Fintype.piFinset (fun _ => range (E+1))).filter fun k => B k ≤ E
  have spec (k : Fin H → ℕ) (E : ℕ) : k ∈ allowed E ↔ B k ≤ E := by
    simp only [allowed, mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    intro j
    have e : (H-j.val)*k j ≤ B k := single_le_sum (f := fun z => (H-z.val)*k z)
      (fun z _ => Nat.zero_le _) (mem_univ j)
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left (k j) (Nat.sub_pos_of_lt j.isLt)).trans (e.trans h))
  have ne (E : ℕ) : (allowed E).Nonempty :=
    ⟨fun _ => 0,(spec _ _).mpr (by simp [B])⟩
  obtain ⟨⟨k,l⟩, hkl, best⟩ := exists_max_image ((allowed X) ×ˢ (allowed Y))
    (fun z => R z.1 z.2) ((ne X).product (ne Y))
  have hk := (spec k X).mp (mem_product.mp hkl).1
  have hl := (spec l Y).mp (mem_product.mp hkl).2
  have maxR (u v : Fin H → ℕ) (hu : B u ≤ X) (hv : B v ≤ Y) : R u v ≤ R k l :=
    best (u,v) (mem_product.mpr ⟨(spec _ _).mpr hu,(spec _ _).mpr hv⟩)
  have size (u : Fin H → ℕ) : 0 < (Fintype.card (P u) : ℝ) := by
    have : Nonempty (P u) := ⟨fun _ => 0⟩
    exact_mod_cast Fintype.card_pos
  let hit (u : Fin H → ℕ) (x a : P u) (h : Fin H) : ℝ :=
    if same u x a h then 1 else 0
  have mass (u : Fin H → ℕ) (x : P u) (h : Fin H) :
      A u (fun a => hit u x a h) = p u h := by
    let ch (j : Fin H) (a : Fin (u j+1)) : ℝ := if j ≤ h → x j = a then 1 else 0
    have obs (a : P u) : hit u x a h = ∏ j, ch j (a j) := by
      simp [hit, same, ch, prod_ite_zero]
    have sumCh (j : Fin H) : (∑ a, ch j a) / (Fintype.card (Fin (u j+1)) : ℝ) =
        if j ≤ h then 1 / ((u j : ℝ) + 1) else 1 := by
      by_cases hj : j ≤ h
      · simp [ch,hj]
      · simp [ch,hj]; positivity
    unfold A
    simp_rw [obs]
    change (∑ a : ((j : Fin H) → Fin (u j+1)), ∏ j, ch j (a j)) /
      (Fintype.card ((j : Fin H) → Fin (u j+1)) : ℝ) = _
    rw [← Fintype.prod_sum ch, Fintype.card_pi, Nat.cast_prod, ← prod_div_distrib]
    exact prod_congr rfl (fun j _ => sumCh j)
  have avg_const (u : Fin H → ℕ) (c : ℝ) : A u (fun _ => c) = c := by
    unfold A
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (size u).ne']
  have avg_sub (u : Fin H → ℕ) (c : ℝ) (f : P u → ℝ) :
      A u (fun a => c - f a) = c - A u f := by
    unfold A
    rw [sum_sub_distrib,sub_div,show (∑ _a : P u, c) / (Fintype.card (P u) : ℝ) = c from avg_const u c]
  have reflP (u : Fin H → ℕ) (a : P u) (h : Fin H) : same u a a h := fun _ _ => rfl
  refine ⟨k,l,hk,hl,maxR,by rw [count]; omega,by rw [count]; omega,?_,?_⟩
  · intro u v x y f g hu hv hf hg hc
    have low (a : Fin H → ℕ) (z : P a) (h : Fin H) (F : P a → ℝ) (r : ℝ)
        (hn : ∀ i, 0 ≤ F i) (he : ∀ i, same a z i h → F i = r) :
        p a h * r ≤ A a F := by
      rw [← mass a z h]
      unfold A
      rw [div_mul_eq_mul_div, sum_mul]
      apply div_le_div_of_nonneg_right _ (size a).le
      apply sum_le_sum
      intro i _
      by_cases hhit : same a z i h
      · simp [hit,hhit,he i hhit]
      · simp [hit,hhit,hn]
    apply le_trans _ (show (∑ i, w i * R k l) ≤ R k l by rw [← sum_mul,hs,one_mul])
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    apply le_trans _ (maxR (u i) (v i) (cost _ _ (hu i)) (cost _ _ (hv i)))
    unfold R
    apply sum_le_sum
    intro h _
    let r := f i (x i) h
    have hr : r ∈ Set.Icc (0:ℝ) 1 := hf i (x i) h
    have hf' := low (u i) (x i) h (fun a => f i a h) r
      (fun a => (hf i a h).1) (fun a ha =>
       (hc i a (y i) h ha (reflP _ _ _)).trans
        (hc i (x i) (y i) h (reflP _ _ _) (reflP _ _ _)).symm)
    have hg' := low (v i) (y i) h (fun b => 1 - g i b h) (1-r)
      (fun b => sub_nonneg.mpr (hg i b h).2) (fun b hb => by
        rw [← hc i (x i) b h (reflP _ _ _) hb])
    rw [avg_sub (v i) 1 (fun b => g i b h)] at hg'
    have r₁ := mul_le_mul_of_nonneg_right (min_le_left (p (u i) h) (p (v i) h)) hr.1
    have r₂ := mul_le_mul_of_nonneg_right (min_le_right (p (u i) h) (p (v i) h)) (sub_nonneg.mpr hr.2)
    linarith only [r₁,r₂,hf',hg']
  · intro payoff x y
    have ex (u : Fin H → ℕ) (f : P u → ℝ) (c : ℝ) (le : c ≤ A u f) :
        ∃ z, c ≤ f z := by
      let _ : Nonempty (P u) := ⟨fun _ => 0⟩
      have hh := (le_div_iff₀ (size u)).mp le
      have hl' : (∑ _z : P u, c) ≤ ∑ z, f z := by
        rwa [sum_const,card_univ,nsmul_eq_mul,mul_comm]
      obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty hl'
      exact ⟨z,hz⟩
    have exch {ι : Type} [Fintype ι] (u : Fin H → ℕ) (F : P u → ι → ℝ) :
        A u (fun z => ∑ i, F z i) = ∑ i, A u (fun z => F z i) := by
      unfold A
      rw [sum_comm, sum_div]
    have scale (u : Fin H → ℕ) (F : P u → ℝ) (c : ℝ) :
        A u (fun z => c * F z) = c * A u F := by
      unfold A
      rw [← mul_sum, mul_div_assoc]
    let d (s : P k) (t : P l) (i : Ω) (h : Fin H) :=
      payoff s t s (y i) h - payoff s t (x i) t h
    have per (i : Ω) (h : Fin H) :
        A k (fun s => A l (fun t => d s t i h)) = 1 - min (p k h) (p l h) := by
      by_cases test : p k h ≤ p l h
      · have val (s : P k) (t : P l) : d s t i h = 1 - hit k (x i) s h := by
          simp [d,payoff,test,hit,reflP]
        simp_rw [val,avg_const]
        rw [avg_sub k 1 (fun s => hit k (x i) s h),mass,min_eq_left test]
      · have val (s : P k) (t : P l) : d s t i h = 1 - hit l (y i) t h := by
          by_cases hhit : same l (y i) t h
          · simp [d,payoff,test,hit,reflP,hhit]
          · simp [d,payoff,test,hit,reflP,hhit]
        simp_rw [val]
        rw [avg_const k (A l (fun t => 1 - hit l (y i) t h)),avg_sub l 1 (fun t => hit l (y i) t h),mass,min_eq_right (le_of_not_ge test)]
    let mix (s : P k) (t : P l) := ∑ i, w i * ∑ h, d s t i h
    have exactR : A k (fun s => A l (mix s)) = R k l := by
      unfold mix
      simp only [exch,scale,per]
      change (∑ i, w i * R k l) = _
      rw [← sum_mul,hs,one_mul]
    obtain ⟨s,hs'⟩ := ex k _ _ exactR.ge
    obtain ⟨t,ht'⟩ := ex l (mix s) _ hs'
    exact ⟨s,t,ht'⟩

end AdaptiveFTRL.Foundations.Radius
