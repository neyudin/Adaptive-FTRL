import Mathlib

namespace AdaptiveFTRL.Foundations.CommonPolicy
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9800
open Finset
open scoped Classical

/- A common rule for all chance kernels. Per-kernel policies need only
   agree at observations supported in both runs. The proof chooses one
   pair of plans at each such prefix and uses an arbitrary feasible pair
   elsewhere. The resulting product law coincides pointwise with the
   original law, including histories of probability zero. -/
theorem result {C Z : Type} [Nonempty C] [Fintype Z] [Nonempty Z]
    (T : ℕ) (D : Bool → Type) (U : ∀ i, Set (D i → ℝ))
    (prob : C → (D false → ℝ) → (D true → ℝ) → Z → ℝ)
    (gap : C → (D false → ℝ) → (D true → ℝ) → ℝ)
    (ε δ : ℝ)
    (nn : ∀ c, ∀ x ∈ U false, ∀ y ∈ U true, ∀ z, 0 ≤ prob c x y z)
    (norm : ∀ c, ∀ x ∈ U false, ∀ y ∈ U true, ∑ z, prob c x y z = 1) :
    let Tape := Fin T → Z
    let Past := Fin T → Option Z
    let past := fun (t : ℕ) (x : Tape) (j : Fin T) => if j.val < t then some (x j) else none
    ∀ q : C → ∀ i, ℕ → Past → D i → ℝ,
    (∀ c i t, t < T → ∀ σ, q c i t σ ∈ U i) →
    let wt := fun c (x : Tape) => ∏ t : Fin T,
      prob c (q c false t.val (past t.val x)) (q c true t.val (past t.val x)) (x t)
    let avg := fun c i (x : Tape) => ∑ t : Fin T, (T:ℝ)⁻¹ • q c i t.val (past t.val x)
    (∀ c c' x x', 0 < wt c x → 0 < wt c' x' → ∀ t < T, past t x = past t x' →
      ∀ i, q c i t (past t x) = q c' i t (past t x')) →
    (∀ c i x, 0 < wt c x → avg c i x ∈ U i) →
    (∀ c, (∑ ω : {x : Tape // 0 < wt c x},
      if ε < gap c (avg c false ω.val) (avg c true ω.val) then wt c ω.val else 0) ≤ δ) →
    ∃ (q₀ : ∀ i, ℕ → Past → D i → ℝ) (out : ∀ i, Tape → D i → ℝ),
      (∀ i t, t < T → ∀ σ, q₀ i t σ ∈ U i) ∧
      (∀ i x, out i x ∈ U i) ∧
      ∀ c, let wt₀ := fun x : Tape => ∏ t : Fin T,
        prob c (q₀ false t.val (past t.val x)) (q₀ true t.val (past t.val x)) (x t)
      (∀ x, wt₀ x = wt c x) ∧
      (∀ x, 0 < wt c x → ∀ i, out i x = avg c i x) ∧
      (∑ x : Tape, if ε < gap c (out false x) (out true x) then wt₀ x else 0) ≤ δ := by
  intro Tape Past past q valid wt avg agree avgValid accurate
  have productMass (n : ℕ) (f : Fin n → (Fin n → Z) → Z → ℝ)
      (mass : ∀ j x, ∑ z, f j x z = 1)
      (causal : ∀ j x y, (∀ k < j, x k = y k) → f j x = f j y) :
      ∑ x : Fin n → Z, ∏ j, f j x (x j) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      let v : Z := Classical.choice inferInstance
      let x₀ : Fin (n+1) → Z := fun _ => v
      let add : Z → (Fin n → Z) → Fin (n+1) → Z := fun a x =>
        Fin.cons (α := fun _ => Z) a x
      have tail (a : Z) :
          (∑ x : Fin n → Z, ∏ j : Fin n, f j.succ (add a x) (x j)) = 1 := by
        apply ih (fun j x => f j.succ (add a x)) (fun j x => mass _ _)
        intro j x y h
        apply causal
        intro k
        cases k using Fin.cases with
        | zero => intro _; rfl
        | succ k =>
          intro hk
          simpa only [add,Fin.cons_succ] using h k (Fin.succ_lt_succ_iff.mp hk)
      let e : (Z × (Fin n → Z)) ≃ (Fin (n+1) → Z) :=
        Fin.consEquiv (fun _ => Z)
      rw [← e.sum_comp, Fintype.sum_prod_type, ← mass 0 x₀]
      apply sum_congr rfl
      intro a _
      calc
        _ = ∑ x : Fin n → Z, f 0 x₀ a *
            ∏ j : Fin n, f j.succ (add a x) (x j) := by
          apply sum_congr rfl
          intro x _
          change (∏ j, f j (add a x) (add a x j)) = _
          rw [Fin.prod_univ_succ,causal 0 (add a x) x₀
            (fun k hk => False.elim (not_lt_of_ge (Fin.zero_le k) hk))]
          simp only [add,Fin.cons_zero,Fin.cons_succ]
        _ = _ := by rw [← mul_sum,tail,mul_one]
  let run := fun (c : C) (p : ∀ i, ℕ → Past → D i → ℝ) (x : Tape) =>
    ∏ t : Fin T, prob c (p false t.val (past t.val x)) (p true t.val (past t.val x)) (x t)
  have law (c : C) (p : ∀ i, ℕ → Past → D i → ℝ)
      (good : ∀ i t, t < T → ∀ σ, p i t σ ∈ U i) :
      (∀ x, 0 ≤ run c p x) ∧ ∑ x, run c p x = 1 := by
    constructor
    · intro x
      exact prod_nonneg (fun t _ => nn c _ (good false _ t.isLt _) _ (good true _ t.isLt _) _)
    · refine productMass T (fun t x =>
        prob c (p false t.val (past t.val x)) (p true t.val (past t.val x))) ?_ ?_
      · intro t x
        exact norm c _ (good false _ t.isLt _) _ (good true _ t.isLt _)
      · intro t x y h
        have eq : past t.val x = past t.val y := by
          funext j
          by_cases hj : j.val < t.val
          · simp only [past,hj,if_true,h j hj]
          · simp [past,hj]
        rw [eq]
  have baseLaw (c) : (∀ x, 0 ≤ wt c x) ∧ ∑ x, wt c x = 1 := law c (q c) (valid c)
  let c₀ : C := Classical.choice inferInstance
  have pos : ∃ x, 0 < wt c₀ x := by
    by_contra! h
    have le : ∑ x, wt c₀ x ≤ 0 := sum_nonpos (fun x _ => h x)
    exact not_le.mpr zero_lt_one ((baseLaw c₀).2 ▸ le)
  obtain ⟨x₀,h₀⟩ := pos
  let fallback := fun i => avg c₀ i x₀
  have choices (t : ℕ) (σ : Past) : ∃ p : ∀ i, D i → ℝ,
      (∀ i, p i ∈ U i) ∧
      ∀ c x, 0 < wt c x → t < T → past t x = σ → ∀ i, p i = q c i t σ := by
    by_cases h : ∃ c x, 0 < wt c x ∧ t < T ∧ past t x = σ
    · obtain ⟨c,x,hx,ht,rfl⟩ := h
      refine ⟨fun i => q c i t (past t x), fun i => valid c i t ht _,?_⟩
      intro d y hy _ hist i
      exact (agree c d x y hx hy t ht hist.symm i).trans (congrArg (q d i t) hist)
    · refine ⟨fallback, fun i => avgValid c₀ i x₀ h₀,?_⟩
      intro d y hy ht hist
      exact False.elim (h ⟨d,y,hy,ht,hist⟩)
  choose p hp matchp using choices
  let q₀ := fun i t σ => p t σ i
  have feasible : ∀ i t, t < T → ∀ σ, q₀ i t σ ∈ U i := fun i t _ σ => hp t σ i
  let out := fun i (x : Tape) => if ∃ c, 0 < wt c x
    then ∑ t : Fin T, (T:ℝ)⁻¹ • q₀ i t.val (past t.val x) else fallback i
  have avgEq (c x) (hx : 0 < wt c x) (i) : out i x = avg c i x := by
    unfold out avg
    rw [if_pos (show ∃ d, 0 < wt d x from ⟨c,hx⟩)]
    apply sum_congr rfl
    intro t _
    exact congrArg ((T:ℝ)⁻¹ • ·) (matchp _ _ c x hx t.isLt rfl i)
  refine ⟨q₀,out,feasible,?_,?_⟩
  · intro i x
    by_cases h : ∃ c, 0 < wt c x
    · obtain ⟨c,hx⟩ := h
      rw [avgEq c x hx]
      exact avgValid c i x hx
    · unfold out
      rw [if_neg h]
      exact avgValid c₀ i x₀ h₀
  · intro c wt₀
    have wtLaw : (∀ x, 0 ≤ wt₀ x) ∧ ∑ x, wt₀ x = 1 := law c q₀ feasible
    have dominates (x : Tape) (_ : x ∈ univ) : wt c x ≤ wt₀ x := by
      by_cases hx : 0 < wt c x
      · apply le_of_eq
        apply prod_congr rfl
        intro t _
        unfold q₀
        rw [matchp _ _ c x hx t.isLt rfl false, matchp _ _ c x hx t.isLt rfl true]
      · exact le_trans (le_of_not_gt hx) (wtLaw.1 x)
    have weights (x : Tape) : wt₀ x = wt c x :=
      ((sum_eq_sum_iff_of_le dominates).mp ((baseLaw c).2.trans wtLaw.2.symm) x (mem_univ _)).symm
    refine ⟨weights,avgEq c,?_⟩
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => 0 < wt c x)]
    have zero : (∑ x : {x : Tape // ¬0 < wt c x},
        if ε < gap c (out false x.val) (out true x.val) then wt₀ x.val else 0) = 0 := by
      apply sum_eq_zero
      intro x _
      rw [weights, le_antisymm (le_of_not_gt x.property) ((baseLaw c).1 x.val)]
      simp
    rw [zero,add_zero]
    apply le_trans (le_of_eq ?_) (accurate c)
    apply sum_congr rfl
    intro x _
    rw [weights,avgEq c _ x.property,avgEq c _ x.property]

end AdaptiveFTRL.Foundations.CommonPolicy
