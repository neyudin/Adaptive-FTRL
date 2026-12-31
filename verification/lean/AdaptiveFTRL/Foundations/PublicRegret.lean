import Mathlib

namespace AdaptiveFTRL.Foundations.PublicRegret
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
open Finset Real
open scoped Classical

/- Corollary 17, simultaneous upper bound for the public depth profile.
   The effective cap u is the minimum over the remaining stages. Its
   eligible stages determine the schedule before play. The inputs V ≤ width,
   the joint failure bound and the good-event regret bound are in the
   form obtained from the sequence of sampled labels in UnknownTree.lean
   with unit initial mass and either prescribed exploration parameter. -/
theorem result (H T : ℕ) (hT : 0 < T) (cap : Fin 2 → Fin H → ℕ)
    (hcap : ∀ i j, 1 ≤ cap i j) :
    let u := fun (i : Fin 2) (j : Fin H) =>
      (Ici j).inf' ⟨j,mem_Ici.mpr le_rfl⟩ (cap i)
    let eligible := fun i => univ.filter (fun j => 2 ≤ u i j)
    let score := fun i (j : Fin H) =>
      ((H-j.val : ℕ):ℝ) * min (T:ℝ) (√((u i j:ℝ)*T))
    let M := fun i => if hs : (eligible i).Nonempty then
      (eligible i).sup' hs (score i) else (0:ℝ)
    let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
    (∀ i, Monotone (u i)) ∧ (∀ i j, 1 ≤ u i j ∧ u i j ≤ cap i j) ∧
    (∀ i, (eligible i = ∅ → M i = 0) ∧
      ((eligible i).Nonempty → IsGreatest ((score i) '' (eligible i : Set (Fin H))) (M i))) ∧
    ∀ (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H),
    (∀ i, Function.Injective (active i)) →
    (∀ i (j : Fin H), (∃ h, active i h = j) ↔ 2 ≤ u i j) →
    ∀ (width : Fin 2 → Fin H → ℕ), (∀ i, Monotone (width i)) →
    (∀ i j, width i j ≤ cap i j) →
    (∀ i j, width i j ≤ u i j) ∧
    (∀ i (j : Fin H), (∀ h, active i h ≠ j) → width i j ≤ 1) ∧
    ∀ {E Ω : Type} [Fintype Ω] [DecidableEq E] (a : (i : Fin 2) → Ω → ℕ → Fin (K i) → E)
      (w : Ω → ℝ) (bad : Fin 2 → Ω → Bool) (Reg : Fin 2 → Ω → ℝ) (Γ δ : ℝ),
    let V := fun i ω h => ((range T).image fun t => a i ω t h).card
    (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) → 0 ≤ Γ →
    (∀ i ω h, V i ω h ≤ width i (active i h)) →
    (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ →
    (∀ ω, bad 0 ω = false → bad 1 ω = false →
      ∀ i, (∀ h, (1:ℝ) * V i ω h ≤ T) →
      Reg i ω ≤ Γ * ∑ h, √((T:ℝ)*V i ω h)) →
    (∀ i ω h, V i ω h ≤ min T (u i (active i h))) ∧
    (∀ i ω, (∑ h, √((T:ℝ)*V i ω h)) ≤ har * M i) ∧
    1-δ ≤ ∑ ω, if ∀ i, Reg i ω ≤ Γ * har * M i then w ω else 0 := by
  intro u eligible score M har
  have mono (i) : Monotone (u i) := by
    intro j k hjk
    apply Finset.le_inf'
    intro x hx
    exact Finset.inf'_le (cap i) (mem_Ici.mpr (hjk.trans (mem_Ici.mp hx)))
  have caps (i j) : 1 ≤ u i j ∧ u i j ≤ cap i j :=
    ⟨Finset.le_inf' _ _ (fun x _ => hcap i x),
      Finset.inf'_le (cap i) (mem_Ici.mpr le_rfl)⟩
  have bound (i j) (hj : j ∈ eligible i) : score i j ≤ M i := by
    unfold M
    rw [dif_pos (show (eligible i).Nonempty from ⟨j,hj⟩)]
    exact Finset.le_sup' (score i) hj
  have mpos (i) : 0 ≤ M i := by
    by_cases h : (eligible i).Nonempty
    · obtain ⟨j,hj⟩ := h
      exact le_trans (by unfold score; positivity) (bound i j hj)
    · simp [M,h]
  refine ⟨mono,caps,?_,?_⟩
  · intro i
    constructor
    · intro he
      simp [M,he]
    · intro hs
      obtain ⟨j,hj,e⟩ := Finset.exists_mem_eq_sup' hs (score i)
      refine ⟨⟨j,hj,by unfold M; rw [dif_pos hs,e]⟩,?_⟩
      rintro _ ⟨k,hk,rfl⟩
      exact bound i k hk
  intro K active inj schedule width hmono hwidth
  have effective (i j) : width i j ≤ u i j := by
    apply Finset.le_inf'
    intro k hk
    exact (hmono i (mem_Ici.mp hk)).trans (hwidth i k)
  refine ⟨effective,?_,?_⟩
  · intro i j miss
    have low := mt (schedule i j).mpr (show ¬ ∃ h, active i h = j from fun ⟨h,hh⟩ => miss h hh)
    exact (effective i j).trans (Nat.le_of_lt_succ (not_le.mp low))
  intro E Ω _ _ a w bad Reg Γ δ V hw norm hΓ visits hbad good
  have capped (i ω h) : V i ω h ≤ min T (u i (active i h)) :=
    le_min (card_image_le.trans_eq (card_range T)) ((visits i ω h).trans (effective i _))
  let j := fun i h => H-1-(active i h).val
  have side (i ω) : (∑ h, √((T:ℝ)*V i ω h)) ≤ har * M i := by
    have ij : Function.Injective (j i) := by
      intro a b e
      apply inj i
      apply Fin.ext
      unfold j at e
      have := (active i a).isLt
      have := (active i b).isLt
      omega
    have sub : univ.image (j i) ⊆ range H := by
      intro k hk
      obtain ⟨h,_,rfl⟩ := mem_image.mp hk
      rw [mem_range]
      unfold j
      have := (active i h).isLt
      omega
    let g := fun n : ℕ => 1 / ((n:ℝ)+1) * M i
    have per (h) : √((T:ℝ)*V i ω h) ≤ g (j i h) := by
      have d : 0 < (j i h:ℝ)+1 := by positivity
      have eq : H - (active i h).val = j i h + 1 := by
        unfold j
        have := (active i h).isLt
        omega
      have mx := bound i (active i h) (mem_filter.mpr
        ⟨mem_univ _,(schedule i _).mp ⟨h,rfl⟩⟩)
      unfold score at mx
      rw [eq,Nat.cast_add,Nat.cast_one] at mx
      unfold g
      rw [one_div, inv_mul_eq_div, le_div_iff₀ d, mul_comm]
      apply le_trans _ mx
      apply mul_le_mul_of_nonneg_left _ d.le
      have hv := le_min_iff.mp (capped i ω h)
      have ht : 0 < (T:ℝ) := by exact_mod_cast hT
      apply le_min
      · apply Real.sqrt_le_iff.mpr
        refine ⟨ht.le,?_⟩
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv.1) ht.le
      · apply Real.sqrt_le_sqrt
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv.2) ht.le
    unfold har
    rw [sum_mul]
    calc
      _ ≤ ∑ h, g (j i h) := sum_le_sum (fun h _ => per h)
      _ = ∑ n ∈ univ.image (j i), g n := (sum_image ij.injOn).symm
      _ ≤ ∑ n ∈ range H, g n := sum_le_sum_of_subset_of_nonneg sub
        (fun n _ _ => mul_nonneg (by positivity) (mpos i))
  refine ⟨capped,side,?_⟩
  have ok (ω) (h0 : bad 0 ω = false) (h1 : bad 1 ω = false) (i) :
      Reg i ω ≤ Γ * har * M i := by
    rw [mul_assoc]
    refine le_trans (good ω h0 h1 i ?_) (mul_le_mul_of_nonneg_left (side i ω) hΓ)
    intro h
    rw [one_mul]
    exact_mod_cast (le_min_iff.mp (capped i ω h)).1
  apply sub_le_iff_le_add.mpr
  rw [← norm]
  apply le_trans _ (add_le_add le_rfl hbad)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  by_cases h : (bad 0 ω || bad 1 ω) = true
  · rw [if_pos h]
    exact le_add_of_nonneg_left (by split <;> [exact hw ω; exact le_rfl])
  · have hh : bad 0 ω = false ∧ bad 1 ω = false := by simpa using h
    rw [if_neg h,if_pos (ok ω hh.1 hh.2),add_zero]

end AdaptiveFTRL.Foundations.PublicRegret
