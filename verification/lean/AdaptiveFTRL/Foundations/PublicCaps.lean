import Mathlib

namespace AdaptiveFTRL.Foundations.PublicCaps
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
open Finset Real
open scoped Classical

/- Under a public total cap, a nontrivial width at stage j commits at
   least one excess coordinate at each stage from j onward. The retained
   suffix may also contain stages with width one. -/
theorem result (H : ℕ) (_hH : 0 < H) (E : Fin 2 → ℕ)
    (w : Fin 2 → Fin H → ℕ) (hw : ∀ i j, 1 ≤ w i j)
    (mono : ∀ i, Monotone (w i))
    (cap : ∀ i, (∑ j, w i j) ≤ H + E i)
    (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H)
    (inj : ∀ i, Function.Injective (active i))
    (schedule : ∀ i (j : Fin H), (∃ h, active i h = j) ↔ H - j.val ≤ E i) :
    (∀ i (j : Fin H), (∀ h, active i h ≠ j) → w i j ≤ 1) ∧
    (∀ V : (i : Fin 2) → Fin (K i) → ℕ,
      (∀ i h, V i h ≤ w i (active i h)) →
      (∑ i, ∑ h, √(V i h : ℝ))^2 ≤
        4 * (∑ i, (E i:ℝ) * (min (E i) H : ℕ))) := by
  have excess (i) : ∑ j, (w i j-1) ≤ E i := by
    have eq : (∑ j, (w i j-1)) + H = ∑ j, w i j := calc
      _ = ∑ j, ((w i j-1)+1) := by rw [sum_add_distrib]; simp
      _ = _ := sum_congr rfl fun j _ => Nat.sub_add_cancel (hw i j)
    have h := cap i
    rw [← eq] at h
    omega
  constructor
  · intro i j miss
    by_contra! h
    have bound : H - j.val ≤ E i := calc
      _ = ∑ _k ∈ Ici j, (1:ℕ) := by simp [Fin.card_Ici]
      _ ≤ ∑ k ∈ Ici j, (w i k - 1) := by
        apply sum_le_sum
        intro k hk
        have := mono i (mem_Ici.mp hk)
        omega
      _ ≤ ∑ k, (w i k - 1) :=
        sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ E i := excess i
    obtain ⟨h,hh⟩ := (schedule i j).mpr bound
    exact miss h hh
  intro V hv
  let S := fun i => ∑ h, √(V i h : ℝ)
  let d := fun i => (E i:ℝ) * (min (E i) H : ℕ)
  have one (i) : S i ^ 2 ≤ 2*d i := by
    have hsize : K i ≤ min (E i) H := by
      refine le_min ?_ (by simpa using Fintype.card_le_of_injective (active i) (inj i))
      let back : Fin (K i) → Fin (E i) := fun h =>
        ⟨H-1-(active i h).val,by
          have b := (schedule i _).mp ⟨h,rfl⟩
          have := (active i h).isLt
          omega⟩
      have hb : Function.Injective back := by
        intro a b e
        apply inj i
        apply Fin.ext
        have he := congrArg Fin.val e
        change H-1-(active i a).val = H-1-(active i b).val at he
        have := (active i a).isLt
        have := (active i b).isLt
        omega
      simpa using Fintype.card_le_of_injective back hb
    have ex : ∑ h, (w i (active i h)-1) ≤ E i := calc
      _ = ∑ j ∈ univ.image (active i), (w i j - 1) := (sum_image (inj i).injOn).symm
      _ ≤ ∑ j, (w i j - 1) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ E i := excess i
    have htotal : (∑ h, V i h) ≤ 2 * E i := calc
      _ ≤ ∑ h, ((w i (active i h) - 1) + 1) := by
        apply sum_le_sum
        intro h _
        rw [Nat.sub_add_cancel (hw i _)]
        exact hv i h
      _ = (∑ h, (w i (active i h)-1)) + K i := by rw [sum_add_distrib]; simp
      _ ≤ 2 * E i := by omega
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (K i) => (1:ℝ))
      (fun h => √(V i h : ℝ))
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_sqrt (Nat.cast_nonneg _),
      card_univ,Fintype.card_fin] at cs
    refine le_trans cs ?_
    have hsize' : (K i : ℝ) ≤ (min (E i) H : ℕ) := by exact_mod_cast hsize
    have htotal' : (∑ h, (V i h : ℝ)) ≤ 2 * E i := by exact_mod_cast htotal
    refine (mul_le_mul hsize' htotal' (by positivity) (by positivity)).trans_eq ?_
    unfold d
    ring
  change (∑ i, S i)^2 ≤ 4 * (∑ i, d i)
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  nlinarith only [one 0,one 1,sq_nonneg (S 0 - S 1)]

end AdaptiveFTRL.Foundations.PublicCaps
