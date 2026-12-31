import Mathlib

namespace AdaptiveFTRL.Foundations.PublicStages
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
open Finset Real
open scoped Classical

/- Public caps determine a schedule before the actual widths are known.
   The schedule depends only on the supplied profile or total budget.
   Retained stages are numbered by a finite equivalence. -/
theorem result (H : ℕ) (hH : 0 < H) (total : Bool) (u : Fin 2 → Fin H → ℕ)
    (E : Fin 2 → ℕ) :
    let score := fun x : Fin 2 × Fin H => (u x.1 x.2 - 1) * (H - x.2.val)^2
    let Φ : ℝ := ↑(univ.sup score : ℕ)
    let D := ∑ i, (E i:ℝ) * (min (E i) H : ℕ)
    let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
    let factor := if total then 4 * D else 8 * har^2 * Φ
    ∃ (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H),
      (∀ i, Function.Injective (active i)) ∧
      (∀ i (j : Fin H), (∃ h, active i h = j) ↔
        if total then H-j.val ≤ E i else 2 ≤ u i j) ∧
      ∀ w : Fin 2 → Fin H → ℕ, (∀ i j, 1 ≤ w i j) → (∀ i, Monotone (w i)) →
      (if total then ∀ i, (∑ j, w i j) ≤ H + E i else ∀ i j, w i j ≤ u i j) →
      (∀ i (j : Fin H), (∀ h, active i h ≠ j) → w i j ≤ 1) ∧
      ∀ V : (i : Fin 2) → Fin (K i) → ℕ,
      (∀ i h, V i h ≤ w i (active i h)) →
      (∑ i, ∑ h, √(V i h : ℝ))^2 ≤ factor := by
  have caps (H : ℕ) (hH : 0 < H) (E : Fin 2 → ℕ)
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


  intro score Φ D har factor
  let keep := fun (i : Fin 2) (j : Fin H) => if total then H-j.val ≤ E i else 2 ≤ u i j
  let K := fun i => Fintype.card {j // keep i j}
  let idx := fun i => (Fintype.equivFin {j // keep i j}).symm
  let active := fun i (h : Fin (K i)) => (idx i h).val
  have inj (i) : Function.Injective (active i) := fun _ _ he =>
    (idx i).injective (Subtype.ext he)
  have schedule (i j) : (∃ h, active i h = j) ↔ keep i j := by
    constructor
    · rintro ⟨h,rfl⟩
      exact (idx i h).property
    · intro hj
      obtain ⟨h,hh⟩ := (idx i).surjective ⟨j,hj⟩
      exact ⟨h,congrArg Subtype.val hh⟩
  refine ⟨K,active,inj,schedule,?_⟩
  intro w hw mono cap
  by_cases mode : total = true
  · have sch : ∀ i j, (∃ h, active i h = j) ↔ H-j.val ≤ E i := by
      simpa only [keep,if_pos mode] using schedule
    rw [if_pos mode] at cap
    unfold factor
    rw [if_pos mode]
    exact caps H hH E w hw mono cap K active inj sch
  rw [if_neg mode] at cap
  have sch : ∀ i j, (∃ h, active i h = j) ↔ 2 ≤ u i j := by
    simpa only [keep,if_neg mode] using schedule
  constructor
  · intro i j miss
    have := mt (sch i j).mpr (show ¬ ∃ h, active i h = j from fun ⟨h,hh⟩ => miss h hh)
    exact (cap i j).trans (Nat.le_of_lt_succ (not_le.mp this))
  intro V hv0
  let A := fun i h => u i (active i h)
  have ha (i h) : 2 ≤ A i h := (sch i _).mp ⟨h,rfl⟩
  have hv (i h) : V i h ≤ A i h := (hv0 i h).trans (cap i _)
  have hp : 0 ≤ Φ := Nat.cast_nonneg _
  have hprof (i h) : ((A i h:ℝ)-1) * ((H-(active i h).val : ℕ):ℝ)^2 ≤ Φ := by
    have p : score (i, active i h) ≤ univ.sup score := le_sup (f := score) (mem_univ _)
    change (A i h - 1) * (H - (active i h).val)^2 ≤ _ at p
    have c := (Nat.cast_le (α := ℝ)).mpr p
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (show 1 ≤ A i h from le_trans (by decide) (ha _ _)),Nat.cast_one] at c
    exact c
  let S := fun i => ∑ h, √(V i h : ℝ)
  clear caps
  let j := fun i h => H-1-(active i h).val
  have side (i) : S i ≤ har * √(2*Φ) := by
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
    let g := fun n : ℕ => 1 / ((n:ℝ)+1) * √(2*Φ)
    have bound (h) : √(V i h : ℝ) ≤ g (j i h) := by
      have d : 0 < (j i h:ℝ) + 1 := by positivity
      have eq : H - (active i h).val = j i h + 1 := by
        unfold j
        have := (active i h).isLt
        omega
      have maxh := hprof i h
      rw [eq, Nat.cast_add, Nat.cast_one] at maxh
      have au : (2:ℝ) ≤ A i h := by exact_mod_cast ha i h
      have vu : (V i h:ℝ) ≤ A i h := by exact_mod_cast hv i h
      unfold g
      rw [one_div, inv_mul_eq_div]
      apply (le_div_iff₀ d).mpr
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      calc
        _ ≤ 2*((A i h:ℝ)-1)*((j i h:ℝ)+1)^2 :=
          mul_le_mul_of_nonneg_right (by linarith only [au,vu]) (sq_nonneg _)
        _ ≤ _ := by linarith only [maxh]
    unfold har
    rw [sum_mul]
    calc
      S i ≤ ∑ h, g (j i h) := sum_le_sum (fun h _ => bound h)
      _ = ∑ n ∈ univ.image (j i), g n := (sum_image ij.injOn).symm
      _ ≤ ∑ n ∈ range H, g n :=
        sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => by unfold g; positivity)
  unfold factor
  rw [if_neg mode,Fin.sum_univ_two]
  change (S 0 + S 1)^2 ≤ _
  calc
    _ ≤ (2 * (har * √(2*Φ)))^2 := by
      apply pow_le_pow_left₀ (by unfold S; positivity) _ 2
      rw [two_mul]
      exact add_le_add (side 0) (side 1)
    _ = 8 * har^2 * Φ := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      ring

end AdaptiveFTRL.Foundations.PublicStages
