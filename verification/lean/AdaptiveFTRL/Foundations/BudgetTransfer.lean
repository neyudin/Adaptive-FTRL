import Mathlib

namespace AdaptiveFTRL.Foundations.BudgetTransfer
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Finset Real
open scoped Classical

/- Theorem 15 and Theorem 18, fixed-run implications. The maps active
place the two players' retained levels in the actual game horizon.
A is any upper bound on the number of labels at these levels, each of
which uses at least one excess coordinate. The proof does not assume
that the players have the same number or locations of retained levels.
In particular one or both active sets may be empty. -/
theorem result : ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (_hw : ∀ ω, 0 ≤ w ω)
    (T H : ℕ) (_t : 0 < T) (_h : 0 < H)
    (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H) (_inj : ∀ i, Function.Injective (active i))
    (V : (i : Fin 2) → Ω → Fin (K i) → ℕ) (gap : Ω → ℝ)
    (Γ δ : ℝ) (_gg : 0 ≤ Γ) (bad : Fin 2 → Ω → Bool)
    (_bad : (∑ ω, if bad 0 ω || bad 1 ω then w ω else 0) ≤ δ)
    (_good : ∀ ω, bad 0 ω = false → bad 1 ω = false →
      gap ω ≤ Γ / √(T:ℝ) * ∑ i, ∑ h, √(V i ω h:ℝ)),
    let har := ∑ j ∈ range H, 1 / ((j : ℝ)+1)
    (∑ ω, if Γ / √(T:ℝ) * (∑ i, ∑ h, √(V i ω h:ℝ)) < gap ω then w ω else 0) ≤ δ ∧
    ∀ A : (i : Fin 2) → Fin (K i) → ℕ,
    (∀ i h, 2 ≤ A i h) → (∀ i ω h, V i ω h ≤ A i h) →
    ∀ ε : ℝ, 0 < ε →
    ((∀ Φ : ℝ, 0 ≤ Φ →
        (∀ i h, ((A i h:ℝ)-1) * ((H-(active i h).val : ℕ):ℝ)^2 ≤ Φ) →
        8 * Γ^2 * har^2 * Φ / ε^2 ≤ T →
        (∑ ω, if ε < gap ω then w ω else 0) ≤ δ) ∧
     (∀ E : Fin 2 → ℕ, (∀ i, ∑ h, (A i h - 1) ≤ E i) →
        4 * Γ^2 * (∑ i, (E i:ℝ) * (min (E i) H : ℕ)) / ε^2 ≤ T →
        (∑ ω, if ε < gap ω then w ω else 0) ≤ δ)) := by
  intro Ω _ w hw T H ht _hh K active inj V gap Γ δ hg bad hbad good har
  have event (f : Ω → ℝ)
      (ok : ∀ ω, bad 0 ω = false → bad 1 ω = false → gap ω ≤ f ω) :
      (∑ ω, if f ω < gap ω then w ω else 0) ≤ δ := by
    refine le_trans (sum_le_sum ?_) hbad
    intro ω _
    by_cases h : (bad 0 ω || bad 1 ω) = true
    · rw [if_pos h]
      split
      · exact le_rfl
      · exact hw _
    · rw [if_neg h]
      have both : bad 0 ω = false ∧ bad 1 ω = false := by simpa using h
      rw [if_neg (not_lt.mpr (ok ω both.1 both.2))]
  refine ⟨event (fun ω => Γ / √(T:ℝ) * ∑ i, ∑ h, √(V i ω h:ℝ)) good,?_⟩
  intro A ha hv ε he
  let S := fun i ω => ∑ h, √(V i ω h:ℝ)
  have sufficient (R : ℝ) (hR : ∀ ω, (S 0 ω + S 1 ω)^2 ≤ R)
      (hb : Γ^2 * R / ε^2 ≤ T) : (∑ ω, if ε < gap ω then w ω else 0) ≤ δ := by
    refine event (fun _ => ε) (fun ω h0 h1 => le_trans (good ω h0 h1) ?_)
    rw [Fin.sum_univ_two,div_mul_eq_mul_div]
    refine (div_le_iff₀ (by positivity : 0 < √(T:ℝ))).mpr ?_
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (T:ℝ)),mul_comm (ε^2)]
    exact (mul_le_mul_of_nonneg_left (hR ω) (sq_nonneg Γ)).trans
      ((div_le_iff₀ (by positivity : 0 < ε^2)).mp hb)
  constructor
  · intro Φ hp hprof budget
    let j := fun i h => H-1-(active i h).val
    have side (i ω) : S i ω ≤ har * √(2*Φ) := by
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
      have bound (h) : √(V i ω h : ℝ) ≤ g (j i h) := by
        have d : 0 < (j i h:ℝ) + 1 := by positivity
        have eq : H - (active i h).val = j i h + 1 := by
          unfold j
          have := (active i h).isLt
          omega
        have maxh := hprof i h
        rw [eq, Nat.cast_add, Nat.cast_one] at maxh
        have au : (2:ℝ) ≤ A i h := by exact_mod_cast ha i h
        have vu : (V i ω h:ℝ) ≤ A i h := by exact_mod_cast hv i ω h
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
        S i ω ≤ ∑ h, g (j i h) := sum_le_sum (fun h _ => bound h)
        _ = ∑ n ∈ univ.image (j i), g n := (sum_image ij.injOn).symm
        _ ≤ ∑ n ∈ range H, g n :=
          sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => by unfold g; positivity)
    refine sufficient (8 * har^2 * Φ) ?_ ?_
    · intro ω
      calc
        _ ≤ (har * √(2*Φ) + har * √(2*Φ))^2 :=
          pow_le_pow_left₀ (by unfold S; positivity) (add_le_add (side 0 ω) (side 1 ω)) _
        _ = _ := by
          rw [← two_mul, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
    · rw [← mul_assoc, ← mul_assoc, mul_comm (Γ^2)]
      exact budget
  · intro E eh budget
    let D := fun i => (E i : ℝ) * (min (E i) H : ℕ)
    have one (i ω) : S i ω ^ 2 ≤ 2*D i := by
      have hsize : K i ≤ min (E i) H := by
        refine le_min ?_ (by simpa using Fintype.card_le_of_injective (active i) (inj i))
        have aux : ∑ _j : Fin (K i), (1:ℕ) ≤ ∑ j, (A i j - 1) := by
          apply sum_le_sum
          intro h _
          have := ha i h
          omega
        simpa using aux.trans (eh i)
      have htotal : (∑ h, V i ω h) ≤ 2 * E i := by
        apply le_trans _ (Nat.mul_le_mul_left 2 (eh i))
        rw [mul_sum]
        apply sum_le_sum
        intro h _
        have := ha i h
        have := hv i ω h
        omega
      have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (K i) => (1:ℝ))
        (fun h => √(V i ω h : ℝ))
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_sqrt (Nat.cast_nonneg _),
        card_univ,Fintype.card_fin] at cs
      refine le_trans cs ?_
      have hsize' : (K i : ℝ) ≤ (min (E i) H : ℕ) := by exact_mod_cast hsize
      have htotal' : (∑ h, (V i ω h : ℝ)) ≤ 2 * E i := by exact_mod_cast htotal
      refine (mul_le_mul hsize' htotal' (by positivity) (by positivity)).trans_eq ?_
      unfold D
      ring
    refine sufficient (4 * ∑ i, D i) ?_ ?_
    · intro ω
      rw [Fin.sum_univ_two]
      nlinarith only [one 0 ω,one 1 ω,sq_nonneg (S 0 ω - S 1 ω)]
    · rw [← mul_assoc, mul_comm (Γ^2)]
      exact budget

end AdaptiveFTRL.Foundations.BudgetTransfer
