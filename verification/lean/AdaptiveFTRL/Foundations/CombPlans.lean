import Mathlib

namespace AdaptiveFTRL.Foundations.CombPlans
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
open Finset Real
open scoped Classical

/- The deterministic separation game in Theorems 6 and 20.
   Stages start at zero. At each preterminal stage h, Fin 2 indexes the
   binary decision and Fin h indexes forced moves after earlier exits.
   At the last stage, none denotes no exit, inl b denotes an immediate
   exit followed by padded action b, and inr l denotes exit at l+1.
   The parameter n is H-1. The padding menu may be a singleton.
   The minimization rule accepts arbitrary loss and penalty weights. -/
theorem result {B : Type} [Fintype B] [Nonempty B] (n : ℕ) (hn : 1 ≤ n) :
    let H := n+1
    let Policy := (Fin H → Set.Icc (0:ℝ) 1) × ↥(stdSimplex ℝ B)
    let E := Option (B ⊕ Fin n)
    let z : E := none
    let j : E := some (.inr ⟨n-1,Nat.sub_lt hn Nat.one_pos⟩)
    let P := fun (σ : Policy) (h : ℕ) => if hh : h < H then (σ.1 ⟨h,hh⟩).val else (1:ℝ)
    let D := fun (σ : Policy) (b : B) => σ.2.val b
    let reach := fun (σ : Policy) (h : ℕ) => ∏ a ∈ range h, P σ a
    let Q : Policy → E → ℝ := fun σ e => match e with
      | none => reach σ H
      | some (.inl b) => (1-P σ 0) * D σ b
      | some (.inr l) => reach σ (l.val+1) * (1-P σ (l.val+1))
    let F := fun (L : E → ℝ) (β : ℕ → ℝ) (bpad : ℝ) (σ : Policy) =>
      (∑ e, Q σ e * L e) +
      (1-P σ 0) * bpad * (∑ b, D σ b * log (Fintype.card B * D σ b)) +
      (∑ h ∈ range H, (∏ a ∈ range h, P σ a) * β h *
        (P σ h * log (2*P σ h) + (1-P σ h)*log (2*(1-P σ h))))
    let prior := ∑ h ∈ range n, Fintype.card (Fin 2 ⊕ Fin h)
    let A₀ := H*(H+3)/2
    (Fintype.card E = H + Fintype.card B) ∧
    (prior + Fintype.card E = A₀ + (Fintype.card B - 1)) ∧
    (∀ A : ℕ, A₀ ≤ A →
      prior + Fintype.card (Option (Fin (1+(A-A₀)) ⊕ Fin n)) = A) ∧
    z ≠ j ∧
    (∀ σ h, h < H → P σ h ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ σ e, Q σ e ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ σ, ∑ e, Q σ e = 1) ∧
    (∀ σ, Q σ z = ∏ h ∈ range H, P σ h) ∧
    (∀ σ, Q σ j = reach σ n * (1-P σ n)) ∧
    (∀ σ, Q σ z + Q σ j = reach σ n) ∧
    (∀ σ b, 0 ≤ D σ b) ∧
    (∀ σ, ∑ b, D σ b = 1) ∧
    (∀ σ, ∑ b, Q σ (some (.inl b)) = 1-P σ 0) ∧
    (∀ σ (Δ : ℝ), (∑ e, Q σ e * (if e = z then 0 else Δ)) = Δ * (1-Q σ z)) ∧
    (∃ uni allC : Policy,
      (∀ h < H, P uni h = 1/2) ∧ (∀ b, D uni b = 1 / Fintype.card B) ∧
      (∀ h < H, P allC h = 1) ∧ Q uni z = (1/2)^H ∧ Q allC z = 1) ∧
    (∀ L β bpad, Continuous (F L β bpad)) ∧
    ∃ minimize : (E → ℝ) → (ℕ → ℝ) → ℝ → Policy,
      ∀ L β bpad σ, F L β bpad (minimize L β bpad) ≤ F L β bpad σ := by
  intro H Policy E z j P D reach Q F prior A₀
  have cardB : 0 < Fintype.card B := Fintype.card_pos
  have cardR : (0:ℝ) < Fintype.card B := by exact_mod_cast cardB
  have cardE : Fintype.card E = H + Fintype.card B := by
    simp only [E,H,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
    omega
  have twice (k : ℕ) : 2 * ((∑ h ∈ range k, (2+h)) + (k+1) + 1) = (k+1)*(k+1+3) := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [sum_range_succ]; nlinarith only [ih]
  have baseCount : A₀ = prior + H + 1 := by
    simp only [prior,H,A₀,Fintype.card_sum,Fintype.card_fin]
    rw [← twice]
    omega
  refine ⟨cardE,?_,?_,by simp [z,j],?_⟩
  · omega
  · intro A hA
    simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
    unfold H at baseCount
    omega
  have hp (σ : Policy) (h) : P σ h ∈ Set.Icc (0:ℝ) 1 := by
    unfold P
    split
    · exact (σ.1 _).property
    · exact ⟨zero_le_one,le_rfl⟩
  have hd (σ : Policy) (b) : 0 ≤ D σ b := σ.2.property.1 b
  have hdSum (σ : Policy) : ∑ b, D σ b = 1 := σ.2.property.2
  have pad (σ : Policy) : ∑ b, Q σ (some (.inl b)) = 1-P σ 0 := by
    change (∑ b, (1-P σ 0) * D σ b) = _
    rw [← mul_sum,hdSum,mul_one]
  have step (σ : Policy) (h) : reach σ (h+1) = reach σ h * P σ h :=
    prod_range_succ _ _
  have hreach (σ : Policy) (h) : 0 ≤ reach σ h :=
    prod_nonneg fun a _ => (hp σ a).1
  have nonneg (σ : Policy) (e : E) : 0 ≤ Q σ e := by
    rcases e with _ | (b | i)
    · exact hreach σ H
    · exact mul_nonneg (sub_nonneg.mpr (hp σ 0).2) (hd σ b)
    · exact mul_nonneg (hreach σ (i.val+1)) (sub_nonneg.mpr (hp σ _).2)
  have total (σ : Policy) : ∑ e, Q σ e = 1 := by
    have telescoping :
        (∑ i ∈ range n, reach σ (i+1) * (1-P σ (i+1))) = reach σ 1 - reach σ H := by
      calc
        _ = ∑ i ∈ range n, (reach σ (i+1) - reach σ (i+1+1)) := by
          apply sum_congr rfl
          intro i _
          rw [step σ (i+1)]
          ring
        _ = _ := sum_range_sub' (fun i => reach σ (i+1)) n
    change (∑ e : Option (B ⊕ Fin n), Q σ e) = 1
    rw [Fintype.sum_option,Fintype.sum_sum_type]
    change reach σ H + ((∑ b, Q σ (some (.inl b))) +
      ∑ i : Fin n, reach σ (i.val+1) * (1-P σ (i.val+1))) = 1
    rw [pad,Fin.sum_univ_eq_sum_range (fun i => reach σ (i+1) * (1-P σ (i+1))) n,
      telescoping,show reach σ 1 = P σ 0 by simp [reach]]
    ring
  have qlast (σ : Policy) : Q σ j = reach σ n * (1-P σ n) := by
    change reach σ (n-1+1) * (1-P σ (n-1+1)) = _
    rw [Nat.sub_add_cancel hn]
  refine ⟨fun σ h _ => hp σ h,?_,total,fun _ => rfl,qlast,?_,hd,hdSum,pad,?_,?_⟩
  · intro σ e
    exact mem_Icc_of_mem_stdSimplex (show Q σ ∈ stdSimplex ℝ E from ⟨nonneg σ,total σ⟩) e
  · intro σ
    rw [qlast]
    change reach σ (n+1) + _ = _
    rw [step]
    ring
  · intro σ Δ
    calc
      _ = ∑ e, (Q σ e * Δ - if e = z then Q σ e * Δ else 0) := by
        apply sum_congr rfl
        intro e _
        split <;> simp
      _ = _ := by
        rw [sum_sub_distrib,← sum_mul,total,sum_ite_eq',if_pos (mem_univ z)]
        ring
  let uniform : ↥(stdSimplex ℝ B) := ⟨fun _ => 1 / Fintype.card B,
    fun _ => (one_div_pos.mpr cardR).le,by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self cardR.ne']⟩
  let uni : Policy := (fun _ => ⟨1/2, by norm_num⟩, uniform)
  let allC : Policy := (fun _ => ⟨1,zero_le_one,le_rfl⟩, uniform)
  have pu (h) (hh : h < H) : P uni h = 1/2 := by simp only [P,hh,dif_pos,uni]
  have pc (h) (hh : h < H) : P allC h = 1 := by simp only [P,hh,dif_pos,allC]
  refine ⟨⟨uni,allC,pu,fun _ => rfl,pc,?_,?_⟩,?_⟩
  · change (∏ h ∈ range H, P uni h) = _
    rw [prod_congr rfl (fun h hh => pu h (mem_range.mp hh)),prod_const,card_range]
  · exact prod_eq_one (fun a ha => pc a (mem_range.mp ha))
  have cp (h) : Continuous (fun σ => P σ h) := by
    unfold P
    by_cases hh : h < H
    · simp only [dif_pos hh]
      exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)
    · simp only [dif_neg hh]
      exact continuous_const
  have cd (b) : Continuous (fun σ => D σ b) :=
    (continuous_apply b).comp (continuous_subtype_val.comp continuous_snd)
  have cr (h) : Continuous (fun σ => reach σ h) :=
    continuous_finsetProd _ (fun a _ => cp a)
  have cq (e : E) : Continuous (fun σ => Q σ e) := by
    rcases e with _ | (b | i)
    · exact cr H
    · exact (continuous_const.sub (cp 0)).mul (cd b)
    · exact (cr (i.val+1)).mul (continuous_const.sub (cp _))
  have entropy (f : Policy → ℝ) (hf : Continuous f) (c : ℝ) (hc : 0 < c) :
      Continuous (fun σ => f σ * log (c * f σ)) := by
    have sc : Continuous (fun σ => c * f σ) := continuous_const.mul hf
    have eq : (fun σ => f σ * log (c * f σ)) =
        fun σ => (c * f σ) * log (c * f σ) / c := by
      funext σ
      rw [mul_assoc,mul_div_cancel_left₀ _ hc.ne']
    rw [eq]
    exact (Real.continuous_mul_log.comp sc).div_const c
  have cont (L β bpad) : Continuous (F L β bpad) := by
    unfold F
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact continuous_finsetSum _ (fun e _ => (cq e).mul continuous_const)
    · exact ((continuous_const.sub (cp 0)).mul continuous_const).mul
        (continuous_finsetSum _ (fun b _ => entropy _ (cd b) _ cardR))
    · exact continuous_finsetSum _ (fun h _ => ((cr h).mul continuous_const).mul
        ((entropy _ (cp h) 2 (by norm_num)).add
        (entropy _ (continuous_const.sub (cp h)) 2 (by norm_num))))
  have existsMin (L β bpad) : ∃ x, ∀ σ, F L β bpad x ≤ F L β bpad σ := by
    obtain ⟨x,_,opt⟩ := isCompact_univ.exists_isMinOn ⟨uni,Set.mem_univ _⟩
      (cont L β bpad).continuousOn
    exact ⟨x,fun _ => opt (Set.mem_univ _)⟩
  choose minimize opt using existsMin
  exact ⟨cont,minimize,opt⟩

end AdaptiveFTRL.Foundations.CombPlans
