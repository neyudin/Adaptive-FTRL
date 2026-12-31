import AdaptiveFTRL.SparseOracle

/-!
# The certificate at every state of a private run

The first state has zero objective. Thus a tolerance that holds for the remaining
T solves of each player adds at most twice that tolerance to the gap bound.
-/

namespace AdaptiveFTRL

open Finset Solver
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {T : ℕ}

namespace GameTree.Selection.Run

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H m : ℕ}
variable {g : GameTree N X D H} {K : Fin 2 → ℕ} {s : g.Selection K}
variable {l : g.Labels} {pool : Bool} {name : ∀ i, D i → A} {δ κ : ℝ}
variable (a : s.Run l pool name T m δ κ)

theorem recorded_residual (i : Fin 2) (ω : a.Ω) {t : ℕ} (ht : t ≤ T) :
    let p := (s.plays l pool a.u i ω).prox T (confidence m T δ) κ
    let σ := g.past t ω.val
    let r := g.record (i == 1) σ t
    let q := joint a.u (i == 1) t σ
    let objective := (p.model t).aggregate (decode K D i)
    p.residual (g.Q K i) t = r.subtree.certificate (r.model objective) (r.restrict q) := by
  have hp := ((a.trained.protocol i).path ω).valid
  have hq := a.localRules.plan_eq i ω.val ht
  exact (g.recorded_oracle K i _ (s.plays l pool a.u i ω) hp ht
    (trajectory_keys s l pool a.u i ω.val t) (joint a.u (i == 1) t (g.past t ω.val)) hq).1

end GameTree.Selection.Run

lemma Prox.Valid.initial_zero {D : Type} [Fintype D] {p : Prox D} {Q : Set (D → ℝ)}
    (a : p.Valid T Q) :
    p.residual Q 0 = 0 := by
  have zero (v) : (p.model 0).dual (p.q 0) v = 0 := by
    simp [Model.dual,Model.grad,Prox.model,Prox.cumulative,Prox.center,a.init]
  apply IsGreatest.csSup_eq
  refine ⟨⟨_,a.feasible 0 (Nat.zero_le _),zero _⟩,?_⟩
  rintro _ ⟨u,_,rfl⟩
  exact (zero u).le

lemma residual_sum {D : Type} [Fintype D] {p : Prox D} {Q : Set (D → ℝ)}
    (a : p.Valid T Q) {τ : ℝ} (ok : ∀ t < T, p.residual Q (t+1) ≤ τ) :
    ∑ t ∈ range (T+1), p.residual Q t ≤ T*τ := by
  rw [sum_range_succ',a.initial_zero,add_zero]
  exact (sum_le_sum (fun t ht ↦ ok t (mem_range.mp ht))).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

lemma tolerance_gap {D : Type} [Fintype D] {p : Fin 2 → Prox D} {Q : Fin 2 → Set (D → ℝ)}
    {τ : ℝ} (a : ∀ i, (p i).Valid T (Q i)) (ht : 0 < T)
    (ok : ∀ i, ∀ t < T, (p i).residual (Q i) (t+1) ≤ τ) :
    (∑ i, ∑ t ∈ range (T+1), (p i).residual (Q i) t) / (T:ℝ) ≤ 2*τ := by
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun i _ ↦ residual_sum (a i) (ok i)).trans_eq ?_
  rw [Fin.sum_univ_two]
  ring

end
end AdaptiveFTRL
