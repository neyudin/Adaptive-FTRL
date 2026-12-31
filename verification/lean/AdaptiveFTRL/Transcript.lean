import AdaptiveFTRL.Model

/-!
# Realization plans and observable transcripts

The product weight factors through the original actions even when the update pools forced
moves. On every complete transcript the prefix-dependent plans and the private sparse
recursion agree. The probabilities here are evaluated on the positive support.
-/

namespace AdaptiveFTRL.GameTree.Selection.Run

open Finset Real Learning
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T m : ℕ}
variable {K : Fin 2 → ℕ} {g : GameTree N X D H}
variable {s : g.Selection K} {l : g.Labels} {pool : Bool} {name : ∀ i, D i → Learning.Name}
variable {δ ε κ : ℝ} (r : s.Run l pool name T m δ κ)

def direct (y : g.Tape T) :=
  ∏ t : Fin T, g.leafLaw (joint r.u false t.val (g.past t.val y))
    (joint r.u true t.val (g.past t.val y)) (y t)

lemma direct_eq : r.direct = s.tapeWeight l pool r.u := by
  funext y
  rw [direct, tapeWeight, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun t _ ↦ ?_
  have h0 := r.localRules.feasible (0 == (1 : Fin 2)) t t.isLt.le (g.past t y)
  have h1 := r.localRules.feasible (1 == (1 : Fin 2)) t t.isLt.le (g.past t y)
  rw [probability, projected, projected, s.ix_mass l pool 0 _ h0, s.ix_mass l pool 1 _ h1,
    draw, dif_pos t.isLt]
  rfl

lemma direct_risk (h : r.accurate ε) :
    (∑ ω : {x : g.Tape T // 0 < r.direct x},
      if ε < fullGap r.u ω.val then r.direct ω.val else 0) ≤ δ := by
  rw [r.direct_eq]
  have hh := r.P.prob_not (fun ω ↦ r.gap ω ≤ ε)
  have hb : r.P.prob (fun ω ↦ ¬ r.gap ω ≤ ε) ≤ δ := by
    unfold accurate at h
    linarith only [hh, h]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hb
  intro ω _
  by_cases he : ε < r.gap ω <;> simp [r.weight, not_le, ← show r.gap ω = fullGap r.u ω.val from rfl, he]

lemma policy_eq (i : Fin 2) (x : g.Tape T) (t : ℕ) :
    joint r.u (i == 1) t (g.past t x) = (r.u i).policy (g.past T x) t := by
  rw [joint_eq]
  rcases le_total t T with ht|ht
  · exact ((r.localRules i).causal _ _ _ (s.same_tape l pool i x t ht)).1.symm
  · have hs : g.past t x = g.past T x := by
      funext j
      simp [past, j.isLt.trans_le ht]
    rw [hs]

lemma transcript (i : Fin 2) (x : g.Tape T) (R : ℕ) (hr : R ≤ T) :
    let b := i == 1
    let plan := fun t ↦ joint r.u b t (g.past t x)
    let a := fun t h ↦ s.pick l pool i h (g.draw t x)
    let z := fun t h ↦ s.loss i h (g.draw t x)
    let recSet := fun t ↦ {u | ∃ j < t, u ∈ g.menus b (g.draw j x)}
    ∃ n, follows T R (K i) (confidence m T δ) κ (selector Learning.Name)
      (g.own b) (g.par b) (name b) (fun e : Code D ↦ e b) recSet a z plan n := by
  have plan := funext (r.policy_eq i x)
  have action : (fun t h ↦ s.pick l pool i h (g.draw t x)) =
      s.action l pool i (g.past T x) := by
    funext t h
    simp only [Selection.action, read_draw]
  have cost : (fun t h ↦ s.loss i h (g.draw t x)) =
      s.observedLoss i (g.past T x) := by
    funext t h
    simp only [observedLoss, read_draw]
  have recSet : (fun t ↦ {u | ∃ j < t, u ∈ g.menus (i == 1) (g.draw j x)}) =
      g.recorded (i == 1) (g.past T x) := by
    funext t
    simp only [recorded, read_draw]
  dsimp only
  rw [plan, action, cost, recSet]
  have w := r.localRules i
  refine ⟨(r.u i).counter (g.past T x), w.init _, fun t _ d ↦ w.update _ t d.1 d.2, ?_⟩
  intro t ht
  refine ⟨?_, w.uniform _ t (ht.trans hr)⟩
  intro e he
  rw [w.known (g.past T x) t (ht.trans hr) e he]
  refine congrFun (congrArg (selector Learning.Name (g.info (i == 1)
    (name (i == 1)) (g.past T x) t)) ?_) (name (i == 1) e)
  funext y
  refine sum_congr rfl fun j _ ↦ sum_congr ?_ fun d _ ↦ ?_
  · ext d
    simp
  · rfl

end
end AdaptiveFTRL.GameTree.Selection.Run
