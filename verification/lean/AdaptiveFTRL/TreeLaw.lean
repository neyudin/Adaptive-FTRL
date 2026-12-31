import AdaptiveFTRL.Realization

/-!
# From a game to a training law

The product of conditional leaf probabilities induces the finite distribution. The conditional
mean identities are derived from the game kernels and perfect recall. No independence between
a player's observations at different stages is assumed.
-/

namespace AdaptiveFTRL.GameTree.Selection

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T : ℕ}
variable {K : Fin 2 → ℕ} {g : GameTree N X D H}
variable {s : g.Selection K} {l : g.Labels} {pool : Bool} {u : g.Strategies K T}
variable {I κ : ℝ} {name : ∀ i, D i → A}

lemma signal_eq (i : Fin 2) (y : g.Tape T) (h : Fin (K i)) (t : ℕ) (b : Bool) (e : Code D) :
    (s.trajectory l pool u i y h).signal b t e =
      if s.pick l pool i h (g.draw t y) = e then
        (if b then (1 : ℝ) else s.loss i h (g.draw t y)) else 0 := by
  rw [Stage.signal, s.pick_eq, s.loss_eq]
  split_ifs <;> rfl

lemma truth_eq (i : Fin 2) (y : g.Tape T) (h : Fin (K i)) (t : ℕ) (b : Bool) (e : Code D) :
    (s.trajectory l pool u i y h).truth b t e = s.means l pool u b i t (g.past t y) (h,e) := by
  cases b <;> rfl

set_option maxHeartbeats 5000000 in
/-- A feasible strategy conditioned on past leaves suffices on the opponent's side. -/
theorem adaptive_law (base : ∀ j t, t ≤ T → ∀ σ : g.Memory T, joint u j t σ ∈ g.U j)
    (ht : 0 < T) (hi : 3 ≤ I) (hk : 0 < κ) :
    ∃ P : History (s.Support l pool u) (g.Memory T) T,
      (∀ ω, P.w ω = s.tapeWeight l pool u ω.val) ∧
      (∀ t ω, P.hist t ω = g.past t ω.val) ∧
      (∀ t < T, ∀ σ : g.Memory T, ∀ F : g.Leaf → ℝ,
        (∑ ω with P.hist t ω = σ, P.w ω * F (g.draw t ω.val)) =
        (∑ ω with P.hist t ω = σ, P.w ω) *
          ∑ y, s.probability l pool u t σ y * F y) ∧
      (s.Iterates l pool u I κ →
        (s.price l pool).Compatible (g.Q K) (s.plays l pool u) T) ∧
      ∀ i, s.Iteration l pool u i I κ →
        Protocol P (s.plays l pool u i) I κ (g.Q K i) := by
  have rep : ∀ i q, q ∈ g.U (i == 1) → ∀ h : Fin (K i),
      ∀ z ∈ g.nodes ((s.atStage i h).val + 1),
      project D K i q (h, label l pool i h z) = q (g.act (i == 1) z) :=
    fun _ _ h _ _ _ ↦ l.mass_eq pool _ _ h _
  obtain ⟨pay, box, feas, obs, bounds, mass, pos, norm, record, pred, cond, cell, row, col⟩ :=
    Foundations.FromTree.result (E := Code D) T H g.hh g.nodes g.up X D g.own g.obs g.act
      g.par g.dep g.hmenu g.hdep g.hpar g.prev g.legal g.perfect g.c g.hc g.init g.kernel
      g.cost g.range_cost K s.atStage g.complement s.inj (project D K) (label l pool)
      (s.ix l pool) g.defaultLeaf (joint u) (g.project_box K) rep (s.ix_mass l pool)
      s.inactive base
  let P : History (s.Support l pool u) (g.Memory T) T :=
    { w := fun ω ↦ s.tapeWeight l pool u ω.val
      hist := fun t ω ↦ g.past t ω.val
      pos := pos
      norm := norm
      past := fun t h ω η he r hr ↦ (record t h ω η he r hr).1 }
  refine ⟨P, fun _ ↦ rfl, fun _ _ ↦ rfl, cond, ?_, ?_⟩
  · intro a
    refine ⟨g.cv_Q K, g.cp_Q K, pay, ?_, ?_⟩
    · intro ω t h q hq
      unfold plays
      rw [a.plan_eq 0 ω.val h.le, a.plan_eq 1 ω.val h.le]
      exact row ω t h q hq
    · intro ω t h q hq
      unfold plays
      rw [a.plan_eq 0 ω.val h.le, a.plan_eq 1 ω.val h.le]
      exact col ω t h q hq
  intro i a
  have plans : ∀ (y : g.Tape T) {t}, t ≤ T →
      (s.trajectory l pool u i y).plan t = projected u i t (g.past t y) := by
    intro y t h
    have he := (a.causal _ _ _ (s.same_tape l pool i y t h)).1
    rw [projected, joint_eq, ← he]
    rfl
  have qs : ∀ (y : g.Tape T) (j : Fin (K i)) {t}, t ≤ T → ∀ e,
      (s.trajectory l pool u i y j).q t e = projected u i t (g.past t y) (j,e) :=
    fun y j _ h e ↦ congrFun (plans y h) (j,e)
  refine ⟨ht, by linarith, ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ω
      refine ⟨ht, hi, hk, ?_, ?_, ?_, ?_, ?_⟩
      · intro t h e
        rw [plays, qs ω.val j h.le]
        exact box i _ (feas i ω t h.le) (j,e)
      · intro t h
        rw [plays, s.loss_eq]
        exact obs i ω t h j
      · exact fun t h e ↦ bounds i ω t h (j,e)
      · exact fun e ↦ a.init _ (j,e)
      · exact fun t _ e ↦ a.update _ t j e
    · intro t ht' ω η he r hr
      simp only [plays, s.pick_eq, s.loss_eq]
      exact (record t ht' ω η he r hr).2 i j
    · intro t h ω η he b e
      simp only [plays, qs _ j h.le, truth_eq]
      exact pred t h ω η he i b (j,e)
    · intro b e t h σ
      simp only [plays, signal_eq, qs _ j h.le, truth_eq]
      convert! cell i b j e t h σ using 1 <;> congr 2
  · exact fun ω q hq j ↦ ⟨fun e ↦ box i q hq (j,e), fun t h ↦ mass i ω t h q hq j⟩
  · intro ω t h
    rw [plays, plans ω.val h]
    exact feas i ω t h

namespace Private
variable (a : s.Private l pool u I κ name)
include a

set_option maxHeartbeats 5000000 in
theorem law (ht : 0 < T) (hi : 3 ≤ I) (hk : 0 < κ) :
    ∃ P : History (s.Support l pool u) (g.Memory T) T,
      (∀ ω, P.w ω = s.tapeWeight l pool u ω.val) ∧
      (∀ t ω, P.hist t ω = g.past t ω.val) ∧
      (∀ t < T, ∀ σ : g.Memory T, ∀ F : g.Leaf → ℝ,
        (∑ ω with P.hist t ω = σ, P.w ω * F (g.draw t ω.val)) =
        (∑ ω with P.hist t ω = σ, P.w ω) *
          ∑ y, s.probability l pool u t σ y * F y) ∧
      (s.price l pool).Compatible (g.Q K) (s.plays l pool u) T ∧
      ∀ i, Protocol P (s.plays l pool u i) I κ (g.Q K i) := by
  obtain ⟨P, w, h, c, price, law⟩ := adaptive_law (s := s) (pool := pool)
    (l := l) a.feasible ht hi hk
  exact ⟨P, w, h, c, price a.iterates, fun i ↦ law i (a.iterates i)⟩

end Private
end
end AdaptiveFTRL.GameTree.Selection
