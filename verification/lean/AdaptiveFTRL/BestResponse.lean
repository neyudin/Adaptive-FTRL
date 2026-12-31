import AdaptiveFTRL.SparseOracle
import AdaptiveFTRL.PayoffRange

/-!
# Pure best responses in a finite game

For each action the coefficient in the deviation objective is a sum over
leaves with that last action. A call to the linear oracle of Appendix G
then gives the best response used in Appendix F. No assumption on the
support of the opponent's plan is needed.
-/

namespace AdaptiveFTRL.GameTree

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H : ℕ}
variable (g : GameTree N X D H)

/-- Group terms in a linear deviation payoff by the last action. -/
def coefficients (i : Bool) (w : g.Leaf → ℝ) (e : D i) :=
  ∑ y, if e = g.act i y.val then w y else 0

lemma regroup (i : Bool) (w : g.Leaf → ℝ) (u : D i → ℝ) :
    ∑ e, u e * g.coefficients i w e = ∑ y : g.Leaf, u (g.act i y.val) * w y := by
  simp only [coefficients, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp

/-- A pure realization plan can be implemented by choosing one action at
each menu. Choices at zero incoming mass do not affect any leaf. -/
def Pure (i : Bool) (u : D i → ℝ) : Prop :=
  u ∈ g.U i ∧ ∀ e, u e = 0 ∨ u e = 1

lemma pure_min (i : Bool) (c : D i → ℝ) :
    ∃ u, g.Pure i u ∧ IsMinOn (fun v ↦ ∑ e, v e * c e) (g.U i) u := by
  let _ : Fintype (X i) := Fintype.ofSurjective (g.own i) (g.hmenu i)
  let f := g.forest i
  exact ⟨f.greedy c, ⟨f.greedy_plan c, f.pure_choice c⟩, f.greedy_optimal c⟩


/-- For any pair of strategies both unilateral best responses can be
taken pure, even if either original strategy assigns zero mass to a prefix. -/
theorem pure_responses (u : D false → ℝ) (v : D true → ℝ) :
    ∃ x y, g.Pure false x ∧ g.Pure true y ∧
      IsMaxOn (fun a ↦ g.payoff a v) (g.U false) x ∧
      IsMinOn (g.payoff u) (g.U true) y ∧
      g.gap u v = g.payoff x v - g.payoff u y := by
  let row := fun z : g.Leaf ↦ -(g.chance z * v (g.act true z.val) * g.reward z)
  let col := fun z : g.Leaf ↦ g.chance z * u (g.act false z.val) * g.reward z
  obtain ⟨x, hx, bx⟩ := g.pure_min false (g.coefficients false row)
  obtain ⟨y, hy, by'⟩ := g.pure_min true (g.coefficients true col)
  have eqx a : ∑ e, a e * g.coefficients false row e = -g.payoff a v := by
    rw [g.regroup, payoff, ← sum_neg_distrib]
    apply sum_congr rfl
    intro z _
    dsimp only [row]
    ring
  have eqy b : ∑ e, b e * g.coefficients true col e = g.payoff u b := by
    rw [g.regroup, payoff]
    apply sum_congr rfl
    intro z _
    dsimp only [col]
    ring
  have rx : IsMaxOn (fun a ↦ g.payoff a v) (g.U false) x := by
    intro a ha
    exact neg_le_neg_iff.mp ((eqx x).symm.le.trans ((bx ha).trans (eqx a).le))
  have ry : IsMinOn (g.payoff u) (g.U true) y := by
    intro b hb
    exact (eqy y).symm.le.trans ((by' hb).trans (eqy b).le)
  refine ⟨x, y, hx, hy, rx, ry, ?_⟩
  have rmax : IsGreatest ((fun a ↦ g.payoff a v) '' g.U false) (g.payoff x v) := by
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact rx ha
  have rmin : IsLeast (g.payoff u '' g.U true) (g.payoff u y) := by
    refine ⟨⟨y, hy.1, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact ry hb
  rw [gap, rmax.csSup_eq, rmin.csInf_eq]


lemma pure_selector {i : Bool} {u : D i → ℝ} (h : g.Pure i u) :
    ∃ a : X i → D i, (∀ x, a x ∈ g.menu i x) ∧
      ∀ e, u e = if e = a (g.own i e) then g.base i u (g.own i e) else 0 := by
  have localChoice (x : X i) : ∃ e ∈ g.menu i x, ∀ b ∈ g.menu i x,
      u b = if b = e then g.base i u x else 0 := by
    have total := h.1.2 x
    have pos := h.1.1
    by_cases zero : g.base i u x = 0
    · obtain ⟨e,he⟩ := g.hmenu i x
      refine ⟨e, by simp [menu, he], fun b hb ↦ ?_⟩
      have zb := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ pos j)).mp (total.trans zero) b hb
      simp [zb, zero]
    obtain ⟨e,he,ne⟩ := exists_ne_zero_of_sum_ne_zero (total.trans_ne zero)
    have one := (h.2 e).resolve_left ne
    have base_one : g.base i u x = 1 := by
      unfold base at zero ⊢
      cases hp : g.par i x with
      | none => rfl
      | some b =>
        rw [hp] at zero
        exact (h.2 b).resolve_left zero
    have rem : ∑ j ∈ (g.menu i x).erase e, u j = 0 := by
      have eq := (add_sum_erase _ u he).trans (total.trans base_one)
      exact add_left_cancel (eq.trans (by rw [one, add_zero] : (1 : ℝ) = u e + 0))
    refine ⟨e,he,fun b hb ↦ ?_⟩
    split
    · subst b
      exact one.trans base_one.symm
    · rename_i neq
      exact (sum_eq_zero_iff_of_nonneg (fun j _ ↦ pos j)).mp rem b
        (mem_erase.mpr ⟨neq,hb⟩)
  choose a ha act using localChoice
  exact ⟨a, ha, fun e ↦ act _ e (by simp [menu])⟩


theorem gap_iff_pure (u : D false → ℝ) (v : D true → ℝ) (ε : ℝ) :
    g.gap u v ≤ ε ↔
      ∀ x y, g.Pure false x → g.Pure true y →
        (g.payoff x v - g.payoff u v) + (g.payoff u v - g.payoff u y) ≤ ε := by
  obtain ⟨x,y,hx,hy,rx,ry,eq⟩ := g.pure_responses u v
  rw [eq]
  refine ⟨fun he a b ha hb ↦ ?_, fun h ↦ ?_⟩
  · rw [sub_add_sub_cancel]
    exact (sub_le_sub (rx ha.1) (ry hb.1)).trans he
  · simpa only [sub_add_sub_cancel] using h x y hx hy

theorem gap_zero_iff {u v} (hu : u ∈ g.U false) (hv : v ∈ g.U true) :
    g.gap u v = 0 ↔ IsMaxOn (fun a ↦ g.payoff a v) (g.U false) u ∧
      IsMinOn (g.payoff u) (g.U true) v := by
  obtain ⟨x,y,hx,hy,rx,ry,eq⟩ := g.pure_responses u v
  rw [eq, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun a ha ↦ (rx ha).trans (h.le.trans (ry hv)),
      fun b hb ↦ (rx hu).trans (h.le.trans (ry hb))⟩
  · rintro ⟨p,q⟩
    exact le_antisymm ((p hx.1).trans (q hy.1)) ((ry hv).trans (rx hu))

end
end AdaptiveFTRL.GameTree
