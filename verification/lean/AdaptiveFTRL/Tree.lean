import AdaptiveFTRL.Invariance
import AdaptiveFTRL.Foundations.LastAction
import AdaptiveFTRL.Foundations.FromTree

/-!
# Finite extensive-form games

Depths run from zero to `H`. A node at depth `j+1` records the two moves at stage `j`,
the two costs, and the realized transition. The kernel can depend on the entire history
and both moves. Perfect recall is expressed by the previous action of an information set.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

structure GameTree (N : Type) (X D : Bool → Type) [∀ i, Fintype (D i)] (H : ℕ) where
  hh : 0 < H
  nodes : ℕ → Finset N
  up : N → N
  own : ∀ i, D i → X i
  obs : ∀ i, N → X i
  act : ∀ i, N → D i
  par : ∀ i, X i → Option (D i)
  dep : ∀ i, X i → ℕ
  hmenu : ∀ i x, ∃ e, own i e = x
  hdep : ∀ i x, dep i x < H
  hpar : ∀ i x e, par i x = some e → dep i (own i e) < dep i x
  prev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t
  legal : ∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z)
  perfect : ∀ t < H, ∀ z ∈ nodes t, ∀ i,
    par i (obs i z) = if t = 0 then none else some (act i z)
  c : N → ℝ
  hc : ∀ z, 0 ≤ c z
  init : ∑ z ∈ nodes 0, c z = 1
  kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
    own false a = obs false y → own true b = obs true y →
    (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1
  cost : Bool → N → ℝ
  range_cost : ∀ i z, cost i z ∈ Set.Icc (0 : ℝ) 1
  complement : ∀ x, cost false x = 1 - cost true x
  defaultLeaf : ↥(nodes H)

/-- There is a separate alphabet for each player. The unused entry of a label is empty. -/
abbrev Code (D : Bool → Type) := ∀ i, Option (D i)

def tag {D : Bool → Type} (i : Bool) (e : Option (D i)) : Code D :=
  Function.update (fun j ↦ (none : Option (D j))) i e

@[simp] lemma read_tag {D : Bool → Type} (i : Bool) (e : Option (D i)) :
    tag (D := D) i e i = e := by simp [tag]

namespace GameTree
variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H : ℕ}
variable (g : GameTree N X D H)

abbrev Leaf := ↥(g.nodes H)

def menu (i : Bool) (x : X i) := univ.filter (fun e ↦ g.own i e = x)

def base (i : Bool) (q : D i → ℝ) (x : X i) := (g.par i x).elim (1 : ℝ) q

def U (i : Bool) := {q : D i → ℝ | (∀ e, 0 ≤ q e) ∧
  ∀ x, (∑ e ∈ g.menu i x, q e) = g.base i q x}

def behavior (i : Bool) (q : D i → ℝ) (e : D i) :=
  if g.base i q (g.own i e) = 0 then 1 / ((g.menu i (g.own i e)).card : ℝ)
  else q e / g.base i q (g.own i e)

def actions (i : Bool) (j : ℕ) := (g.nodes (j+1)).image (g.act i)

def chanceReach : ℕ → N → ℝ :=
  Nat.rec (motive := fun _ ↦ N → ℝ) g.c (fun _ prev z ↦ prev (g.up z) * g.c z)

def chance (y : g.Leaf) := g.chanceReach H y.val

def node (j : Fin H) (y : g.Leaf) := (g.up^[H-(j.val+1)]) y.val

def move (i : Bool) (j : Fin H) (y : g.Leaf) := g.act i (g.node j y)

def menus (i : Bool) (y : g.Leaf) := {x | ∃ j : Fin H, x = g.own i (g.move i j y)}

def reward (y : g.Leaf) := ∑ j : Fin H, g.cost true (g.node j y)

def payoff (u : D false → ℝ) (v : D true → ℝ) :=
  ∑ y : g.Leaf, g.chance y * u (g.act false y.val) * v (g.act true y.val) * g.reward y

def gap (u : D false → ℝ) (v : D true → ℝ) :=
  sSup ((fun q ↦ g.payoff q v) '' g.U false) - sInf (g.payoff u '' g.U true)

lemma cv (i : Bool) : Convex ℝ (g.U i) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hu.1 e)) (mul_nonneg hb (hv.1 e)), ?_⟩
  intro x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hu.2 x, hv.2 x]
  unfold base
  cases g.par i x with
  | none => simpa using hab
  | some e => rfl

lemma mass_le (i : Bool) (u : D i → ℝ) (hu : u ∈ g.U i) (e : D i) : u e ≤ 1 := by
  induction e using WellFounded.induction (measure (fun a ↦ g.dep i (g.own i a))).wf with
  | h e ih =>
    have mem : e ∈ g.menu i (g.own i e) := by simp [menu]
    have h : u e ≤ ∑ j ∈ g.menu i (g.own i e), u j :=
      single_le_sum (fun a _ ↦ hu.1 a) mem
    rw [hu.2] at h
    refine h.trans ?_
    unfold base
    cases he : g.par i (g.own i e) with
    | none => exact le_rfl
    | some a => exact ih a (g.hpar i _ _ he)

lemma cp (i : Bool) : IsCompact (g.U i) := by
  have cont (x) : Continuous (fun u ↦ g.base i u x) := by
    unfold base
    cases g.par i x with
    | none => exact continuous_const
    | some a => exact continuous_apply a
  have closed : IsClosed (g.U i) := by
    unfold U
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter
      (isClosed_iInter fun x ↦ isClosed_eq
        (continuous_finsetSum _ (fun e _ ↦ continuous_apply e)) (cont x))
  exact (isCompact_Icc (a := (0 : D i → ℝ)) (b := (1 : D i → ℝ))).of_isClosed_subset
    closed (fun u hu ↦ ⟨hu.1, g.mass_le i u hu⟩)

lemma up_mem (y : g.Leaf) {k : ℕ} (hk : k ≤ H) :
    (g.up^[k]) y.val ∈ g.nodes (H-k) := by
  induction k with
  | zero => exact y.property
  | succ k ih =>
    have h := ih (by omega)
    rw [Function.iterate_succ_apply']
    exact g.prev _ (by omega) _ (by rw [show H - (k+1) + 1 = H-k by omega]; exact h)

lemma node_mem (j : Fin H) (y : g.Leaf) : g.node j y ∈ g.nodes (j.val+1) := by
  have h := g.up_mem y (Nat.sub_le H (j.val+1))
  rwa [Nat.sub_sub_self j.isLt] at h

lemma move_mem (i : Bool) (j : Fin H) (y : g.Leaf) : g.move i j y ∈ g.actions i j.val :=
  mem_image.mpr ⟨_, g.node_mem j y, rfl⟩

lemma parent_move (i : Bool) (j : Fin H) (y : g.Leaf) :
    g.par i (g.own i (g.move i j y)) =
      if j.val = 0 then none else some (g.move i ⟨j.val-1, by omega⟩ y) := by
  rw [move, g.legal j.val j.isLt _ (g.node_mem j y) i,
    g.perfect _ j.isLt _ (g.prev _ j.isLt _ (g.node_mem j y))]
  split_ifs with h
  · rfl
  · have he : H - (j.val - 1 + 1) = H - (j.val + 1) + 1 := by omega
    simp only [move, node, he, Function.iterate_succ_apply']

lemma recorded_parent (i : Bool) (y : g.Leaf) {x : X i} (hx : x ∈ g.menus i y)
    {e : D i} (he : g.par i x = some e) : ∃ j, g.move i j y = e := by
  obtain ⟨j, rfl⟩ := hx
  rw [g.parent_move] at he
  split at he
  · contradiction
  · exact ⟨_, Option.some.inj he⟩

lemma menus_closed (i : Bool) (y : g.Leaf) {x : X i} (hx : x ∈ g.menus i y)
    {e : D i} (he : g.par i x = some e) : g.own i e ∈ g.menus i y := by
  obtain ⟨j,rfl⟩ := g.recorded_parent i y hx he
  exact ⟨j,rfl⟩

end GameTree
end
end AdaptiveFTRL
