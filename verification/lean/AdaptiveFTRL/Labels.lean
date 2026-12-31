import AdaptiveFTRL.Tree

/-!
# Forced moves, label counts and retained stages

A pooled label is the most recent strategic action on the player's path. Before the first
choice the label has mass one. It is counted when observed, including at a stage where some
other histories already have a strategic predecessor.
-/

namespace AdaptiveFTRL.GameTree

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H : ℕ}
variable (g : GameTree N X D H)

def symbol (last : ∀ i, D i → Option (D i)) (pool : Bool) (i : Bool) (e : D i) :=
  tag (D := D) i (if pool then last i e else some e)

def widthAt (last : ∀ i, D i → Option (D i)) (pool : Bool) (i : Bool) (j : ℕ) :=
  ((g.actions i j).image (symbol last pool i)).card

/-- These are consequences of perfect recall and the normalized kernels. -/
structure Labels where
  last : ∀ i, D i → Option (D i)
  rule : ∀ i e, last i e = if 2 ≤ (g.menu i (g.own i e)).card then some e
    else (g.par i (g.own i e)).bind (last i)
  mass : ∀ i u, u ∈ g.U i → ∀ e, (last i e).elim (1 : ℝ) u = u e
  depth : ∀ i h, h < H → ∀ e ∈ g.actions i h, g.dep i (g.own i e) = h
  mono : ∀ pool i j, j+1 < H → g.widthAt last pool i j ≤ g.widthAt last pool i (j+1)
  singleton : ∀ pool i j, j < H → g.widthAt last pool i j ≤ 1 →
    ∀ e ∈ g.actions i j, last i e = none
  forced : ∀ i h, h < H →
    (∀ e, g.dep i (g.own i e) ≤ h → (g.menu i (g.own i e)).card = 1) →
    ∀ e ∈ g.actions i h, last i e = none

lemma has_labels : Nonempty g.Labels := by
  obtain ⟨L, rule, mass, depth, bounds⟩ := Foundations.LastAction.result H g.hh
    g.nodes g.up X D g.own g.obs g.act g.par g.dep g.hmenu g.hdep g.hpar g.prev g.legal
    g.perfect g.c g.kernel
  exact ⟨L, rule, mass, depth, fun p ↦ (bounds p).1,
    fun p i j hj hs ↦ (bounds p).2.2.2.2.1 i j hj (Or.inl hs),
    fun i j hj hs ↦ (bounds false).2.2.2.2.1 i j hj (Or.inr hs)⟩

def labeling := Classical.choice g.has_labels

namespace Labels
variable {g : GameTree N X D H} (l : g.Labels) (pool : Bool)

def key (i : Bool) (e : D i) := if pool then l.last i e else some e

def code (i : Bool) (e : D i) := tag (D := D) i (l.key pool i e)

def width (i : Bool) (j : ℕ) := g.widthAt l.last pool i j

lemma read_code (i : Bool) (e : D i) : l.code pool i e i = l.key pool i e :=
  read_tag _ _

lemma mass_eq (i : Bool) (u) (hu : u ∈ g.U i) (e : D i) :
    (l.code pool i e i).elim (1 : ℝ) u = u e := by
  rw [read_code, key]
  split
  · exact l.mass i u hu e
  · rfl

lemma width_le (i : Bool) (j : ℕ) : l.width pool i j ≤ (g.actions i j).card :=
  card_image_le

lemma width_plain (i : Bool) (j : ℕ) : l.width false i j = (g.actions i j).card := by
  apply card_image_of_injective
  intro e f he
  have h := congrFun he i
  simpa [symbol] using h

lemma sample_le (i : Bool) (T : ℕ) (a : ℕ → D i) :
    ((range T).image (fun t ↦ l.code pool i (a t))).card ≤ ((range T).image a).card := by
  change ((range T).image (l.code pool i ∘ a)).card ≤ _
  rw [← image_image (g := l.code pool i) (f := a)]
  exact card_image_le

lemma width_mono (i : Bool) {j k : ℕ} (hk : k < H) (h : j ≤ k) :
    l.width pool i j ≤ l.width pool i k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (l.mono pool i k hk)

lemma width_pos (i : Bool) {j : ℕ} (hj : j < H) : 0 < l.width pool i j :=
  card_pos.mpr ⟨_, mem_image.mpr ⟨_, g.move_mem i ⟨j,hj⟩ g.defaultLeaf, rfl⟩⟩

lemma singleton_mass (i : Bool) {j : ℕ} (hj : j < H) (hs : l.width pool i j ≤ 1)
    (u) (hu : u ∈ g.U i) (z) (hz : z ∈ g.nodes (j+1)) :
    u (g.act i z) = 1 := by
  rw [← l.mass i u hu (g.act i z), l.singleton pool i j hj hs _
    (mem_image.mpr ⟨z, hz, rfl⟩)]
  rfl

lemma on_path (i : Bool) (y : g.Leaf) (j : Fin H) (d : D i)
    (he : l.key pool i (g.move i j y) = some d) :
    ∃ k : Fin H, k ≤ j ∧ g.move i k y = d := by
  unfold key at he
  split at he
  · clear ‹pool = true›
    induction j using WellFounded.induction (measure (fun r : Fin H ↦ r.val)).wf with
    | h j ih =>
      rw [l.rule, g.parent_move] at he
      split at he
      · exact ⟨j, le_rfl, Option.some.inj he⟩
      split at he
      · contradiction
      · rename_i h
        let k : Fin H := ⟨j.val - 1, by omega⟩
        have hkj : k < j := show j.val - 1 < j.val by omega
        obtain ⟨r, hr, eq⟩ := ih k hkj he
        exact ⟨r, hr.trans hkj.le, eq⟩
  · exact ⟨j, le_rfl, Option.some.inj he⟩

end Labels
end
end AdaptiveFTRL.GameTree
