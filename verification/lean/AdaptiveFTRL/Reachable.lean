import AdaptiveFTRL.PayoffRange
import AdaptiveFTRL.Foundations.RadiusUpper

/-!
# Reachable actions

A finite description of a game may include chance outcomes of probability zero. Keep all
action coordinates and the full flow constraints, but restrict the history at every level
to the positive support of chance. The resulting tree counts exactly the actions reachable
under some pair of strategies. Pruning preserves the payoff of every plan pair.
-/

namespace AdaptiveFTRL.GameTree

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H : ℕ}
variable (g : GameTree N X D H)

def live (t : ℕ) := (g.nodes t).filter (fun z ↦ 0 < g.chanceReach t z)

def pathLaw (q : ∀ i, D i → ℝ) : ℕ → N → ℝ :=
  Nat.rec (motive := fun _ ↦ N → ℝ) g.c (fun _ prev z ↦
    prev (g.up z) * g.behavior false (q false) (g.act false z) *
      g.behavior true (q true) (g.act true z) * g.c z)

theorem reachable_iff {t : ℕ} (ht : t ≤ H) {z : N} (hz : z ∈ g.nodes t) :
    z ∈ g.live t ↔
      ∃ q : ∀ i, D i → ℝ, (∀ i, q i ∈ g.U i) ∧ 0 < g.pathLaw q t z := by
  let E (i : Bool) := ∑ j : Fin H, ((g.live (j.val+1)).image (g.act i)).card
  have h := Foundations.RadiusUpper.part1 H g.nodes g.up X D g.own g.obs g.act g.par
    g.dep g.hmenu g.hdep g.hpar g.prev g.legal g.perfect g.c g.hc g.init g.kernel
    (g.cost true) (g.range_cost true) E (fun i ↦ Nat.le_add_left (E i) H)
  rw [live, mem_filter, and_iff_right hz]
  exact h.1 t ht z hz

lemma chance_nn (t : ℕ) (z : N) : 0 ≤ g.chanceReach t z := by
  induction t generalizing z with
  | zero => exact g.hc z
  | succ t ih => exact mul_nonneg (ih (g.up z)) (g.hc z)

lemma live_prev {t : ℕ} (ht : t < H) {z : N} (hz : z ∈ g.live (t+1)) :
    g.up z ∈ g.live t := by
  obtain ⟨hz,hp⟩ := mem_filter.mp hz
  change 0 < g.chanceReach t (g.up z) * g.c z at hp
  exact mem_filter.mpr ⟨g.prev t ht z hz, pos_of_mul_pos_left hp (g.hc z)⟩

lemma live_init : ∑ z ∈ g.live 0, g.c z = 1 := by
  rw [← g.init]
  apply sum_subset (filter_subset _ _)
  intro z hz no
  exact (g.hc z).eq_or_lt.resolve_right (fun h ↦ no (mem_filter.mpr ⟨hz,h⟩)) |>.symm

lemma live_kernel (t : ℕ) (ht : t < H) (y : N) (hy : y ∈ g.live t)
    (a : D false) (b : D true) (ha : g.own false a = g.obs false y)
    (hb : g.own true b = g.obs true y) :
    (∑ z ∈ g.live (t+1) with g.up z = y ∧ g.act false z = a ∧ g.act true z = b, g.c z) = 1 := by
  obtain ⟨hy,hp⟩ := mem_filter.mp hy
  rw [← g.kernel t ht y hy a b ha hb]
  apply sum_subset (filter_subset_filter _ (filter_subset _ _))
  intro z hz no
  obtain ⟨hz,act⟩ := mem_filter.mp hz
  refine le_antisymm (le_of_not_gt fun h ↦ no (mem_filter.mpr ⟨?_,act⟩)) (g.hc _)
  refine mem_filter.mpr ⟨hz, ?_⟩
  change 0 < g.chanceReach t (g.up z) * g.c z
  rw [act.1]
  exact mul_pos hp h

lemma live_nonempty {t : ℕ} (ht : t ≤ H) : (g.live t).Nonempty := by
  induction t with
  | zero =>
    by_contra h
    have e := g.live_init
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at e
    exact zero_ne_one e
  | succ t ih =>
    obtain ⟨y,hy⟩ := ih (by omega)
    obtain ⟨a,ha⟩ := g.hmenu false (g.obs false y)
    obtain ⟨b,hb⟩ := g.hmenu true (g.obs true y)
    have e := g.live_kernel t ht y hy a b ha hb
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, filter_empty, sum_empty] at e
    exact zero_ne_one e

def prune : GameTree N X D H where
  hh := g.hh
  nodes := g.live
  up := g.up
  own := g.own
  obs := g.obs
  act := g.act
  par := g.par
  dep := g.dep
  hmenu := g.hmenu
  hdep := g.hdep
  hpar := g.hpar
  prev := fun _ ht _ hz ↦ g.live_prev ht hz
  legal := fun t ht z hz ↦ g.legal t ht z (mem_filter.mp hz).1
  perfect := fun t ht z hz ↦ g.perfect t ht z (mem_filter.mp hz).1
  c := g.c
  hc := g.hc
  init := g.live_init
  kernel := g.live_kernel
  cost := g.cost
  range_cost := g.range_cost
  complement := g.complement
  defaultLeaf := ⟨_, (g.live_nonempty le_rfl).choose_spec⟩

theorem prune_actions (i : Bool) (j : Fin H) (e : D i) :
    e ∈ g.prune.actions i j.val ↔
    ∃ z ∈ g.nodes (j.val+1), g.act i z = e ∧
      ∃ q : ∀ b, D b → ℝ, (∀ b, q b ∈ g.U b) ∧ 0 < g.pathLaw q (j.val+1) z := by
  change e ∈ (g.live (j.val+1)).image (g.act i) ↔ _
  rw [mem_image]
  constructor
  · rintro ⟨z,hz,he⟩
    have h := (mem_filter.mp hz).1
    exact ⟨z,h,he,(g.reachable_iff j.isLt h).mp hz⟩
  · rintro ⟨z,hz,he,hq⟩
    exact ⟨z,(g.reachable_iff j.isLt hz).mpr hq,he⟩

def includeLeaf (y : g.prune.Leaf) : g.Leaf := ⟨y.val,(mem_filter.mp y.property).1⟩

lemma injective_leaf : Function.Injective g.includeLeaf :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : g.Leaf ↦ z.val) h)

lemma supported_leaf (y : g.Leaf) :
    y ∈ Set.range g.includeLeaf ↔ 0 < g.chance y := by
  constructor
  · rintro ⟨z,rfl⟩
    exact (mem_filter.mp z.property).2
  · intro h
    exact ⟨⟨y.val,mem_filter.mpr ⟨y.property,h⟩⟩,rfl⟩

lemma zero_outside (y : g.Leaf) (h : y ∉ Set.range g.includeLeaf) : g.chance y = 0 :=
  le_antisymm (le_of_not_gt fun hp ↦ h ((g.supported_leaf y).mpr hp)) (g.chance_nn _ _)

lemma prune_payoff (u : D false → ℝ) (v : D true → ℝ) :
    g.prune.payoff u v = g.payoff u v := by
  refine Fintype.sum_of_injective _ g.injective_leaf _ _ ?_ (fun _ ↦ rfl)
  intro y hy
  rw [g.zero_outside y hy]
  simp

theorem prune_gap (u : D false → ℝ) (v : D true → ℝ) :
    g.prune.gap u v = g.gap u v := by
  simp only [gap, show g.prune.payoff = g.payoff from funext fun a ↦ funext (g.prune_payoff a)]
  rfl

variable {T : ℕ}

def includeTape (y : g.prune.Tape T) : g.Tape T := g.includeLeaf ∘ y

lemma injective_tape : Function.Injective (g.includeTape (T := T)) :=
  fun _ _ h ↦ funext fun j ↦ g.injective_leaf (congrFun h j)

lemma excluded_tape (x : g.Tape T) (h : x ∉ Set.range g.includeTape) :
    ∃ t : Fin T, g.chance (x t) = 0 := by
  by_contra! hn
  have hs : ∀ t, x t ∈ Set.range g.includeLeaf := fun t ↦
    by_contra fun h ↦ hn t (g.zero_outside (x t) h)
  choose y hy using hs
  exact h ⟨y,funext hy⟩

/-- An adaptive learner may choose a different plan on every past history. The function
F can be the indicator of any test of the transcript, including the output gap. -/
theorem prune_law (q : Fin T → g.Memory T → ∀ i, D i → ℝ) (F : g.Tape T → ℝ) :
    (∑ y : g.prune.Tape T, F (g.includeTape y) * ∏ t : Fin T,
      let u := q t (g.past t.val (g.includeTape y))
      g.prune.leafLaw (u false) (u true) (y t)) =
    ∑ x : g.Tape T, F x * ∏ t : Fin T,
      let u := q t (g.past t.val x)
      g.leafLaw (u false) (u true) (x t) := by
  refine Fintype.sum_of_injective _ g.injective_tape _ _ ?_ (fun _ ↦ rfl)
  intro x hx
  obtain ⟨t,ht⟩ := g.excluded_tape x hx
  apply mul_eq_zero_of_right
  exact prod_eq_zero (mem_univ t) (by simp [leafLaw,ht])

end
end AdaptiveFTRL.GameTree
