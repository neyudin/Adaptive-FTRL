import AdaptiveFTRL.Recorded
import AdaptiveFTRL.Pullback
import AdaptiveFTRL.TreeTraining

/-!
# The numerical certificate on an observed game tree

All stages can use the same recorded forest. An action label need only specify
which actual action supplies its mass, if any. This proves equality with the
full-plan residual for exact and approximate iterates, even when labels are pooled.
-/

namespace AdaptiveFTRL

open Finset Real Solver
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {E : Type} [Fintype E] {k T t : ℕ} {I κ : ℝ}

omit [Fintype E] in
lemma Path.unused_coefficients {p : Path k E} (hp : ∀ h, (p h).Valid T I κ)
    (ht : t ≤ T) {i : Fin k × E}
    (no : ∀ j < t, (p i.1).pick j ≠ i.2) :
    let m := (p.prox T I κ).model t
    m.lin i = 0 ∧ m.wt i = 0 := by
  let a := p.prox T I κ
  have w (j) (hj : j ≤ t) : a.wt j i = 0 := by
    have miss : i.2 ∉ (p i.1).seen j := by
      rintro h
      obtain ⟨s,hs,eq⟩ := mem_image.mp h
      exact no s ((mem_range.mp hs).trans_le hj) eq
    change (p i.1).wt T j i.2 = 0
    rw [Stage.wt,(hp i.1).zero_of_unseen (hj.trans ht) miss]
    simp [weight]
  have l : a.cumulative t i = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    change (p i.1).est T I κ j i.2 = 0
    simp [Stage.est,Stage.d,no j (mem_range.mp hj)]
  have c : a.center t i = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have lt := mem_range.mp hj
    rw [Prox.delta,w (j+1) lt,w j lt.le,sub_self,zero_mul]
  exact ⟨show a.cumulative t i - a.center t i - a.wt t i = 0 by rw [l,c,w t le_rfl];ring,
    w t le_rfl⟩

namespace GameTree

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H : ℕ}
variable (g : GameTree N X D H)

def forest (i : Bool) : Solver.Forest (X i) (D i) :=
  ⟨g.own i,g.par i,g.dep i,g.hpar i,g.hmenu i⟩

lemma plans_eq (i : Bool) : (g.forest i).plans = g.U i := rfl

def known (i : Bool) (σ : g.Memory T) (t : ℕ) :=
  (univ.image (g.own i)).filter fun x ↦ x ∈ g.recorded i σ t

lemma known_iff (i : Bool) (σ : g.Memory T) (t : ℕ) (x : X i) :
    x ∈ g.known i σ t ↔ x ∈ g.recorded i σ t := by
  obtain ⟨e,he⟩ := g.hmenu i x
  exact mem_filter.trans ⟨fun h ↦ h.2,fun hx ↦
    ⟨mem_image.mpr ⟨e,mem_univ _,he⟩,hx⟩⟩

def record (i : Bool) (σ : g.Memory T) (t : ℕ) : (g.forest i).Record where
  seen := g.known i σ t
  closed x hx e he := by
    obtain ⟨j,hj,h⟩ := (g.known_iff _ _ _ _).mp hx
    exact (g.known_iff _ _ _ _).mpr ⟨j,hj,g.menus_closed i _ h he⟩

variable (K : Fin 2 → ℕ)
def decode (D : Bool → Type) (i : Fin 2) (e : Fin (K i) × Code D) := e.2 (i == 1)

lemma record_support (i : Fin 2) (σ : g.Memory T) (p : Path (K i) (Code D))
    (hp : ∀ h, (p h).Valid T I κ) (ht : t ≤ T)
    (keys : ∀ j < t, ∀ h e, (p h).pick j (i == 1) = some e →
      g.own (i == 1) e ∈ g.recorded (i == 1) σ t) :
    (g.record (i == 1) σ t).supported
      (((p.prox T I κ).model t).aggregate (decode K D i)) := by
  intro e he
  have z (a : Fin (K i) × Code D) (ha : a ∈ univ.filter fun a ↦ decode K D i a = some e) :
      ((p.prox T I κ).model t).lin a = 0 ∧ ((p.prox T I κ).model t).wt a = 0 := by
    apply Path.unused_coefficients hp ht
    intro j hj eq
    apply he
    apply (g.known_iff _ _ _ _).mpr
    apply keys j hj a.1
    rw [eq]
    exact (mem_filter.mp ha).2
  exact ⟨sum_eq_zero fun a ha ↦ (z a ha).1,sum_eq_zero fun a ha ↦ (z a ha).2⟩


/-- This identity requires the counter and observation recursions, but does not
require minimization. It therefore applies to the actual residual of an inexact step. -/
theorem recorded_oracle (i : Fin 2) (σ : g.Memory T) (p : Path (K i) (Code D))
    (hp : ∀ h, (p h).Valid T I κ) (ht : t ≤ T)
    (keys : ∀ j < t, ∀ h e, (p h).pick j (i == 1) = some e →
      g.own (i == 1) e ∈ g.recorded (i == 1) σ t)
    (q : D (i == 1) → ℝ) (hq : p.plan t = project D K i q) :
    let r := g.record (i == 1) σ t
    let m := ((p.prox T I κ).model t).aggregate (decode K D i)
    (p.prox T I κ).residual (g.Q K i) t =
      r.subtree.certificate (r.model m) (r.restrict q) ∧
    (IsMinOn ((p.prox T I κ).model t).val (g.Q K i) (p.plan t) ↔
      IsMinOn (r.model m).val r.subtree.plans (r.restrict q)) := by
  intro r m
  have hs := g.record_support K i σ p hp ht keys
  let a := (p.prox T I κ).model t
  have b : (p.prox T I κ).q t = Model.read (decode K D i) q := hq
  constructor
  · rw [Prox.residual,b]
    exact (a.aggregate_residual (decode K D i) (g.U (i == 1)) q).trans (r.residual hs q)
  · rw [hq]
    exact (a.aggregate_optimal (decode K D i) (g.U (i == 1)) q).trans (r.optimal hs q)

variable {g K} (s : g.Selection K) (l : g.Labels) (pool : Bool) (u : g.Strategies K T)

lemma trajectory_keys (i : Fin 2) (y : g.Tape T) (t : ℕ) :
    ∀ j < t, ∀ h e, (s.trajectory l pool u i y h).pick j (i == 1) = some e →
      g.own (i == 1) e ∈ g.recorded (i == 1) (g.past t y) t := by
  intro j hj h e eq
  rw [s.pick_eq] at eq
  obtain ⟨z,hz⟩ := s.pick_recorded l pool i h _ _ eq
  exact ⟨j,hj,z,by rw [g.past_read y hj, hz]⟩

end GameTree
end
end AdaptiveFTRL
