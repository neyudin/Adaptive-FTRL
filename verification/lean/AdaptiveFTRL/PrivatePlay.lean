import AdaptiveFTRL.Projection

/-!
# A decision rule fixed before the game

A memory is used to index all possible observation prefixes in the proof. The rule itself
receives the recorded menus, sampled labels and observed stage losses. Its objective is
expressed in visible names. The full tree supplies a mathematical extension of the rule.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000

/-- One common selector for every finite completion of a named record. -/
def selector (A : Type) := Classical.choose (Named.learner (A := A))

namespace GameTree
variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T : ℕ}
variable {K : Fin 2 → ℕ} (g : GameTree N X D H)

abbrev Memory (T : ℕ) := Fin T → Option g.Leaf

abbrev Tape (T : ℕ) := Fin T → g.Leaf

def read (σ : g.Memory T) (t : ℕ) := if h : t < T then (σ ⟨t,h⟩).getD g.defaultLeaf
  else g.defaultLeaf

def past (t : ℕ) (y : g.Tape T) : g.Memory T :=
  fun j ↦ if j.val < t then some (y j) else none

def draw (t : ℕ) (y : g.Tape T) := if h : t < T then y ⟨t,h⟩ else g.defaultLeaf

lemma past_read (y : g.Tape T) {j t : ℕ} (hj : j < t) :
    g.read (g.past t y) j = g.draw j y := by
  unfold read draw
  split <;> simp [past, hj]

def recorded (i : Bool) (σ : g.Memory T) (t : ℕ) :=
  {x | ∃ j < t, x ∈ g.menus i (g.read σ j)}

def info (i : Bool) (name : D i → A) (σ : g.Memory T) (t : ℕ) : Named.View A :=
  (fun x ↦ ((g.par i x).map name, (g.menu i x).image name)) '' g.recorded i σ t

/-- The counters for a given player are indexed by retained stage and label. -/
structure Local (K T : ℕ) (i : Bool) where
  policy : g.Memory T → ℕ → D i → ℝ
  counter : g.Memory T → ℕ → Plan K (Code D)

namespace Selection

variable {g} (s : g.Selection K) (l : g.Labels) (pool : Bool) (i : Fin 2)

def action (σ : g.Memory T) (t : ℕ) (h : Fin (K i)) := s.pick l pool i h (g.read σ t)

def observedLoss (σ : g.Memory T) (t : ℕ) (h : Fin (K i)) := s.loss i h (g.read σ t)

def same (σ τ : g.Memory T) (t : ℕ) :=
  ∀ j < t, g.menus (i == 1) (g.read σ j) = g.menus (i == 1) (g.read τ j) ∧
    s.action l pool i σ j = s.action l pool i τ j ∧
    s.observedLoss i σ j = s.observedLoss i τ j

variable (a : g.Local (K i) T (i == 1))

/-- True conditional means do not enter the optimization. They are inserted when constructing
the path law. -/
def localPath (σ : g.Memory T) : Path (K i) (Code D) := fun h ↦
  { pick := fun t ↦ s.action l pool i σ t h
    q := fun t e ↦ project D K i (a.policy σ t) (h,e)
    p := 0
    ell := 0
    z := fun t ↦ s.observedLoss i σ t h
    n := fun t e ↦ a.counter σ t (h,e) }

def sparse (I κ : ℝ) (name : D (i == 1) → A) (σ : g.Memory T) (t : ℕ) (y : A → ℝ) :=
  let p := (s.localPath l pool i a σ).prox T I κ
  ∑ j ∈ range t, ∑ e : Fin (K i) × Code D
      with ∃ r < j+1, s.action l pool i σ r e.1 = e.2,
    let v := (e.2 (i == 1)).elim (1 : ℝ) (fun d ↦ y (name d))
    v * p.loss j e + p.delta j e * divergence p.c v (p.q j e)

def unused (σ : g.Memory T) (t : ℕ) (e : D (i == 1)) :=
  ∀ r < t, ∀ j, g.move (i == 1) j (g.read σ r) ≠ e

structure Implements (I κ : ℝ) (name : D (i == 1) → A) : Prop where
  init : ∀ σ e, a.counter σ 0 e = 0
  update : ∀ σ t h e, a.counter σ (t+1) (h,e) =
    a.counter σ t (h,e) + (s.localPath l pool i a σ h).d T I κ t e
  feasible : ∀ σ t, t ≤ T → a.policy σ t ∈ g.U (i == 1)
  optimal : ∀ σ, ((s.localPath l pool i a σ).prox T I κ).Optimal T (g.Q K i)
  known : ∀ σ t, t ≤ T → ∀ e, g.own (i == 1) e ∈ g.recorded (i == 1) σ t →
    a.policy σ t e = selector A (g.info (i == 1) name σ t) (s.sparse l pool i a I κ name σ t) (name e)
  uniform : ∀ σ t, t ≤ T → ∀ e, g.own (i == 1) e ∉ g.recorded (i == 1) σ t →
    a.policy σ t e = g.base (i == 1) (a.policy σ t) (g.own (i == 1) e) /
      (g.menu (i == 1) (g.own (i == 1) e)).card
  ties : ∀ σ t, t ≤ T → ∀ e f, g.own (i == 1) e = g.own (i == 1) f →
    unused i σ t e → unused i σ t f → a.policy σ t e = a.policy σ t f
  causal : ∀ σ τ t, s.same l pool i σ τ t →
    a.policy σ t = a.policy τ t ∧ a.counter σ t = a.counter τ t

set_option maxHeartbeats 3000000 in
theorem exists_local (name : D (i == 1) → A) (hn : Function.Injective name)
    (ht : 0 < T) {I : ℝ} (hi : 0 < I) (κ : ℝ) :
    ∃ a : g.Local (K i) T (i == 1), s.Implements l pool i a I κ name := by
  have hclosed : ∀ (σ : g.Memory T) (t : ℕ) x, x ∈ g.menus (i == 1) (g.read σ t) →
      ∀ e, g.par (i == 1) x = some e → g.own (i == 1) e ∈ g.menus (i == 1) (g.read σ t) :=
    fun σ t _ hx _ he ↦ g.menus_closed _ _ hx he
  have hseen : ∀ (σ : g.Memory T) t h e, s.action l pool i σ t h (i == 1) = some e →
      g.own (i == 1) e ∈ g.menus (i == 1) (g.read σ t) := by
    intro σ t h e he
    obtain ⟨j, rfl⟩ := s.pick_recorded l pool i h (g.read σ t) e he
    exact ⟨j, rfl⟩
  obtain ⟨plans, n, init, update, ok, causal⟩ :=
    Classical.choose_spec (Named.learner (A := A)) name hn H (g.own (i == 1)) (g.par (i == 1))
      (g.dep (i == 1)) (g.hmenu (i == 1)) (g.hdep (i == 1)) (g.hpar (i == 1)) (K i) T I κ ht hi
      (fun σ t ↦ g.menus (i == 1) (g.read σ t)) hclosed (s.action l pool i)
      (s.observedLoss i) (fun e ↦ e (i == 1)) hseen
  refine ⟨⟨plans, n⟩, init, fun σ t h e ↦ update σ t (h, e), fun σ t h ↦ (ok σ t h).1,
    fun σ t h u hu ↦ (ok σ t h).2.1 u hu, ?_,
    fun σ t h ↦ (ok σ t h).2.2.2.1, ?_, causal⟩
  · intro σ t h e he
    change plans σ t e = _
    rw [(ok σ t h).2.2.1 e he]
    refine congrFun (congrArg (selector A (g.info (i == 1) name σ t)) ?_) (name e)
    funext y
    unfold sparse
    refine sum_congr rfl fun j _ ↦ ?_
    refine sum_congr ?_ fun k _ ↦ ?_
    · ext k
      simp
    · rfl
  intro σ t h e f shared he hf
  by_cases hx : g.own (i == 1) e ∈ g.recorded (i == 1) σ t
  · refine (ok σ t h).2.2.2.2.2.2 e f shared hx ?_ ?_
    · rintro x ⟨j,hj,hm⟩
      constructor
      · intro hp
        obtain ⟨k,hk⟩ := g.recorded_parent _ _ hm hp
        exact he j hj k hk
      · intro hp
        obtain ⟨k,hk⟩ := g.recorded_parent _ _ hm hp
        exact hf j hj k hk
    · intro j hj k
      constructor
      · intro hh
        obtain ⟨r, hr⟩ := s.pick_recorded l pool i k (g.read σ j) e hh
        exact he j hj r hr
      · intro hh
        obtain ⟨r, hr⟩ := s.pick_recorded l pool i k (g.read σ j) f hh
        exact hf j hj r hr
  · have hx' : g.own (i == 1) f ∉ g.recorded (i == 1) σ t := by rwa [← shared]
    change plans σ t e = plans σ t f
    rw [(ok σ t h).2.2.2.1 e hx, (ok σ t h).2.2.2.1 f hx', shared]

end Selection
end GameTree
end
end AdaptiveFTRL
