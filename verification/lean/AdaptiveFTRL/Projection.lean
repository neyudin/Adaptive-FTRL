import AdaptiveFTRL.Labels

/-!
# Projection to the retained stages

The objective may depend on all stages or just the terminal payoff. The full realization-plan
constraints remain in force. Projection is affine, including the constant readout for a history
before the first strategic move.
-/

namespace AdaptiveFTRL.GameTree

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H : ℕ}
variable {K : Fin 2 → ℕ} (g : GameTree N X D H)

structure Selection (K : Fin 2 → ℕ) where
  atStage : (i : Fin 2) → Fin (K i) → Fin H
  inj : ∀ i, Function.Injective (atStage i)
  final : ∀ i, ∃ h, (atStage i h).val + 1 = H
  inactive : ∀ i (j : Fin H), (∀ h, atStage i h ≠ j) →
    (∃ z, ∀ x ∈ g.nodes (j.val+1), g.cost (i == 1) x = z) ∨
    (∀ u ∈ g.U (i == 1), ∀ v ∈ g.U (i == 1), ∀ x ∈ g.nodes (j.val+1),
      u (g.act (i == 1) x) = v (g.act (i == 1) x))

def allStages : g.Selection (fun _ ↦ H) where
  atStage _ := id
  inj _ := Function.injective_id
  final _ := ⟨⟨H-1, by have := g.hh; omega⟩, Nat.sub_add_cancel g.hh⟩
  inactive _ j h := (h j rfl).elim

def Terminal := ∀ j, j+1 < H → ∃ z, ∀ x ∈ g.nodes (j+1), g.cost true x = z

def terminal (h : g.Terminal) : g.Selection (fun _ ↦ 1) where
  atStage _ _ := ⟨H-1, by have := g.hh; omega⟩
  inj _ := Function.injective_of_subsingleton _
  final _ := ⟨0, Nat.sub_add_cancel g.hh⟩
  inactive i j miss := by
    have hh : j.val+1 < H := by
      by_contra! hle
      exact miss 0 (Fin.ext (show H-1 = j.val by omega))
    obtain ⟨z, hz⟩ := h j.val hh
    left
    cases he : (i == 1) with
    | true => exact ⟨z, hz⟩
    | false => exact ⟨1-z, fun x hx ↦ by rw [g.complement, hz x hx]⟩

/-- Coordinates for the analysis include unused labels. They make no contribution to the
sparse objective. -/
def project (D : Bool → Type) (K : Fin 2 → ℕ) (i : Fin 2) (u : D (i == 1) → ℝ) :
    Plan (K i) (Code D) := fun e ↦ (e.2 (i == 1)).elim (1 : ℝ) u

def Q (K : Fin 2 → ℕ) : Feasible K (Code D) :=
  fun i ↦ project D K i '' g.U (i == 1)

lemma project_box (K : Fin 2 → ℕ) (i : Fin 2) (u) (hu : u ∈ g.U (i == 1)) (e) :
    project D K i u e ∈ Set.Icc (0 : ℝ) 1 := by
  unfold project
  cases e.2 (i == 1) with
  | none => simp
  | some d => exact ⟨hu.1 d, g.mass_le _ _ hu d⟩

lemma cv_Q (K : Fin 2 → ℕ) (i : Fin 2) : Convex ℝ (g.Q K i) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  refine ⟨_, g.cv (i == 1) hu hv ha hb hab, ?_⟩
  funext e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, project]
  cases e.2 (i == 1) with
  | none => simpa using hab.symm
  | some d => rfl

lemma cp_Q (K : Fin 2 → ℕ) (i : Fin 2) : IsCompact (g.Q K i) := by
  apply (g.cp (i == 1)).image
  apply continuous_pi
  intro e
  unfold project
  cases e.2 (i == 1) with
  | none => exact continuous_const
  | some d => exact continuous_apply d

namespace Selection
variable {g} (s : g.Selection K) (l : g.Labels) (pool : Bool)

include s in
lemma size (i : Fin 2) : K i ≤ H := by
  simpa using Fintype.card_le_of_injective _ (s.inj i)

def label (i : Fin 2) (_h : Fin (K i)) (z : N) :=
  l.code pool (i == 1) (g.act (i == 1) z)

def pick (i : Fin 2) (h : Fin (K i)) (y : g.Leaf) :=
  label l pool i h (g.node (s.atStage i h) y)

def loss (i : Fin 2) (h : Fin (K i)) (y : g.Leaf) :=
  g.cost (i == 1) (g.node (s.atStage i h) y)

def ix (i : Fin 2) (y : g.Leaf) :=
  some ((s.final i).choose, l.code pool (i == 1) (g.act (i == 1) y.val))

def price : Payoff K (Code D) g.Leaf where
  ix := s.ix l pool
  chance := g.chance
  reward := g.reward

lemma ix_mass (i : Fin 2) (u) (hu : u ∈ g.U (i == 1)) (y : g.Leaf) :
    (s.ix l pool i y).elim (1 : ℝ) (project D K i u) = u (g.act (i == 1) y.val) :=
  l.mass_eq pool _ _ hu _

lemma pick_recorded (i : Fin 2) (h : Fin (K i)) (y : g.Leaf) (e)
    (he : s.pick l pool i h y (i == 1) = some e) :
    ∃ j, g.move (i == 1) j y = e := by
  unfold pick label at he
  rw [l.read_code] at he
  obtain ⟨j, _, hh⟩ := l.on_path pool (i == 1) y (s.atStage i h) e he
  exact ⟨j, hh⟩

lemma gap_eq {T : ℕ} (ht : 0 < T) (p : ∀ i, Fin T → D i → ℝ)
    (hf : ∀ i t, p i t ∈ g.U i) :
    let avg := fun i ↦ ∑ t : Fin T, (T : ℝ)⁻¹ • project D K i (p (i == 1) t)
    let full := fun i ↦ ∑ t : Fin T, (T : ℝ)⁻¹ • p i t
    (s.price l pool).gap (g.Q K) (avg 0) (avg 1) = g.gap (full false) (full true) :=
  Foundations.FullGap.result T ht K D g.U (project D K) (s.ix l pool)
    (fun i y ↦ g.act i y.val) (s.ix_mass l pool) g.chance g.reward p hf

end Selection
end
end AdaptiveFTRL.GameTree
