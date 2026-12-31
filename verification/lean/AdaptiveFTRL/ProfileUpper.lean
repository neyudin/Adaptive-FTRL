import AdaptiveFTRL.ActiveBounds
import AdaptiveFTRL.DepthProfile

/-!
# Upper bounds for bounded and exact depth profiles

The same event controls both regrets. The profile bounds enter only after the trajectories
have been generated. The case of a zero profile score is a statement about every pair of
feasible strategies, and needs no training run.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T m : ℕ}
variable {K : Fin 2 → ℕ} {g : GameTree N X D H}
variable {l : g.Labels} {pool : Bool} {name : ∀ i, D i → A}
variable {δ ε : ℝ} {u : DepthProfile H}

lemma Widths.two_roots {v : Widths K} {c : ℝ}
    (h : ∀ i, ∑ j, √(v i j : ℝ) ≤ c) : v.roots^2 ≤ 4 * c^2 := by
  have he : v.roots ≤ 2 * c := by
    rw [roots, Fin.sum_univ_two, two_mul]
    exact add_le_add (h 0) (h 1)
  exact (pow_le_pow_left₀ v.roots_nn he 2).trans_eq (by ring)

namespace GameTree

def Labels.profile (l : g.Labels) (pool : Bool) : DepthProfile H :=
  fun i h ↦ l.width pool i h.val

lemma Labels.profile_mono (l : g.Labels) (pool : Bool) (i : Bool) :
    Monotone (l.profile pool i) :=
  fun _ k h ↦ l.width_mono pool i k.isLt h

lemma Labels.profile_pos (l : g.Labels) (pool : Bool) (i : Bool) (j : Fin H) :
    1 ≤ l.profile pool i j := l.width_pos pool i j.isLt

lemma gap_zero_of_singleton (l : g.Labels) (pool : Bool)
    (hs : ∀ i, l.width pool i (H - 1) ≤ 1) {q v} (hq : q ∈ g.U false) (hv : v ∈ g.U true) :
    g.gap q v = 0 := by
  have hm (i : Bool) (x) (h : x ∈ g.U i) (y : g.Leaf) : x (g.act i y.val) = 1 :=
    l.singleton_mass pool i (Nat.sub_lt g.hh one_pos) (hs i) x h y.val
      (by rw [show H-1+1 = H by have := g.hh; omega]; exact y.property)
  have left : (fun b ↦ g.payoff b v) '' g.U false = {g.payoff q v} := by
    ext t
    constructor
    · rintro ⟨b,hb,rfl⟩
      apply Set.mem_singleton_iff.mpr
      exact sum_congr rfl fun y _ ↦ by rw [hm _ _ hb y, hm _ _ hq y]
    · rintro rfl
      exact ⟨q,hq,rfl⟩
  have right : g.payoff q '' g.U true = {g.payoff q v} := by
    ext t
    constructor
    · rintro ⟨b,hb,rfl⟩
      apply Set.mem_singleton_iff.mpr
      exact sum_congr rfl fun y _ ↦ by rw [hm _ _ hb y, hm _ _ hv y]
    · rintro rfl
      exact ⟨v,hv,rfl⟩
  rw [gap, left, right, csSup_singleton, csInf_singleton, sub_self]

theorem zero_score (hu : ∀ i j, l.profile pool i j ≤ u i j) (hz : u.phi = 0)
    {q v} (hq : q ∈ g.U false) (hv : v ∈ g.U true) : g.gap q v = 0 := by
  have he := (u.phi_zero fun i j ↦ (l.profile_pos pool i j).trans (hu i j)).mp hz
  apply gap_zero_of_singleton l pool _ hq hv
  exact fun i ↦ (hu i ⟨H-1, Nat.sub_lt g.hh one_pos⟩).trans_eq (he _ _)

namespace Selection
variable {s : g.Selection K}

def depth (s : g.Selection K) (i : Fin 2) (j : Fin (s.sizeActive i)) :=
  s.atStage i (s.retained i j)

lemma depth_inj (s : g.Selection K) (i : Fin 2) : Function.Injective (s.depth i) :=
  (s.inj i).comp (s.retained_inj i)

namespace Run
variable (a : s.Run l pool name T m δ 1)

lemma roots_profile (hu : ∀ i j, l.profile pool i j ≤ u i j) (ω : a.Ω) :
    (a.activeCounts ω).roots^2 ≤ 8 * (harmonicSum H)^2 * (u.phi : ℝ) := by
  refine (Widths.two_roots (c := harmonicSum H * √(2 * (u.phi : ℝ))) ?_).trans_eq ?_
  · intro i
    apply sum_harmonic (s.depth_inj i) _ (by positivity)
    intro j
    exact u.local_bound (i == 1) (s.depth i j)
      ((s.retained_two l pool i j).trans (hu _ _)) ((a.active_bound ω i j).trans (hu _ _))
  · rw [mul_pow, sq_sqrt (by positivity)]
    ring

/-- Both budget conditions in the depth-profile theorem. -/
theorem profile (hu : ∀ i j, l.profile pool i j ≤ u i j) (he : 0 < ε)
    (hb : 8 * (gamma (confidence m T δ))^2 * (harmonicSum H)^2 * u.phi / ε^2 ≤ T ∨
      (ε ≤ 30 ∧ 16000 * (confidence m T δ)^2 * (harmonicSum H)^2 * u.phi / ε^2 ≤ T)) :
    a.accurate ε := by
  apply a.of_roots he (a.roots_profile hu)
  rcases hb with h|⟨h,hb⟩
  · left
    convert h using 1
    ring
  · refine Or.inr ⟨h, ?_⟩
    convert hb using 1
    ring

/-- The two player-specific maxima may occur at different stages. -/
theorem every_budget (hu : ∀ i j, l.profile pool i j ≤ u i j) :
    1 - δ ≤ a.P.prob (fun ω ↦ ∀ i, a.regret ω i ≤
      gamma (confidence m T δ) * harmonicSum H * u.envelope T (i == 1)) := by
  refine a.strategic.trans (a.P.prob_mono fun ω h i ↦ (a.strategic_gamma h i).trans ?_)
  have hi := a.trained.I_lower.1
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold gamma; positivity)
  apply sum_harmonic (s.depth_inj i) _ (u.envelope_nn _ _)
  intro j
  exact u.envelope_bound (i == 1) (s.depth i j)
    ((s.retained_two l pool i j).trans (hu _ _)) ((a.active_bound ω i j).trans (hu _ _))
    (a.active_budget ω i j)

end Run
end Selection
end GameTree
end
end AdaptiveFTRL
