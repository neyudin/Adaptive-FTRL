import AdaptiveFTRL.Proximal
import AdaptiveFTRL.Bias
import AdaptiveFTRL.Azuma

/-!
# One player's regret

This file links the pathwise update, the signed-increment result and the sampling law. The
stage index can be restricted to the retained stages. The comparator may be chosen after
seeing the entire path.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Plan (K : ℕ) (E : Type) := Fin K × E → ℝ

abbrev Path (K : ℕ) (E : Type) := Fin K → Stage E

namespace Path
variable {K : ℕ} {E : Type} [Fintype E] (s : Path K E) (T : ℕ) (I κ : ℝ)

def plan (t : ℕ) : Plan K E := fun e ↦ (s e.1).q t e.2

def losses (t : ℕ) : Plan K E := fun e ↦ (s e.1).ell t e.2

def prox : Prox (Fin K × E) where
  c := shift T I
  q := s.plan
  loss t e := (s e.1).est T I κ t e.2
  wt t e := (s e.1).wt T t e.2

def cost (t : ℕ) (u : Plan K E) := ∑ h, ∑ e, u (h,e) * (s h).ell t e

def regret (u : Plan K E) :=
  ∑ t ∈ range T, ∑ h, ∑ e, ((s h).q t e - u (h,e)) * (s h).ell t e

def worst (Q : Set (Plan K E)) := sSup (s.regret T '' Q)

def bound (b : ℕ → ℝ) := ∑ h, b ((s h).count T)

def average := ∑ t : Fin T, (T : ℝ)⁻¹ • s.plan t.val

/-- Box and mass identities are required for each feasible plan. Neither the opponent's
policy in a later episode nor the selected minimizer has to be fixed in advance. -/
structure Admissible (Q : Set (Plan K E)) : Prop where
  ht : 0 < T
  hi : 0 < I
  valid : ∀ h, (s h).Valid T I κ
  balance : ∀ u ∈ Q, ∀ h, (s h).Balanced T (fun e ↦ u (h,e))
  feasible : ∀ t ≤ T, s.plan t ∈ Q

lemma regret_eq (u : Plan K E) :
    s.regret T u = ∑ t ∈ range T, (s.cost t (s.plan t) - s.cost t u) := by
  simp only [cost, plan, regret, sub_mul, sum_sub_distrib]

/-- The four summands in the estimation-error decomposition, before any inequalities. -/
lemma decomposition (t : ℕ) (u : Plan K E) :
    (∑ h, ∑ e, ((s h).q t e - u (h,e)) * (s h).ell t e) =
      (∑ i, ((s.prox T I κ).q t i - u i) * (s.prox T I κ).loss t i) +
      fluctuation s t + (∑ h, ∑ e, (s h).removed T I κ t e) +
      ∑ h, ∑ e, (s h).comparator T I κ (fun e ↦ u (h,e)) t e := by
  have hs : ∀ h, ∑ e, (s h).signal false t e = (s h).z t := by intro h; simp [Stage.signal]
  rw [Fintype.sum_prod_type, fluctuation]
  simp only [prox, plan, Stage.removed, Stage.comparator, sub_mul, mul_sub, sum_sub_distrib, hs]
  ring

variable {s T I κ} {Q : Set (Plan K E)} {u : Plan K E} {ρ : ℕ → ℝ}

namespace Admissible
variable (a : s.Admissible T I κ Q)
include a

lemma played (h : Fin K) (t : ℕ) (ht : t ≤ T) : (s h).Balanced T ((s h).q t) :=
  a.balance _ (a.feasible t ht) h

lemma proximal : (s.prox T I κ).Valid T Q where
  hc := shift_pos a.ht a.hi
  nonneg _ hu i := ((a.balance _ hu i.1).box i.2).1
  feasible := a.feasible
  init i := (a.valid i.1).wt_zero i.2
  hw _ ht i := (a.valid i.1).wt_nn ht i.2
  hl _ ht i := ((a.valid i.1).est_bounds ht i.2).1
  visit _ ht i := (a.valid i.1).wt_pos ht

lemma trivial (hu : u ∈ Q) : s.regret T u ≤ K * (T : ℝ) := by
  rw [regret_eq]
  calc
    _ ≤ ∑ _t ∈ range T, ∑ _h : Fin K, (1 : ℝ) := by
      refine sum_le_sum fun t ht ↦ ?_
      have h := mem_range.mp ht
      rw [cost, cost, ← sum_sub_distrib]
      refine sum_le_sum fun j _ ↦ ?_
      have hu' := a.balance _ hu j
      have h1 : 0 ≤ ∑ e, u (j, e) * (s j).ell t e :=
        sum_nonneg fun e _ ↦ mul_nonneg (hu'.box e).1 ((a.valid j).hv _ h e).1
      exact (sub_le_self _ h1).trans ((a.valid j).predicted _ h (a.played j _ h.le)).2
    _ = _ := by simp [mul_comm]

lemma attainment (hQ : IsCompact Q) :
    ∃ u ∈ Q, IsGreatest (s.regret T '' Q) (s.regret T u) ∧ s.worst T Q = s.regret T u := by
  have hc : Continuous (s.regret T) := by unfold regret; fun_prop
  obtain ⟨v, hv, hm⟩ := hQ.exists_isMaxOn ⟨_, a.feasible T le_rfl⟩ hc.continuousOn
  have hh : IsGreatest (s.regret T '' Q) (s.regret T v) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hm hx
  exact ⟨v, hv, hh, hh.csSup_eq⟩

lemma charge_total (clean : Regular s T I κ) (hu : u ∈ Q) :
    (∑ t ∈ range T, ∑ h, ∑ e, (s h).charge T I κ (fun e ↦ u (h,e)) t e) +
      (∑ t ∈ range T, fluctuation s t) ≤ s.bound T (generalBound T I κ) := by
  rw [sum_comm (s := range T)]
  refine (add_le_add le_rfl clean.2).trans ?_
  have hk : K * √((T : ℝ) * I / 2) = ∑ _h : Fin K, √((T : ℝ) * I / 2) := by simp
  rw [hk, ← sum_add_distrib]
  exact sum_le_sum fun j _ ↦ (a.valid j).charge_bound (clean.1 j)
    (a.balance _ hu j) (fun t ht ↦ a.played j t ht.le)

theorem general (clean : Regular s T I κ) (cert : (s.prox T I κ).Certificate T Q ρ)
    (hu : u ∈ Q) :
    s.regret T u ≤ s.bound T (generalBound T I κ) + ∑ t ∈ range (T+1), ρ t := by
  have hp := a.proximal.proximal cert hu
  have hs := a.charge_total clean hu
  have hd : s.regret T u = ∑ t ∈ range T,
      ((∑ i, ((s.prox T I κ).q t i - u i) * (s.prox T I κ).loss t i) +
      fluctuation s t + (∑ h, ∑ e, (s h).removed T I κ t e) +
      ∑ h, ∑ e, (s h).comparator T I κ (fun e ↦ u (h,e)) t e) :=
    sum_congr rfl fun t _ ↦ s.decomposition T I κ t u
  have he (t : ℕ) : ∑ i, (s.prox T I κ).charge u t i =
      ∑ h, ∑ e, ((s h).penalty T I (fun e ↦ u (h,e)) t e + (s h).stability T I κ t e) := by
    rw [Fintype.sum_prod_type]
    rfl
  simp only [he, Stage.charge, sum_add_distrib] at hp hs hd
  linarith only [hp, hs, hd]

theorem exact_general (clean : Regular s T I κ) (hQ : Convex ℝ Q)
    (hopt : (s.prox T I κ).Optimal T Q) (hu : u ∈ Q) :
    s.regret T u ≤ s.bound T (generalBound T I κ) := by
  simpa using a.general clean (a.proximal.exact_certificate hQ hopt) hu

theorem approximate (clean : Regular s T I κ) (hQ : IsCompact Q) (hu : u ∈ Q) :
    s.regret T u ≤ s.bound T (generalBound T I κ) +
      ∑ t ∈ range (T+1), (s.prox T I κ).residual Q t :=
  a.general clean (Prox.Valid.residual_certificate hQ) hu

end Admissible
end Path

variable {Ω S E : Type} [Fintype Ω] [Fintype E] {K T : ℕ}

/-- The protocol separates the sampling assumptions from the optimization certificate.
It does not impose independence across stages or require an oblivious opponent. -/
structure Protocol (P : History Ω S T) (x : Ω → Path K E) (I κ : ℝ)
    (Q : Set (Plan K E)) : Prop where
  ht : 0 < T
  hi : 0 < I
  law : ∀ h, Stage.Sampling P (fun ω ↦ x ω h) I κ
  balance : ∀ ω u, u ∈ Q → ∀ h, (x ω h).Balanced T (fun e ↦ u (h,e))
  feasible : ∀ ω t, t ≤ T → (x ω).plan t ∈ Q

namespace Protocol

variable {P : History Ω S T} {x : Ω → Path K E} {I κ : ℝ} {Q : Set (Plan K E)}
variable (a : Protocol P x I κ Q)
include a

lemma path (ω : Ω) : (x ω).Admissible T I κ Q where
  ht := a.ht
  hi := a.hi
  valid j := (a.law j).valid ω
  balance := a.balance ω
  feasible := a.feasible ω

variable [Fintype S] {H : ℕ}

lemma failure_bound (hk : K ≤ H) :
    P.prob (fun ω ↦ ¬ Regular (x ω) T I κ) ≤ failure H T I :=
  regular_failure hk a.ht a.hi a.law (fun ω j t ht ↦ (a.path ω).played j t ht.le)

lemma high_probability (hk : K ≤ H) {A : Ω → Prop}
    (h : ∀ ω, Regular (x ω) T I κ → A ω) :
    1 - failure H T I ≤ P.prob A := by
  have hh := a.failure_bound hk
  rw [P.prob_not] at hh
  exact le_trans (by linarith : 1 - failure H T I ≤ P.prob (fun ω ↦ Regular (x ω) T I κ))
    (P.prob_mono h)

/-- Regret for every positive exploration parameter, simultaneously for all comparators. -/
theorem general (hk : K ≤ H) (hQ : Convex ℝ Q)
    (opt : ∀ ω, ((x ω).prox T I κ).Optimal T Q) :
    1 - failure H T I ≤ P.prob (fun ω ↦
      (x ω).worst T Q ≤ (x ω).bound T (generalBound T I κ)) := by
  refine a.high_probability hk fun ω clean ↦ ?_
  refine csSup_le (Set.Nonempty.image _ ⟨_, a.feasible ω T le_rfl⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact (a.path ω).exact_general clean hQ (opt ω) hu

theorem residual (hk : K ≤ H) (hQ : IsCompact Q) :
    1 - failure H T I ≤ P.prob (fun ω ↦
      (x ω).worst T Q ≤ (x ω).bound T (generalBound T I κ) +
        ∑ t ∈ range (T+1), ((x ω).prox T I κ).residual Q t) := by
  refine a.high_probability hk fun ω clean ↦ ?_
  refine csSup_le (Set.Nonempty.image _ ⟨_, a.feasible ω T le_rfl⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact (a.path ω).approximate clean hQ hu

end Protocol
end
end AdaptiveFTRL
