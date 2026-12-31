import AdaptiveFTRL.Entropy

/-!
# Proximal FTRL with signed weight increments

The potential at state `t` uses precisely the losses in `range t`. A certificate is any upper
bound on the first-order residual. The exact update has a zero certificate. For inexact steps
the telescope charges one certificate per state, including the final comparison state.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

structure Prox (D : Type) where
  c : ℝ
  q : ℕ → D → ℝ
  loss : ℕ → D → ℝ
  wt : ℕ → D → ℝ

namespace Prox
variable {D : Type} [Fintype D] (p : Prox D)

def delta (t : ℕ) (e : D) := p.wt (t+1) e - p.wt t e

def cumulative (t : ℕ) (e : D) := ∑ j ∈ range t, p.loss j e

def center (t : ℕ) (e : D) := ∑ j ∈ range t, p.delta j e * log (p.q j e + p.c)

def constant (t : ℕ) := ∑ e, ∑ j ∈ range t,
  p.delta j e * (p.q j e - p.c * log (p.q j e + p.c))

def model (t : ℕ) : Model D where
  c := p.c
  lin e := p.cumulative t e - p.center t e - p.wt t e
  wt := p.wt t

def objective (t : ℕ) (x : D → ℝ) :=
  ∑ j ∈ range t, ∑ e, (x e * p.loss j e + p.delta j e * divergence p.c (x e) (p.q j e))

def charge (u : D → ℝ) (t : ℕ) (e : D) :=
  max (p.delta t e) 0 * divergence p.c (u e) (p.q t e) +
    (p.q t e + p.c) * p.loss t e ^ 2 / (2 * p.wt (t+1) e)

structure Valid (T : ℕ) (Q : Set (D → ℝ)) : Prop where
  hc : 0 < p.c
  nonneg : ∀ x ∈ Q, ∀ e, 0 ≤ x e
  feasible : ∀ t ≤ T, p.q t ∈ Q
  init : ∀ e, p.wt 0 e = 0
  hw : ∀ t ≤ T, ∀ e, 0 ≤ p.wt t e
  hl : ∀ t < T, ∀ e, 0 ≤ p.loss t e
  visit : ∀ t < T, ∀ e, 0 < p.loss t e → 0 < p.wt (t+1) e

def Certificate (T : ℕ) (Q : Set (D → ℝ)) (ρ : ℕ → ℝ) :=
  ∀ t ≤ T, ∀ x ∈ Q, (p.model t).dual (p.q t) x ≤ ρ t

def Optimal (T : ℕ) (Q : Set (D → ℝ)) :=
  ∀ t ≤ T, IsMinOn (p.objective t) Q (p.q t)

def residual (Q : Set (D → ℝ)) (t : ℕ) := (p.model t).residual Q (p.q t)

lemma objective_zero (x : D → ℝ) : p.objective 0 x = 0 := by simp [objective]

lemma objective_step (t : ℕ) (x : D → ℝ) :
    p.objective (t+1) x = p.objective t x +
      ∑ e, (x e * p.loss t e + p.delta t e * divergence p.c (x e) (p.q t e)) :=
  sum_range_succ _ _

lemma expansion (init : ∀ e, p.wt 0 e = 0) (t : ℕ) (x : D → ℝ) :
    p.objective t x = (p.model t).val x + p.constant t := by
  have hw (e : D) : ∑ j ∈ range t, p.delta j e = p.wt t e := by
    unfold delta
    rw [sum_range_sub (fun j ↦ p.wt j e), init, sub_zero]
  rw [objective, sum_comm]
  simp only [model, Model.val, constant, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [← hw e, cumulative, center, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul, sum_mul,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold divergence
  ring

variable {p} {T t : ℕ} {Q : Set (D → ℝ)} {x u : D → ℝ} {ρ : ℕ → ℝ}

namespace Valid
variable (a : p.Valid T Q)
include a

omit [Fintype D] in
lemma domain (t : ℕ) : Q ⊆ (p.model t).domain :=
  fun _ h e ↦ add_pos_of_nonneg_of_pos (a.nonneg _ h e) a.hc

lemma convex (h : t ≤ T) (hQ : Convex ℝ Q) : ConvexOn ℝ Q (p.objective t) := by
  have hc := (Model.convex (m := p.model t) (a.hw _ h)).subset (a.domain t) hQ
  refine ⟨hQ, ?_⟩
  intro x hx y hy a' b ha hb hab
  simp only [p.expansion a.init, smul_eq_mul]
  have hh := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hh
  linarith only [hh, congrArg (fun z : ℝ ↦ z * p.constant t) hab]

lemma smooth (t : ℕ) {n : WithTop ℕ∞} (hx : x ∈ Q) : ContDiffAt ℝ n (p.objective t) x := by
  rw [show p.objective t = fun x ↦ (p.model t).val x + p.constant t from
    funext (p.expansion a.init t)]
  exact (Model.smooth (a.domain t hx)).add contDiffAt_const

lemma exact_certificate (hQ : Convex ℝ Q) (hopt : p.Optimal T Q) :
    p.Certificate T Q (fun _ ↦ 0) := by
  intro t h x hx
  have hmin : IsMinOn (p.model t).val Q (p.q t) := by
    intro y hy
    simpa only [p.expansion a.init, add_le_add_iff_right] using hopt t h hy
  exact Model.optimal_dual hQ (a.domain _ (a.feasible _ h)) (a.feasible _ h) hmin hx

omit a in
lemma residual_certificate (hQ : IsCompact Q) : p.Certificate T Q (p.residual Q) := by
  intro t ht x hx
  exact ((p.model t).residual_max _ hQ ⟨x, hx⟩).2 (Set.mem_image_of_mem _ hx)

lemma lower (cert : p.Certificate T Q ρ) (h : t ≤ T) (hx : x ∈ Q) :
    p.objective t (p.q t) - ρ t + ∑ e, p.wt t e * divergence p.c (x e) (p.q t e) ≤
      p.objective t x := by
  rw [p.expansion a.init, p.expansion a.init]
  have hh := (p.model t).expand (p.q t) x
  change (p.model t).val x - (p.model t).val (p.q t) =
    -(p.model t).dual (p.q t) x + ∑ e, p.wt t e * divergence p.c (x e) (p.q t e) at hh
  linarith only [hh, cert t h x hx]

lemma compare (cert : p.Certificate T Q ρ) (h : t ≤ T) (hx : x ∈ Q) :
    p.objective t (p.q t) ≤ p.objective t x + ρ t := by
  have hb : 0 ≤ ∑ e, p.wt t e * divergence p.c (x e) (p.q t e) :=
    sum_nonneg fun e _ ↦ mul_nonneg (a.hw _ h e)
      (divergence_nn (a.domain t hx e) (a.domain t (a.feasible _ h) e))
  linarith only [a.lower cert h hx, hb]

lemma step (cert : p.Certificate T Q ρ) (h : t < T) (hu : u ∈ Q) :
    ∑ e, (p.q t e - u e) * p.loss t e ≤
      (p.objective (t+1) (p.q (t+1)) - p.objective t (p.q t)) -
      (p.objective (t+1) u - p.objective t u) + ρ t + ∑ e, p.charge u t e := by
  have h1 := a.lower cert h.le (a.feasible _ h)
  have hx := a.domain t (a.feasible _ h)
  have hv := a.domain t (a.feasible _ h.le)
  have hsum : ∑ e, (p.q t e - u e) * p.loss t e ≤
      (∑ e, p.wt t e * divergence p.c (p.q (t+1) e) (p.q t e)) +
      (∑ e, (p.q (t+1) e * p.loss t e +
        p.delta t e * divergence p.c (p.q (t+1) e) (p.q t e))) -
      (∑ e, (u e * p.loss t e + p.delta t e * divergence p.c (u e) (p.q t e))) +
        ∑ e, p.charge u t e := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    have hs := scalar_stability (c := p.c) (hx e) (hv e) (a.hl _ h e)
      (a.hw _ h e) (a.visit _ h e)
    have hd := mul_le_mul_of_nonneg_right (le_max_left (p.delta t e) 0)
      (divergence_nn (c := p.c) (a.domain t hu e) (hv e))
    unfold charge
    unfold delta at hd ⊢
    linarith only [hs, hd]
  rw [p.objective_step, p.objective_step]
  linarith only [hsum, h1]

/-- Signed-increment FTRL. A zero certificate recovers the exact update. The last state
is needed for the comparison, although no loss is observed there. -/
theorem proximal (cert : p.Certificate T Q ρ) (hu : u ∈ Q) :
    (∑ t ∈ range T, ∑ e, (p.q t e - u e) * p.loss t e) ≤
      (∑ t ∈ range T, ∑ e, p.charge u t e) + ∑ t ∈ range (T+1), ρ t := by
  have hs := sum_le_sum (s := range T) fun t ht ↦ a.step cert (mem_range.mp ht) hu
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib,
    sum_range_sub (fun t ↦ p.objective t (p.q t)), sum_range_sub (fun t ↦ p.objective t u),
    p.objective_zero, p.objective_zero] at hs
  rw [sum_range_succ]
  linarith only [hs, a.compare cert le_rfl hu]

theorem proximal_exact (hQ : Convex ℝ Q) (hopt : p.Optimal T Q) (hu : u ∈ Q) :
    (∑ t ∈ range T, ∑ e, (p.q t e - u e) * p.loss t e) ≤
      ∑ t ∈ range T, ∑ e, p.charge u t e := by
  simpa using a.proximal (a.exact_certificate hQ hopt) hu

theorem proximal_residual (hQ : IsCompact Q) (hu : u ∈ Q) :
    (∑ t ∈ range T, ∑ e, (p.q t e - u e) * p.loss t e) ≤
      (∑ t ∈ range T, ∑ e, p.charge u t e) + ∑ t ∈ range (T+1), p.residual Q t :=
  a.proximal (residual_certificate hQ) hu

end Valid
end Prox
end
end AdaptiveFTRL
