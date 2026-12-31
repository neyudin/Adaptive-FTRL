import AdaptiveFTRL.Regret

/-!
# Restricting the analysis to stages with a choice

A fixed initial segment of stages can be omitted in the proof even when its length is
unknown to the learner. Only the mass of a reachable label has to be fixed. Unobserved
labels with variable mass carry zero weight and zero estimated loss.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {E Ω S : Type} [Fintype E] [Fintype Ω] {H k T : ℕ} {I κ : ℝ}
variable {Q : Set (Plan H E)} {P : History Ω S T} {x : Ω → Path H E}

def Plan.take (f : Fin k → Fin H) (u : Plan H E) : Plan k E :=
  fun e ↦ u (f e.1, e.2)

def Path.take (f : Fin k → Fin H) (s : Path H E) : Path k E := s ∘ f

omit [Fintype E] in
lemma Plan.convex_take (f : Fin k → Fin H) (cv : Convex ℝ Q) :
    Convex ℝ (Plan.take f '' Q) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  exact ⟨_, cv hu hv ha hb hab, rfl⟩

lemma Protocol.take (a : Protocol P x I κ Q) (f : Fin k → Fin H) :
    Protocol P (fun ω ↦ (x ω).take f) I κ (Plan.take f '' Q) where
  ht := a.ht
  hi := a.hi
  law j := a.law (f j)
  balance ω := by
    rintro _ ⟨u, hu, rfl⟩ j
    exact a.balance ω u hu (f j)
  feasible ω t ht := ⟨_, a.feasible ω t ht, rfl⟩

namespace Path
variable {s : Path H E} {f : Fin k → Fin H}

/-- This is a property of the realized path and the comparator set. The loss vector may
have multiple nonzero entries, including entries the player never saw. -/
structure Fixed (s : Path H E) (T : ℕ) (Q : Set (Plan H E)) (f : Fin k → Fin H) : Prop where
  inj : Function.Injective f
  pick : ∀ j ∉ Set.range f, ∀ u ∈ Q, ∀ v ∈ Q, ∀ e ∈ (s j).seen T, u (j,e) = v (j,e)
  loss : ∀ j ∉ Set.range f, ∀ u ∈ Q, ∀ v ∈ Q, ∀ t < T, ∀ e, (s j).ell t e ≠ 0 → u (j,e) = v (j,e)

namespace Fixed
variable (w : Fixed s T Q f) (a : s.Admissible T I κ Q)
include w a

lemma regret {u : Plan H E} (hu : u ∈ Q) :
    (s.take f).regret T (u.take f) = s.regret T u := by
  refine sum_congr rfl fun t ht ↦ Fintype.sum_of_injective f w.inj _ _ ?_ (fun _ ↦ rfl)
  have h := mem_range.mp ht
  refine fun j hj ↦ sum_eq_zero fun e _ ↦ ?_
  by_cases he : (s j).ell t e = 0
  · rw [he, mul_zero]
  · have hq : (s j).q t e = u (j,e) :=
      w.loss j hj _ (a.feasible t h.le) u hu t h e he
    rw [hq, sub_self, zero_mul]

lemma worst :
    (s.take f).worst T (Plan.take f '' Q) = s.worst T Q := by
  unfold Path.worst
  rw [Set.image_image]
  exact congrArg sSup (Set.image_congr fun _ hu ↦ w.regret a hu)

lemma objective {u v : Plan H E} (hu : u ∈ Q) (hv : v ∈ Q) {t : ℕ} (ht : t ≤ T) :
    ((s.take f).prox T I κ).objective t (u.take f) -
      ((s.take f).prox T I κ).objective t (v.take f) =
    (s.prox T I κ).objective t u - (s.prox T I κ).objective t v := by
  unfold Prox.objective
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' := (mem_range.mp hr).trans_le ht
  simp only [Fintype.sum_prod_type, ← sum_sub_distrib]
  refine Fintype.sum_of_injective f w.inj _ _ ?_ (fun _ ↦ rfl)
  refine fun j hj ↦ sum_eq_zero fun e _ ↦ ?_
  by_cases he : e ∈ (s j).seen T
  · rw [w.pick j hj u hu v hv e he, sub_self]
  · have hne : (s j).pick r ≠ e :=
      fun h ↦ he (mem_image.mpr ⟨r, mem_range.mpr hr', h⟩)
    have hz : ∀ m ≤ T, (s j).wt T m e = 0 := by
      intro m hm
      simp [Stage.wt, (a.valid j).zero_of_unseen hm (fun h ↦ he ((s j).seen_mono hm h)), weight]
    simp [prox, Prox.delta, hz _ hr', hz _ hr'.le, Stage.est, Stage.d, hne]

lemma optimal (o : (s.prox T I κ).Optimal T Q) :
    ((s.take f).prox T I κ).Optimal T (Plan.take f '' Q) := by
  intro t ht
  rintro _ ⟨u, hu, rfl⟩
  exact sub_nonpos.mp ((w.objective a (a.feasible t ht) hu ht).trans_le
    (sub_nonpos.mpr (o t ht hu)))

end Fixed
end Path
end
end AdaptiveFTRL
