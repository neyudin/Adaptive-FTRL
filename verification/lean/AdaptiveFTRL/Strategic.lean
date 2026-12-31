import AdaptiveFTRL.Restriction

/-!
# Regret on the retained stages

The restricted paths are used only to evaluate the probability bound. All reported regrets
and the gap are for the original paths.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {E Z Ω S : Type} [Fintype E] [Fintype Z] [Fintype Ω] [Fintype S]
variable {H T : ℕ} {I κ δ A B : ℝ} {K L : Fin 2 → ℕ}
variable {Q : Feasible K E} {P : History Ω S T} {x : Plays Ω K E} {J : Payoff K E Z}

abbrev Indices (K L : Fin 2 → ℕ) := (i : Fin 2) → Fin (L i) → Fin (K i)

def extract (x : Plays Ω K E) (f : Indices K L) : Plays Ω L E :=
  fun i ω ↦ (x i ω).take (f i)

def StrategicBounds (J : Payoff K E Z) (Q : Feasible K E) (x : Plays Ω K E)
    (f : Indices K L) (T : ℕ) (A B : ℝ) (ω : Ω) :=
  (∀ i, (x i ω).worst T (Q i) ≤ (extract x f i ω).bound T
    (fun v ↦ A * √((T : ℝ) * v) + B * v)) ∧
  (T : ℝ) * J.averageGap Q x T ω = ∑ i, (x i ω).worst T (Q i) ∧
  J.averageGap Q x T ω ≤ (observed (extract x f) T ω).gapBound T A B

theorem Training.restrict (a : Training P J Q x H δ κ)
    {f : Indices K L} (fixed : ∀ i ω, (x i ω).Fixed T (Q i) (f i))
    (hl : ∀ i, L i ≤ H)
    (g : Guarantee T (confidence H T δ) κ (fun v ↦ A * √((T : ℝ) * v) + B * v)) :
    1 - δ ≤ P.prob (StrategicBounds J Q x f T A B) := by
  let U : Feasible L E := fun i ↦ Plan.take (f i) '' Q i
  have p : ∀ i, Protocol P (extract x f i) (confidence H T δ) κ (U i) :=
    fun i ↦ (a.protocol i).take (f i)
  refine (joint_probability a.hh a.ht a.hd hl p).trans (P.prob_mono ?_)
  intro ω good
  have eq := (a.pay.online_to_batch a.ht ω fun i t h ↦ (a.protocol i).feasible ω t h.le).2
  have hr (i : Fin 2) : (x i ω).worst T (Q i) ≤ (extract x f i ω).bound T
      (fun v ↦ A * √((T : ℝ) * v) + B * v) := by
    have h := (a.protocol i).path ω
    rw [← (fixed i ω).worst h]
    refine csSup_le (Set.Nonempty.image _ ⟨_, (p i).feasible ω T le_rfl⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ((p i).path ω).rate_exact g (good i) (Plan.convex_take (f i) (a.pay.cv i))
      ((fixed i ω).optimal h (a.opt i ω)) hu
  refine ⟨hr, eq, ?_⟩
  rw [← pair_bound_eq _ _ a.ht, le_div_iff₀ (by exact_mod_cast a.ht : 0 < (T : ℝ)),
    mul_comm, eq]
  exact sum_le_sum fun i _ ↦ hr i

end
end AdaptiveFTRL
