import AdaptiveFTRL.Restarts
import AdaptiveFTRL.ActiveBounds

/-!
# Stopping with one public bit per player and epoch

The theorem instantiates the product experiment with the actual private learners on the
same unknown tree. The reported gap is computed on each selected epoch's full average plans.
-/

namespace AdaptiveFTRL.Epoch

open Finset Real GameTree
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H : ℕ}
variable {g : GameTree N X D H} {l : g.Labels} {pool : Bool} {name : ∀ i, D i → A}
variable {δ ε : ℝ}

abbrev Trials (l : g.Labels) (pool : Bool) (name : ∀ i, D i → A) (δ : ℝ) :=
  ∀ j, g.allStages.Run l pool name (length j) H (risk δ j) 1

theorem trials_exist (l : g.Labels) (pool : Bool) (name : ∀ i, D i → A)
    (hn : ∀ i, Function.Injective (name i)) (hd : 0 < δ) (hd' : δ < 1) :
    Nonempty (Trials l pool name δ) :=
  ⟨fun j ↦ Classical.choice (g.allStages.run_exists l pool name hn (length_pos j) g.hh
    (fun _ ↦ le_rfl) (risk_pos hd j) (risk_lt hd' j) one_pos)⟩

variable (a : Trials l pool name δ)

abbrev Sample (j : ℕ) := (a j).Ω

def prob (j : ℕ) := (a j).P.w

def counts (j : ℕ) : Sample a j → Fin 2 → Fin H → ℕ := (a j).counts

def regrets (j : ℕ) := (a j).regret

def gap (j : ℕ) := (a j).gap

lemma qualified (j : ℕ) : 1 - risk δ j ≤ (a j).P.prob (Qualifies δ (counts a) (regrets a) j) := by
  refine (a j).trained.regret.trans ((a j).P.prob_mono fun ω h i ↦ ?_)
  rw [test, bound_eq (length_pos j)]
  exact div_le_div_of_nonneg_right (h.2.1 i) (by positivity)

lemma risk_bound (j : ℕ) :
    (∑ x, if ¬ Qualifies δ (counts a) (regrets a) j x then prob a j x else 0) ≤ risk δ j := by
  have he := (a j).P.prob_not (Qualifies δ (counts a) (regrets a) j)
  have hb : (a j).P.prob (fun x ↦ ¬ Qualifies δ (counts a) (regrets a) j x) ≤ risk δ j :=
    by linarith only [he, qualified a j]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hb
  intro x _
  by_cases h : Qualifies δ (counts a) (regrets a) j x <;> simp [prob, h]

theorem readiness (hd : 0 < δ) (hd' : δ < 1) (he : 0 < ε) :
    ∃ J, Ready δ ε (g.allStages.width l pool) J ∧
      (∀ j < J, ¬ Ready δ ε (g.allStages.width l pool) j) ∧
      ProductLaw (prob a) J ∧
      ∃ stop : Sequence (Sample a) J → Fin (J+1),
        Stops δ ε (counts a) stop ∧
        (∑ ω, if ε < gap a (stop ω).val (ω (stop ω)) then joint (prob a) ω else 0) ≤ δ := by
  obtain ⟨J,hJ,firstJ⟩ := first g.hh hd hd' he (g.allStages.width l pool)
  have law := product (prob a) (fun j x ↦ ((a j).P.pos x).le) (fun j ↦ (a j).P.norm) J
  obtain ⟨stop,hstop⟩ := stops g.hh hd hd' hJ (counts a) (fun j ↦ (a j).count_bound)
  exact ⟨J,hJ,firstJ,law,stop,hstop,selected_accuracy hd law hstop (regrets a) (gap a)
    (fun j ↦ (a j).identity) (risk_bound a)⟩

end
end AdaptiveFTRL.Epoch
