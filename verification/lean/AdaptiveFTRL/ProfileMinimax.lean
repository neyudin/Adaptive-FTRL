import AdaptiveFTRL.PrivateBounds

/-!
# A common minimax statement for four kinds of depth profile

The class predicate may require equality with an increasing profile or permit all smaller
profiles. Both the upper and lower bounds allow pooling, including for terminal payoffs.
The lower bound applies to the stronger full-observation learner even when its budget is zero.
-/

namespace AdaptiveFTRL.Learning

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {H T : ℕ} {terminal pool : Bool} {allowed : DepthProfile H → Prop}
variable {ε δ : ℝ} {u : DepthProfile H}

def score (u : DepthProfile H) (terminal : Bool) (p : Bool × Fin H) :=
  if terminal && p.2.val+1 ≠ H then 0 else (u p.1 p.2 - 1) * (remaining p.2)^2

def difficulty (u : DepthProfile H) (terminal : Bool) := univ.sup (score u terminal)

def periods (H : ℕ) (terminal : Bool) := if terminal then 1 else H

def scaleParam (u : DepthProfile H) (terminal : Bool) (ε : ℝ) :=
  max 1 ((difficulty u terminal : ℝ) / ε^2)

def profileBudget (u : DepthProfile H) (terminal : Bool) (ε δ : ℝ) :=
  Budget.coarse (periods H terminal) (scaleParam u terminal ε) δ

structure Largest (allowed : DepthProfile H → Prop) (u : DepthProfile H) : Prop where
  pos : ∀ i j, 1 ≤ u i j
  inc : ∀ i, Monotone (u i)
  own : allowed u
  cap : ∀ w, allowed w → ∀ i j, w i j ≤ u i j

variable (a : Largest allowed u)
include a

lemma Largest.terminal_eq (hh : 0 < H) :
    difficulty u true = max (u false ⟨H-1, by omega⟩ - 1) (u true ⟨H-1, by omega⟩ - 1) :=
  (Foundations.ScoreCuts.part1 H hh u a.pos a.inc true).1 rfl

lemma Largest.zero_iff (hh : 0 < H) :
    difficulty u terminal = 0 ↔ ∀ i j, u i j = 1 :=
  (Foundations.ScoreCuts.part1 H hh u a.pos a.inc terminal).2.1

lemma Largest.no_training (hh : 0 < H) (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hz : difficulty u terminal = 0) : PrivateOK H terminal pool allowed ε δ 0 := by
  refine free hh he hd hd' (Or.inl fun w hw i ↦ ?_)
  exact (a.cap w hw i _).trans_eq ((a.zero_iff hh).mp hz _ _)

theorem Largest.upper (terminal pool : Bool) (hh : 0 < H) (he : 0 < ε)
    (hd : 0 < δ) (hd' : δ < 1) :
    PrivateOK H terminal pool allowed ε δ (profileBudget u terminal ε δ) := by
  have hm : 0 < periods H terminal := by unfold periods; split <;> omega
  have hv : Budget.Valid (periods H terminal) (scaleParam u terminal ε) δ :=
    ⟨hm, le_max_left _ _, hd, hd'.le⟩
  have hb := hv.profile_suffices hd' (ε := ε) (C := difficulty u terminal) (le_max_right _ _)
  cases terminal
  · exact profile_upper hh hv.coarse_range.1 he hd hd' a.cap (Or.inl hb)
  · refine terminal_upper (B := difficulty u true) hh hv.coarse_range.1 he hd hd' ?_ (Or.inl ?_)
    · intro w hw i
      refine (a.cap _ hw _ _).trans ?_
      rw [a.terminal_eq hh]
      cases i <;> omega
    · have h1 : harmonicSum 1 = 1 := by simp [harmonicSum]
      change 8 * (gamma (confidence 1 (profileBudget u true ε δ) δ))^2 *
        (harmonicSum 1)^2 * difficulty u true / ε^2 ≤ (profileBudget u true ε δ : ℝ) at hb
      rwa [h1, one_pow, mul_one] at hb

/-- The chosen stage attains the score and is the earliest maximizer. -/
theorem Largest.lower (terminal pool : Bool) (hh : 0 < H) (he : 0 < ε)
    (hd : 0 < δ) (hd' : δ ≤ 1/8) (hp : 0 < difficulty u terminal) :
    ∃ p : Bool × Fin H, score u terminal p = difficulty u terminal ∧
      (∀ q, score u terminal q = difficulty u terminal → p.2 ≤ q.2) ∧
      (ε ≤ (remaining p.2 : ℝ)/16 → ∀ T, FullOK H terminal pool allowed ε δ T →
        (difficulty u terminal : ℝ) / (128*ε^2) * log (1/δ) ≤ (T : ℝ)) := by
  obtain ⟨v,i,h,root,mono,width,h1,hH,two,last,eq,best⟩ :=
    (Foundations.ScoreCuts.part1 H hh u a.pos a.inc terminal).2.2 hp
  let k : Fin H := ⟨h-1,by omega⟩
  have hk : k.val + 1 = h := Nat.sub_add_cancel h1
  have d : remaining k = H-h+1 := by rw [remaining]; omega
  have hu : v i h = u i k := by rw [← hk]; exact width i k
  have val : (v i h-1)*(H-h+1)^2 = difficulty u terminal := eq
  have active : (terminal && decide (k.val+1 ≠ H)) = false := by
    cases e : terminal
    · rfl
    · simp [hk, last e]
  refine ⟨(i,k), ?_, ?_, ?_⟩
  · simp only [score, active, Bool.false_eq_true, if_false, d, ← hu, val]
  · intro q hq
    have hq' := best q hq
    change k.val ≤ q.2.val
    omega
  · intro small T rule
    rw [d] at small
    have ok : allowed (fun i j ↦ v i (j.val+1)) := by
      rw [show (fun i (j : Fin H) ↦ v i (j.val+1)) = u from
        funext fun i ↦ funext (width i)]
      exact a.own
    have bound := rule.cut he hd hd' v root mono ok i h h1 hH last two small
    rw [← val, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ v i h), Nat.cast_one, Nat.cast_pow]
    exact bound

theorem profile_minimax (terminal pool : Bool) (hh : 0 < H) (he : 0 < ε)
    (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    let n := minimax H terminal pool allowed ε δ
    let B := scaleParam u terminal ε
    let L := Budget.factor (periods H terminal) B δ
    IsLeast (budgets H terminal pool allowed ε δ) n ∧
    (difficulty u terminal = 0 → n = 0) ∧
    (0 < difficulty u terminal → ∃ p : Bool × Fin H,
      score u terminal p = difficulty u terminal ∧
      (∀ q, score u terminal q = difficulty u terminal → p.2 ≤ q.2) ∧
      n ≤ profileBudget u terminal ε δ ∧
      (profileBudget u terminal ε δ : ℝ) ≤ 2^41 * B * L^6 ∧
      (ε ≤ (remaining p.2 : ℝ)/16 →
        (difficulty u terminal : ℝ) / (128*ε^2) * log (1/δ) ≤ (n : ℝ))) := by
  intro n B L
  have hd1 : δ < 1 := by linarith
  obtain ⟨least,upper⟩ := (a.upper terminal pool hh he hd hd1).least
  refine ⟨least, fun hz ↦ (a.no_training hh he hd hd1 hz).zero, fun hp ↦ ?_⟩
  obtain ⟨p,hp,best,lower⟩ := a.lower terminal pool hh he hd hd' hp
  have valid : Budget.Valid (periods H terminal) B δ :=
    ⟨by unfold periods; split <;> omega, le_max_left _ _, hd, hd1.le⟩
  have ok : PrivateOK H terminal pool allowed ε δ n := least.1
  exact ⟨p,hp,best,upper,valid.coarse_range.2.2,fun h ↦ lower h n (ok.full hh)⟩

omit a

lemma bounded (hu : ∀ i j, 1 ≤ u i j) (inc : ∀ i, Monotone (u i)) :
    Largest (fun w ↦ ∀ i j, w i j ≤ u i j) u :=
  ⟨hu,inc,fun _ _ ↦ le_rfl,fun _ h ↦ h⟩

lemma exact_profile (hu : ∀ i j, 1 ≤ u i j) (inc : ∀ i, Monotone (u i)) :
    Largest (fun w ↦ w = u) u :=
  ⟨hu,inc,rfl,fun _ h i j ↦ by rw [h]⟩

end
end AdaptiveFTRL.Learning
