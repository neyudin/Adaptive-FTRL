import Mathlib

namespace AdaptiveFTRL.Foundations.Pooling
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset

/- Proposition 5, conditional sampling for labels, on the finite histories
   used by Concentration.lean. The label map is fixed at each depth.
   hshare is equality of realization masses along forced continuations.
   For an ordinary coordinate v true is the reach coefficient and v false
   the loss coefficient. hcell is the ordinary observation law on each
   pre-episode history cell. No equality of losses across a label is needed.
   Zero-probability trajectories are omitted, so conditional normalization
   follows by cancellation on the occupied cell. The two averages below
   supply the normalized inputs of RegretInputs.lean, also at H = 0. -/
open scoped Classical in
theorem result {Ω S E A : Type*} [Fintype Ω] [Fintype E] [Fintype A]
    (w : Ω → ℝ) (hw : ∀ ω, 0 < w ω)
    (H T : ℕ) (hist : ℕ → Ω → S) (label : Fin H → E → A)
    (pick : Fin H → ℕ → Ω → E) (loss : Fin H → ℕ → Ω → ℝ)
    (v : Bool → Fin H → E → ℕ → Ω → ℝ)
    (q : Fin H → E → ℕ → Ω → ℝ) (Q : Fin H → A → ℕ → Ω → ℝ)
    (hshare : ∀ d e t, t < T → ∀ ω, q d e t ω = Q d (label d e) t ω)
    (hloss : ∀ d t, t < T → ∀ ω, loss d t ω ∈ Set.Icc (0:ℝ) 1)
    (hrecord : ∀ t < T, ∀ ω η, hist t ω = hist t η →
      ∀ r < t, hist r ω = hist r η ∧
        ∀ d, pick d r ω = pick d r η ∧ loss d r ω = loss d r η)
    (hpred : ∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ k d e,
      q d e t ω = q d e t η ∧ v k d e t ω = v k d e t η)
    (hcell : ∀ (k : Bool) d e t, t < T → ∀ σ,
      ∑ ω with hist t ω = σ, w ω *
           (if pick d t ω = e then (if k then 1 else loss d t ω) else 0) =
        ∑ ω with hist t ω = σ, w ω * (q d e t ω * v k d e t ω)) :
    let draw := fun d t ω => label d (pick d t ω)
    let V := fun k d a t ω => ∑ e with label d e = a, v k d e t ω
    let mass := fun d a t ω => if ∃ e, label d e = a then Q d a t ω else 0
    let Z := fun (k : Bool) d a t ω =>
      if draw d t ω = a then (if k then 1 else loss d t ω) else 0
    (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ r < t, hist r ω = hist r η ∧
       ∀ d, draw d r ω = draw d r η ∧ loss d r ω = loss d r η) ∧
    (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ k d a,
      mass d a t ω = mass d a t η ∧ V k d a t ω = V k d a t η) ∧
    (∀ k d a t, t < T → ∀ σ, ∑ ω with hist t ω = σ, w ω * Z k d a t ω =
       ∑ ω with hist t ω = σ, w ω * (mass d a t ω * V k d a t ω)) ∧
    (∀ k d t, t < T → ∀ ω, ∑ a, mass d a t ω * V k d a t ω =
       ∑ e, q d e t ω * v k d e t ω) ∧
    (∀ d t, t < T → ∀ ω, (∑ a, mass d a t ω * V true d a t ω) = 1 ∧
       (∑ a, mass d a t ω * V false d a t ω) ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ t < T, ∀ ω,
       1 - (∑ d, ∑ a, Z false d a t ω) / H = 1 - (∑ d, loss d t ω) / H ∧
       1 - (∑ d, ∑ a, mass d a t ω * V false d a t ω) / H =
       1 - (∑ d, ∑ e, q d e t ω * v false d e t ω) / H) ∧
    ∀ ω d t, ((range t).image fun r => draw d r ω).card ≤
         ((range t).image fun r => pick d r ω).card := by
  classical
  intro draw V mass Z
  have share (d e t) (ht : t < T) (ω) : mass d (label d e) t ω = q d e t ω := by
    rw [hshare d e t ht ω]
    exact if_pos ⟨e,rfl⟩
  have pred (t) (ht : t < T) (ω η) (h : hist t ω = hist t η) (k d a) :
      mass d a t ω = mass d a t η ∧ V k d a t ω = V k d a t η := by
    constructor
    · by_cases occurs : ∃ e, label d e = a
      · obtain ⟨e,rfl⟩ := occurs
        rw [share d e t ht, share d e t ht, (hpred t ht ω η h k d e).1]
      · simp [mass,occurs]
    · exact sum_congr rfl fun e _ => (hpred t ht ω η h k d e).2
  have fiber (k d a t) (ht : t < T) (ω) :
      mass d a t ω * V k d a t ω =
        ∑ e with label d e = a, q d e t ω * v k d e t ω := by
    unfold V
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    rw [← (mem_filter.mp he).2, share d e t ht]
  have totals (k d t) (ht : t < T) (ω) :
      ∑ a, mass d a t ω * V k d a t ω = ∑ e, q d e t ω * v k d e t ω := by
    simp_rw [fiber k d _ t ht]
    exact sum_fiberwise univ (label d) _
  have cell (k d a t) (ht : t < T) (σ) :
      ∑ ω with hist t ω = σ, w ω * Z k d a t ω =
        ∑ ω with hist t ω = σ, w ω * (mass d a t ω * V k d a t ω) := by
    simp_rw [fiber k d a t ht, mul_sum]
    rw [sum_comm (s := univ.filter (fun ω => hist t ω = σ))]
    simp_rw [← hcell k d _ t ht σ]
    rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    rw [← mul_sum]
    simp [Z, draw, sum_ite_eq]
  have obs (k d t ω) : ∑ a, Z k d a t ω = if k then 1 else loss d t ω := by
    simp [Z]
  have normalize (k d t) (ht : t < T) (ω) :
      ∑ a, mass d a t ω * V k d a t ω ∈ Set.Icc (if k then (1:ℝ) else 0) 1 := by
    let B := univ.filter (fun η => hist t η = hist t ω)
    have positive : 0 < ∑ η ∈ B, w η :=
      sum_pos (fun η _ => hw η) ⟨ω,by simp [B]⟩
    have eq : (∑ η ∈ B, w η) * (∑ a, mass d a t ω * V k d a t ω) =
        ∑ η ∈ B, w η * (if k then 1 else loss d t η) := by
      calc
        _ = ∑ η ∈ B, w η * (∑ a, mass d a t η * V k d a t η) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro η hη
          congr 1
          apply sum_congr rfl
          intro a _
          have pr := pred t ht η ω (mem_filter.mp hη).2 k d a
          rw [pr.1,pr.2]
        _ = _ := by
          simp_rw [mul_sum]
          rw [sum_comm]
          unfold B
          simp_rw [← cell k d _ t ht, ← obs k d t, mul_sum]
          rw [sum_comm]
    have bounds (η) : (if k then 1 else loss d t η) ∈ Set.Icc (if k then (1:ℝ) else 0) 1 := by
      cases k
      · exact hloss d t ht η
      · exact ⟨le_rfl,le_rfl⟩
    constructor
    · apply (mul_le_mul_iff_right₀ positive).mp
      rw [eq,sum_mul]
      exact sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (bounds η).1 (hw η).le
    · apply (mul_le_mul_iff_right₀ positive).mp
      rw [eq,sum_mul]
      exact sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (bounds η).2 (hw η).le
  refine ⟨?_,pred,cell,totals,?_,?_,?_⟩
  · intro t ht ω η h r hr
    obtain ⟨hh,hp⟩ := hrecord t ht ω η h r hr
    exact ⟨hh,fun d => ⟨congrArg (label d) (hp d).1,(hp d).2⟩⟩
  · intro d t ht ω
    have he := normalize true d t ht ω
    exact ⟨le_antisymm he.2 he.1,normalize false d t ht ω⟩
  · intro t ht ω
    simp [obs,totals _ _ t ht]
  · intro ω d t
    simpa [image_image,Function.comp_def,draw] using
      (card_image_le (s := (range t).image fun r => pick d r ω) (f := label d))

end AdaptiveFTRL.Foundations.Pooling
