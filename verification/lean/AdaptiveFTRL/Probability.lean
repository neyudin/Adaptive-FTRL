import AdaptiveFTRL.Grid

/-!
# Finite histories and predictable tests

Use the support of the distribution of complete histories. A cell consists of all complete
histories with the same recorded prefix. This includes policy choices made before the draw.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Ω S : Type} [Fintype Ω] {T : ℕ}

/-- A history map on a finite probability space. -/
structure History (Ω S : Type) [Fintype Ω] (T : ℕ) where
  w : Ω → ℝ
  hist : ℕ → Ω → S
  pos : ∀ ω, 0 < w ω
  norm : ∑ ω, w ω = 1
  past : ∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ r < t, hist r ω = hist r η

namespace History
variable (P : History Ω S T)

def prob (A : Ω → Prop) := ∑ ω, if A ω then P.w ω else 0

def Known {X : Type} (t : ℕ) (f : Ω → X) :=
  ∀ ω η, P.hist t ω = P.hist t η → f ω = f η

def Moment (t : ℕ) (x y : Ω → ℝ) :=
  ∀ σ, (∑ ω with P.hist t ω = σ, P.w ω * x ω) =
    ∑ ω with P.hist t ω = σ, P.w ω * y ω

@[simp] lemma prob_false : P.prob (fun _ ↦ False) = 0 := by simp [prob]

@[simp] lemma prob_true : P.prob (fun _ ↦ True) = 1 := by simp [prob, P.norm]

lemma prob_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : P.prob A ≤ P.prob B := by
  apply sum_le_sum
  intro ω _
  by_cases ha : A ω
  · simp [ha, h ω ha]
  · have := P.pos ω
    simp only [if_neg ha]
    split <;> positivity

lemma prob_not (A : Ω → Prop) : P.prob (fun ω ↦ ¬ A ω) = 1 - P.prob A := by
  unfold prob
  rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← P.norm]
  apply sum_congr rfl
  intro ω _
  by_cases h : A ω <;> simp [h]

lemma prob_or (A B : Ω → Prop) :
    P.prob (fun ω ↦ A ω ∨ B ω) ≤ P.prob A + P.prob B := by
  unfold prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  by_cases h : A ω
  · simp [h]
    split <;> simp [le_of_lt (P.pos ω)]
  · simp [h]

lemma prob_exists {J : Type} [Fintype J] (A : J → Ω → Prop) :
    P.prob (fun ω ↦ ∃ j, A j ω) ≤ ∑ j, P.prob (A j) := by
  unfold prob
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun ω _ ↦ ?_
  have hp := P.pos ω
  split
  · rename_i hex
    obtain ⟨j, hj⟩ := hex
    simpa only [if_pos hj] using single_le_sum
      (f := fun j ↦ if A j ω then P.w ω else 0)
      (fun _ _ ↦ by split <;> positivity) (mem_univ j)
  · exact sum_nonneg fun _ _ ↦ by split <;> positivity

lemma prob_cover {J : Type} [Fintype J] {A : Ω → Prop} (B : J → Ω → Prop) {b : ℝ}
    (h : ∀ ω, A ω → ∃ j, B j ω) (hb : ∀ j, P.prob (B j) ≤ b) :
    P.prob A ≤ (Fintype.card J : ℝ) * b := by
  refine (P.prob_mono h).trans ((P.prob_exists B).trans ?_)
  simpa using sum_le_sum (s := univ) (fun j _ ↦ hb j)

lemma earlier {t r : ℕ} {ω η : Ω} (h : t < T) (he : P.hist t ω = P.hist t η) (hr : r ≤ t) :
    P.hist r ω = P.hist r η := by
  rcases hr.eq_or_lt with rfl|hr
  · exact he
  · exact P.past _ h _ _ he _ hr

variable {P} {t : ℕ} {x y : Ω → ℝ}

lemma Moment.zero (hm : P.Moment t x y) (hx : ∀ ω, 0 ≤ x ω) {ω : Ω}
    (hz : ∀ η, P.hist t η = P.hist t ω → y η = 0) : x ω = 0 := by
  have h : ∑ η with P.hist t η = P.hist t ω, P.w η * x η = 0 := by
    rw [hm _]
    exact sum_eq_zero fun η hη ↦ by rw [hz η (mem_filter.mp hη).2, mul_zero]
  have hu := (sum_eq_zero_iff_of_nonneg
    (fun η _ ↦ mul_nonneg (P.pos η).le (hx η))).mp h
  exact (mul_eq_zero.mp (hu ω (by simp))).resolve_left (P.pos ω).ne'

lemma Moment.test [Fintype S] (hm : P.Moment t x y) {f : Ω → ℝ} (hf : P.Known t f) :
    ∑ ω, P.w ω * (f ω * (x ω - y ω)) = 0 := by
  rw [← sum_fiberwise univ (P.hist t)]
  apply sum_eq_zero
  intro σ _
  by_cases occ : ∃ η, P.hist t η = σ
  · obtain ⟨η, rfl⟩ := occ
    calc
      _ = f η * ((∑ ω with P.hist t ω = P.hist t η, P.w ω * x ω) -
          ∑ ω with P.hist t ω = P.hist t η, P.w ω * y ω) := by
            rw [← sum_sub_distrib, mul_sum]
            apply sum_congr rfl
            intro ω hω
            rw [hf ω η (mem_filter.mp hω).2]
            ring
      _ = 0 := by rw [hm, sub_self, mul_zero]
  · exact sum_eq_zero fun ω hω ↦ (occ ⟨ω,(mem_filter.mp hω).2⟩).elim

lemma Moment.select {X : Type} {x y : X → Ω → ℝ} (hm : ∀ i, P.Moment t (x i) (y i))
    {f : Ω → X} (hf : P.Known t f) :
    P.Moment t (fun ω ↦ x (f ω) ω) (fun ω ↦ y (f ω) ω) := by
  intro σ
  by_cases occ : ∃ η, P.hist t η = σ
  · obtain ⟨η, rfl⟩ := occ
    refine Eq.trans ?_ ((hm (f η) (P.hist t η)).trans ?_)
    · exact sum_congr rfl fun ω hω ↦ by simp only [hf ω η (mem_filter.mp hω).2]
    · exact sum_congr rfl fun ω hω ↦ by simp only [hf ω η (mem_filter.mp hω).2]
  · exact sum_congr rfl fun ω hω ↦ (occ ⟨ω, (mem_filter.mp hω).2⟩).elim

end History
end
end AdaptiveFTRL
