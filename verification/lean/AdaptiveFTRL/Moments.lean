import AdaptiveFTRL.Sampling

/-!
# The estimators in Section 3.1

A history cell contains the complete paths with a common prefix. The
sampling law gives the conditional mean of a signal on such a cell.
Keeping the played mass in the denominator gives the variance formula
for unshifted importance sampling. Adding the predictable offset gives
the precise downward bias of both estimates, even at zero mass.
-/

namespace AdaptiveFTRL

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Ω S E : Type} [Fintype Ω] {T t : ℕ}

namespace History

variable (P : History Ω S T)

/-- Conditional expectation at the prefix of a particular path. -/
def atPrefix (t : ℕ) (ω : Ω) (f : Ω → ℝ) :=
  (∑ η with P.hist t η = P.hist t ω, P.w η * f η) /
    ∑ η with P.hist t η = P.hist t ω, P.w η

lemma prefix_pos (t : ℕ) (ω : Ω) :
    0 < ∑ η with P.hist t η = P.hist t ω, P.w η :=
  sum_pos (fun η _ ↦ P.pos η) ⟨ω, by simp⟩

lemma atPrefix_eq {f g : Ω → ℝ} (ω : Ω)
    (he : ∀ η, P.hist t η = P.hist t ω → f η = g η) :
    P.atPrefix t ω f = P.atPrefix t ω g := by
  unfold atPrefix
  congr 1
  exact sum_congr rfl fun η hη ↦ by rw [he η (mem_filter.mp hη).2]

lemma atPrefix_const (t : ℕ) (ω : Ω) (c : ℝ) : P.atPrefix t ω (fun _ ↦ c) = c := by
  rw [atPrefix, ← sum_mul]
  exact mul_div_cancel_left₀ _ (P.prefix_pos t ω).ne'

lemma atPrefix_affine (t : ℕ) (ω : Ω) (f : Ω → ℝ) (a b : ℝ) :
    P.atPrefix t ω (fun η ↦ a * f η + b) = a * P.atPrefix t ω f + b := by
  have h := P.atPrefix_const t ω b
  unfold atPrefix at h ⊢
  simp only [mul_add, mul_left_comm (P.w _) a, sum_add_distrib, ← mul_sum, add_div]
  rw [h]
  ring

variable {P}
lemma Moment.mean {f g : Ω → ℝ} (hm : P.Moment t f g) (hg : P.Known t g) (ω : Ω) :
    P.atPrefix t ω f = g ω := by
  calc
    _ = P.atPrefix t ω g := by rw [atPrefix, atPrefix, hm]
    _ = P.atPrefix t ω (fun _ ↦ g ω) :=
      P.atPrefix_eq ω (fun η hη ↦ hg η ω hη)
    _ = _ := P.atPrefix_const _ _ _

end History

namespace Stage.Sampling

variable {I κ : ℝ} {P : History Ω S T} {x : Ω → Stage E}
variable (a : Sampling P x I κ)
include a

lemma signal_mean (h : t < T) (b : Bool) (e : E) (ω : Ω) :
    P.atPrefix t ω (fun η ↦ (x η).signal b t e) =
      (x ω).q t e * (x ω).truth b t e := by
  apply (a.cell b e t h).mean
  intro η ξ eq
  obtain ⟨u,v⟩ := a.pred _ h η ξ eq b e
  exact congrArg₂ (· * ·) u v

/-- Both identities hold on each prefix, including those with zero mass. -/
theorem shifted_mean (h : t < T) (b : Bool) (e : E) (ω : Ω) :
    P.atPrefix t ω (fun η ↦ if b then (x η).d T I κ t e else (x η).est T I κ t e) =
      (x ω).truth b t e - (x ω).g T I κ t e * (x ω).truth b t e /
        ((x ω).q t e + (x ω).g T I κ t e) := by
  let z := (x ω).q t e + (x ω).g T I κ t e
  refine (P.atPrefix_eq (g := fun η ↦ 1 / z * (x η).signal b t e + 0) ω ?_).trans ?_
  · intro η eq
    have q := (a.pred _ h η ω eq b e).1
    have g := a.g_eq h eq e
    simp only [est, d, signal, q, g, z]
    split_ifs <;> ring
  rw [P.atPrefix_affine, a.signal_mean h b e ω]
  have pos := (a.valid ω).den_pos h e
  unfold z
  field_simp
  ring

/-- Unshifted importance sampling requires positive played mass. -/
theorem unbiased (h : t < T) (b : Bool) (e : E) (ω : Ω) (hq : 0 < (x ω).q t e) :
    P.atPrefix t ω (fun η ↦ (x η).signal b t e / (x η).q t e) = (x ω).truth b t e := by
  refine (P.atPrefix_eq
    (g := fun η ↦ 1 / (x ω).q t e * (x η).signal b t e + 0) ω ?_).trans ?_
  · intro η eq
    rw [(a.pred _ h η ω eq b e).1]
    ring
  rw [P.atPrefix_affine, a.signal_mean h b e ω, add_zero]
  field_simp

theorem reach_second (h : t < T) (e : E) (ω : Ω) (hq : 0 < (x ω).q t e) :
    P.atPrefix t ω (fun η ↦ ((x η).signal true t e / (x η).q t e)^2) =
      (x ω).p t e / (x ω).q t e := by
  refine (P.atPrefix_eq
    (g := fun η ↦ 1 / ((x ω).q t e)^2 * (x η).signal true t e + 0) ω ?_).trans ?_
  · intro η eq
    rw [(a.pred _ h η ω eq true e).1]
    simp only [signal, ↓reduceIte]
    split <;> ring
  rw [P.atPrefix_affine, a.signal_mean h true e ω, add_zero]
  simp only [truth, ↓reduceIte]
  field_simp

/-- The second moment bound for the loss is sharp when every visit costs one. -/
theorem loss_second (h : t < T) (e : E) (ω : Ω) (hq : 0 < (x ω).q t e) :
    P.atPrefix t ω (fun η ↦ ((x η).signal false t e / (x η).q t e)^2) ≤
      (x ω).p t e / (x ω).q t e ∧
    ((∀ η, (x η).pick t = e → (x η).z t = 1) →
      P.atPrefix t ω (fun η ↦ ((x η).signal false t e / (x η).q t e)^2) =
        (x ω).p t e / (x ω).q t e) := by
  rw [← a.reach_second h e ω hq]
  constructor
  · apply div_le_div_of_nonneg_right _ (P.prefix_pos t ω).le
    apply sum_le_sum
    intro η hη
    apply mul_le_mul_of_nonneg_left _ (P.pos η).le
    simp only [div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hz := (a.valid η).hz t h
    by_cases u : (x η).pick t = e
    · simpa [signal,u] using pow_le_pow_left₀ hz.1 hz.2 2
    · simp [signal,u]
  · intro hc
    apply P.atPrefix_eq
    intro η _
    by_cases u : (x η).pick t = e
    · simp [signal,u,hc η u]
    · simp [signal,u]

/-- The conditional variance can grow even when the reach is one. -/
theorem variance (h : t < T) (e : E) (ω : Ω) (hq : 0 < (x ω).q t e) :
    P.atPrefix t ω (fun η ↦ ((x η).signal true t e / (x η).q t e - (x η).p t e) ^ 2) =
      (x ω).p t e / (x ω).q t e - (x ω).p t e ^ 2 := by
  let q := (x ω).q t e
  let p := (x ω).p t e
  refine (P.atPrefix_eq (g := fun η ↦
    (1 / q ^ 2 - 2 * p / q) * (x η).signal true t e + p ^ 2) ω ?_).trans ?_
  · intro η eq
    have r := a.pred _ h η ω eq true e
    have hp : (x η).p t e = (x ω).p t e := r.2
    rw [r.1, hp]
    simp only [signal, ↓reduceIte, q, p]
    split <;> ring
  rw [P.atPrefix_affine, a.signal_mean h true e ω]
  simp only [truth, ↓reduceIte, q, p]
  field_simp
  ring

omit a in
/-- At a root menu with reach one the variance has no uniform upper bound
as the probability of choosing the action goes to zero. -/
lemma unbounded (M : ℝ) (hm : 0 ≤ M) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, M < 1 / q - 1 ^ 2 := by
  refine ⟨1 / (M + 2), ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
  rw [one_div, one_div, inv_inv]
  linarith

end Stage.Sampling
end
end AdaptiveFTRL
