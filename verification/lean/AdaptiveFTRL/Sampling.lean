import AdaptiveFTRL.Maximal

/-!
# Concentration at random labels

The two cell identities are the only distributional inputs. The opposing strategies and the
played plans can depend on the history. At a fixed discovery time the selected label is known
on later histories. The grid tests may include repeat visits, which costs no extra union term.
-/

namespace AdaptiveFTRL.Stage

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {Ω S E : Type} [Fintype Ω] {T : ℕ}

/-- A family of stage paths indexed by complete histories, with the two sampling identities. -/
structure Sampling (P : History Ω S T) (x : Ω → Stage E) (I κ : ℝ) : Prop where
  valid : ∀ ω, (x ω).Valid T I κ
  record : ∀ t < T, ∀ ω η, P.hist t ω = P.hist t η → ∀ r < t,
    (x ω).pick r = (x η).pick r ∧ (x ω).z r = (x η).z r
  pred : ∀ t < T, ∀ ω η, P.hist t ω = P.hist t η → ∀ b e,
    (x ω).q t e = (x η).q t e ∧ (x ω).truth b t e = (x η).truth b t e
  cell : ∀ b e t, t < T → P.Moment t (fun ω ↦ (x ω).signal b t e)
    (fun ω ↦ (x ω).q t e * (x ω).truth b t e)

namespace Sampling

variable {P : History Ω S T} {x : Ω → Stage E} {I κ : ℝ} {t : ℕ} {ω η : Ω}
variable (a : Sampling P x I κ)
include a

lemma r_eq (h : t < T) (he : P.hist t ω = P.hist t η) :
    (x ω).r T t = (x η).r T t := by
  have hs : (x ω).seen t = (x η).seen t :=
    image_congr fun _ hr ↦ (a.record t h ω η he _ (mem_range.mp hr)).1
  rw [r, count, hs, r, count]

lemma n_eq (h : t < T) (he : P.hist t ω = P.hist t η) (e : E) :
    (x ω).n t e = (x η).n t e := by
  induction t with
  | zero => rw [(a.valid ω).init, (a.valid η).init]
  | succ t ih =>
    have ht : t < T := by omega
    have he' := P.past _ h _ _ he t (by omega)
    have hn := ih ht he'
    have hp := (a.record _ h ω η he t (by omega)).1
    have hq := (a.pred _ ht ω η he' true e).1
    rw [(a.valid ω).step t ht, (a.valid η).step t ht]
    simp only [d, g, hn, hp, hq, a.r_eq ht he']

lemma g_eq (h : t < T) (he : P.hist t ω = P.hist t η) (e : E) :
    (x ω).g T I κ t e = (x η).g T I κ t e := by
  simp only [g, a.r_eq h he, a.n_eq h he e]

lemma level_eq (h : t < T) (he : P.hist t ω = P.hist t η) {τ : ℕ} (hτ : τ < t) (k : ℕ) :
    (x ω).level T I κ τ k = (x η).level T I κ τ k := by
  have hg := a.g_eq (show τ + 1 < T by omega) (P.earlier h he hτ)
  simp only [level, (a.record t h _ _ he τ hτ).1, hg]

/-- Mask each test up to and including the chosen episode. No predictability of the label
is required before it is observed. -/
def trial (b : Bool) (τ k : ℕ) : Trial P where
  z t ω := if τ < t then (x ω).signal b t ((x ω).pick τ) else 0
  q t ω := if τ < t then (x ω).q t ((x ω).pick τ) else 0
  g t ω := if τ < t then (x ω).g T I κ t ((x ω).pick τ) else 1
  v t ω := if τ < t then (x ω).truth b t ((x ω).pick τ) else 0
  a t ω := if τ < t then (x ω).level T I κ τ k else 0
  hz t ht ω := by
    split
    · exact ((a.valid ω).signal_bounds ht _ _).1
    · simp
  hq t ht ω := by
    split
    · exact ((a.valid ω).hq _ ht _).1
    · exact le_rfl
  hv t ht ω := by
    split
    · exact ((a.valid ω).signal_bounds ht _ _).2
    · exact le_rfl
  ha t ht ω := by
    split
    · rename_i h
      have hg := (a.valid ω).g_pos (show τ + 1 ≤ T by omega) ((x ω).pick τ)
      unfold level
      positivity
    · exact le_rfl
  pred t ht ω η he := by
    by_cases h : τ < t
    · have hp := (a.record t ht ω η he τ h).1
      obtain ⟨hq, hv⟩ := a.pred t ht ω η he b ((x η).pick τ)
      simp only [if_pos h, hp, hq, hv, a.g_eq ht he, a.level_eq ht he h, and_self]
    · simp [h]
  past t ht ω η he r hr := by
    by_cases h : τ < r
    · have hp := (a.record t ht ω η he τ (h.trans hr)).1
      obtain ⟨hp', hz⟩ := a.record t ht ω η he r hr
      simp only [if_pos h, hp, signal, hp', hz]
    · simp [h]
  mean t ht := by
    by_cases h : τ < t
    · simp only [if_pos h]
      have known : P.Known t (fun ω ↦ (x ω).pick τ) :=
        fun _ _ he ↦ (a.record t ht _ _ he _ h).1
      exact History.Moment.select (a.cell b · t ht) known
    · simp [History.Moment, h]

lemma trial_total (b : Bool) (τ k t : ℕ) (ω : Ω) :
    (a.trial b τ k).total t ω = (x ω).level T I κ τ k *
      ∑ j ∈ Ico (τ+1) t, (x ω).err T I κ b j ((x ω).pick τ) := by
  have hset : Ico (τ+1) t = (range t).filter (fun j ↦ τ < j) := by
    ext j
    simp only [mem_Ico, mem_filter, mem_range]
    omega
  rw [hset, mul_sum, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : τ < j <;> simp [trial, h, err]

lemma grid (ω : Ω) (hk : ∀ (b : Bool) (τ : Fin T) (k : Fin (levels T)),
    ¬ (a.trial b τ k).hit I T ω) : (x ω).Grid T I κ := by
  intro b τ hτ k hk' t ht htt cap
  by_contra! h
  refine hk b ⟨τ, hτ⟩ ⟨k, hk'⟩ ⟨t + 1, ht, ?_, ?_⟩
  · intro r hr
    by_cases hh : τ < r
    · simpa only [trial, if_pos hh] using cap r hh (by omega)
    · simp [trial, hh]
  · rw [a.trial_total]
    exact h

variable [Fintype S]

lemma conditional (b : Bool) (τ k : ℕ) (σ : S) (hi : 0 < I) :
    P.prob (fun ω ↦ P.hist (τ+1) ω = σ ∧ (a.trial b τ k).hit I T ω) ≤
      P.prob (fun ω ↦ P.hist (τ+1) ω = σ) * exp (-I) := by
  let L := fun ω ↦ if P.hist (τ+1) ω = σ then (1 : ℝ) else 0
  have hstart : ∀ t < T, (∀ ω, (a.trial b τ k).a t ω = 0) ∨ P.Known t L := by
    intro t ht
    by_cases h : τ < t
    · exact Or.inr fun _ _ he ↦ by simp only [L, P.earlier ht he (show τ + 1 ≤ t from h)]
    · exact Or.inl fun _ ↦ by simp [trial, h]
  have hmax := (a.trial b τ k).maximal I hi L (fun _ ↦ by unfold L; split <;> norm_num) hstart
  simp only [L, mul_ite, mul_one, mul_zero] at hmax
  refine le_trans (sum_le_sum ?_) hmax
  intro ω _
  by_cases h : P.hist (τ+1) ω = σ <;> simp [h]

/-- The union is over episodes, levels and the two estimators, never over all possible
labels. This bound is uniform in the number of unseen coordinates. -/
theorem concentration (hi : 0 < I) :
    P.prob (fun ω ↦ ¬ (x ω).Clean T I κ) ≤ 2 * (T : ℝ) * levels T * exp (-I) := by
  let B (j : Bool × Fin T × Fin (levels T)) := (a.trial j.1 j.2.1 j.2.2).hit I T
  have hh : ∀ ω, (¬ (x ω).Clean T I κ) → ∃ j, B j ω := by
    intro ω hn
    by_contra! h
    exact hn ((a.valid ω).clean (a.grid ω fun b τ k ↦ h (b, τ, k)))
  have h := P.prob_cover B hh (fun j ↦ (a.trial j.1 j.2.1 j.2.2).crossing I hi)
  simpa [mul_assoc] using h

end Sampling
end
end AdaptiveFTRL.Stage
