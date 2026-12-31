import AdaptiveFTRL.Probability

/-!
# One step and a maximal inequality for predictable exploration

Before the level becomes known we take it to be zero. A weight on the paths may restrict
the estimate to any conditioning cell that is known by the time the level can be positive.
The proof stops at the first crossing or the first ineligible step.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

lemma exp_estimate {a x p g : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hp : 0 ≤ p) (hp0 : p = 0 → x = 0) (hg : a ≤ 2 * g) :
    exp (a * (x / (p + g))) ≤ 1 + a * x / p := by
  rcases hp.eq_or_lt with he|hp'
  · simp [hp0 he.symm]
  have hden : 0 < p + g := by linarith
  have hax := (mul_le_of_le_one_right ha hx').trans hg
  have hlog := le_log_one_add_of_nonneg (show 0 ≤ a * x / p by positivity)
  rw [le_log_iff_exp_le (by positivity)] at hlog
  refine le_trans (exp_le_exp.mpr ?_) hlog
  calc
    a * (x / (p + g)) = 2 * (a * x) / (2 * (p + g)) := by field_simp
    _ ≤ 2 * (a * x) / (a * x + 2 * p) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by field_simp

lemma exp_centered {a x p g y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hp : 0 ≤ p) (hp0 : p = 0 → x = 0) (hy : 0 ≤ y) (hg : a ≤ 2 * g) :
    exp (a * (x / (p + g) - y)) ≤ 1 + (a * exp (-(a * y)) / p) * (x - p * y) := by
  rcases hp.eq_or_lt with he|hp'
  · simp only [hp0 he.symm, ← he, zero_div, zero_sub, mul_neg, div_zero,
      zero_mul, neg_zero, add_zero]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hy))
  rw [mul_sub, sub_eq_add_neg, exp_add]
  refine (mul_le_mul_of_nonneg_right (exp_estimate ha hx hx' hp hp0 hg) (exp_pos _).le).trans ?_
  have h1 : (1 + a*y) * exp (-(a*y)) ≤ 1 := by
    calc
      _ ≤ exp (a*y) * exp (-(a*y)) := mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp (a*y)]) (exp_pos _).le
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  calc
    _ = (1+a*y) * exp (-(a*y)) + a * exp (-(a*y)) / p * (x-p*y) := by
      field_simp
      ring
    _ ≤ _ := add_le_add_left h1 _

variable {Ω S : Type} [Fintype Ω] {T : ℕ}

/-- A predictable test of a single, possibly history-dependent coordinate. -/
structure Trial (P : History Ω S T) where
  z : ℕ → Ω → ℝ
  q : ℕ → Ω → ℝ
  g : ℕ → Ω → ℝ
  v : ℕ → Ω → ℝ
  a : ℕ → Ω → ℝ
  hz : ∀ t < T, ∀ ω, z t ω ∈ Set.Icc (0 : ℝ) 1
  hq : ∀ t < T, ∀ ω, 0 ≤ q t ω
  hv : ∀ t < T, ∀ ω, 0 ≤ v t ω
  ha : ∀ t < T, ∀ ω, 0 ≤ a t ω
  pred : ∀ t < T, ∀ ω η, P.hist t ω = P.hist t η →
    q t ω = q t η ∧ g t ω = g t η ∧ v t ω = v t η ∧ a t ω = a t η
  past : ∀ t < T, ∀ ω η, P.hist t ω = P.hist t η → ∀ r < t, z r ω = z r η
  mean : ∀ t < T, P.Moment t (z t) (fun ω ↦ q t ω * v t ω)

namespace Trial

variable {P : History Ω S T} (d : Trial P) (I : ℝ)

def total (t : ℕ) (ω : Ω) := ∑ r ∈ range t,
  d.a r ω * (d.z r ω / (d.q r ω + d.g r ω) - d.v r ω)

def eligible (t : ℕ) (ω : Ω) := ∀ r < t, d.a r ω ≤ 2 * d.g r ω

def hit (t : ℕ) (ω : Ω) := ∃ s ≤ t, d.eligible s ω ∧ I ≤ d.total s ω

lemma zero (t : ℕ) (ht : t < T) (ω : Ω) (h : d.q t ω = 0) : d.z t ω = 0 := by
  refine (d.mean t ht).zero (fun η ↦ (d.hz t ht η).1) ?_
  intro η he
  rw [(d.pred t ht η ω he).1, h, zero_mul]

/-- The conditional exponential bound, written as a sum over a history cell. -/
lemma one_step (t : ℕ) (ht : t < T) (ω : Ω) (h : d.a t ω ≤ 2 * d.g t ω) :
    (∑ η with P.hist t η = P.hist t ω,
      P.w η * exp (d.a t η * (d.z t η / (d.q t η + d.g t η)))) ≤
      (∑ η with P.hist t η = P.hist t ω, P.w η) * exp (d.a t ω * d.v t ω) := by
  let C := d.a t ω * exp (-(d.a t ω * d.v t ω)) / d.q t ω
  apply (mul_le_mul_iff_left₀ (exp_pos (-(d.a t ω * d.v t ω)))).mp
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one, sum_mul]
  calc
    _ ≤ ∑ η with P.hist t η = P.hist t ω, P.w η *
        (1 + C * (d.z t η - d.q t η * d.v t η)) := by
      apply sum_le_sum
      intro η hη
      obtain ⟨h1,h2,h3,h4⟩ := d.pred t ht ω η (mem_filter.mp hη).2.symm
      have hg : d.a t η ≤ 2 * d.g t η := by rw [← h4, ← h2]; exact h
      unfold C
      rw [h1, h3, h4, mul_assoc, ← exp_add, ← sub_eq_add_neg, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (exp_centered (d.ha _ ht _) (d.hz _ ht _).1
        (d.hz _ ht _).2 (d.hq _ ht _) (d.zero _ ht _) (d.hv _ ht _) hg) (P.pos η).le
    _ = _ := by
      have hm := d.mean t ht (P.hist t ω)
      simp only [mul_add, mul_one, sum_add_distrib, add_eq_left]
      calc
        _ = C * ((∑ η with P.hist t η = P.hist t ω, P.w η * d.z t η) -
                ∑ η with P.hist t η = P.hist t ω, P.w η * (d.q t η * d.v t η)) := by
              rw [← sum_sub_distrib, mul_sum]
              exact sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hm, sub_self, mul_zero]

variable [Fintype S]

/-- Ville's inequality for the stopped exponential. The factor `L` can restrict the initial
distribution to a history cell. Histories on which the test has not yet started incur no drift. -/
theorem maximal (hI : 0 < I) (L : Ω → ℝ) (hL : ∀ ω, 0 ≤ L ω)
    (hstart : ∀ t < T, (∀ ω, d.a t ω = 0) ∨ P.Known t L) :
    (∑ ω, if d.hit I T ω then P.w ω * L ω else 0) ≤
      (∑ ω, P.w ω * L ω) * exp (-I) := by
  let M := fun t ω ↦
    if d.hit I t ω then exp I else if d.eligible t ω then exp (d.total t ω) else 0
  let f := fun t ω ↦
    if ¬d.hit I t ω ∧ d.eligible (t+1) ω then
      exp (d.total t ω) * (d.a t ω * exp (-(d.a t ω * d.v t ω)) / d.q t ω)
    else 0
  have pred (t : ℕ) (ht : t < T) : P.Known t (f t) := by
    intro ω η h
    have earlier (r : ℕ) (hr : r ≤ t) :=
      d.pred r (hr.trans_lt ht) ω η (P.earlier ht h hr)
    have agree (s : ℕ) (hs : s ≤ t) : d.total s ω = d.total s η := by
      refine sum_congr rfl fun r hr ↦ ?_
      have hrt := (mem_range.mp hr).trans_le hs
      obtain ⟨a1,a2,a3,a4⟩ := earlier r hrt.le
      rw [a1, a2, a3, a4, d.past _ ht _ _ h _ hrt]
    have valid (s : ℕ) (hs : s ≤ t+1) : d.eligible s ω ↔ d.eligible s η := by
      unfold eligible
      refine forall_congr' fun r ↦ forall_congr' fun hr ↦ ?_
      obtain ⟨_,h2,_,h4⟩ := earlier r (by omega)
      rw [h2, h4]
    have hitEq : d.hit I t ω ↔ d.hit I t η := by
      unfold hit
      apply exists_congr
      intro s
      by_cases hs : s ≤ t
      · rw [agree s hs, valid s (by omega)]
      · simp only [hs, false_and]
    obtain ⟨h1, _, h3, h4⟩ := earlier t le_rfl
    simp only [f, hitEq, valid (t+1) le_rfl, agree t le_rfl, h1, h3, h4]
  have drift (t : ℕ) (ht : t < T) (ω : Ω) :
      M (t+1) ω ≤ M t ω + f t ω * (d.z t ω - d.q t ω * d.v t ω) := by
    by_cases crossed : d.hit I t ω
    · have next : d.hit I (t+1) ω := by
        obtain ⟨s,hs,hh⟩ := crossed
        exact ⟨s, by omega, hh⟩
      simp [M, f, crossed, next]
    have fresh (hn : d.hit I (t+1) ω) : d.eligible (t+1) ω ∧ I ≤ d.total (t+1) ω := by
      obtain ⟨s,hs,hh⟩ := hn
      rcases Nat.eq_or_lt_of_le hs with rfl|hs'
      · exact hh
      · exact (crossed ⟨s, by omega, hh⟩).elim
    by_cases active : d.eligible (t+1) ω
    · have curr : d.eligible t ω := fun r hr ↦ active r (by omega)
      have bound : M (t+1) ω ≤ exp (d.total (t+1) ω) := by
        by_cases h : d.hit I (t+1) ω
        · simpa only [M, if_pos h] using exp_le_exp.mpr (fresh h).2
        · simp [M, h, active]
      refine bound.trans ?_
      have inc : d.total (t+1) ω =
          d.total t ω + d.a t ω * (d.z t ω / (d.q t ω + d.g t ω) - d.v t ω) :=
        sum_range_succ _ _
      rw [inc, exp_add]
      refine (mul_le_mul_of_nonneg_left (exp_centered (d.ha _ ht _) (d.hz _ ht _).1
        (d.hz _ ht _).2 (d.hq _ ht _) (d.zero _ ht _) (d.hv _ ht _) (active t (by omega)))
        (exp_pos _).le).trans ?_
      simp only [M, f, if_neg crossed, if_pos curr, if_pos (And.intro crossed active),
        mul_add, mul_one, mul_assoc, le_refl]
    · have nothit : ¬d.hit I (t+1) ω := fun h ↦ active (fresh h).1
      simp only [M, f, if_neg nothit, if_neg crossed, if_neg active,
        if_neg (show ¬(¬d.hit I t ω ∧ d.eligible (t+1) ω) from fun e ↦ active e.2),
        zero_mul, add_zero]
      split <;> positivity
  have hweight (ω : Ω) : 0 ≤ P.w ω * L ω := mul_nonneg (P.pos ω).le (hL ω)
  have budget (s : ℕ) (hs : s ≤ T) :
      ∑ ω, P.w ω * L ω * M s ω ≤ ∑ ω, P.w ω * L ω := by
    induction s with
    | zero =>
      have m (ω : Ω) : M 0 ω = 1 := by
        have ne : ¬d.hit I 0 ω := by simp [hit, total, hI.not_ge]
        simp [M, ne, eligible, total]
      simp [m]
    | succ t ih =>
      have ht : t < T := hs
      have pred' : P.Known t (fun ω ↦ L ω * f t ω) := by
        intro ω η h
        rcases hstart t ht with idle|meas
        · simp [f, idle]
        · simp only [meas ω η h, pred t ht ω η h]
      have hmean := (d.mean t ht).test pred'
      refine (sum_le_sum (s := univ) (fun ω _ ↦
        mul_le_mul_of_nonneg_left (drift t ht ω) (hweight ω))).trans ?_
      simp only [mul_add, sum_add_distrib]
      refine (add_le_add (ih ht.le) ?_).trans (add_zero _).le
      simpa only [mul_assoc] using hmean.le
  apply (mul_le_mul_iff_left₀ (exp_pos I)).mp
  rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, sum_mul]
  refine le_trans (sum_le_sum ?_) (budget T le_rfl)
  intro ω _
  by_cases h : d.hit I T ω
  · simp [M, h]
  · have := hweight ω
    simp only [if_neg h, zero_mul, M]
    split <;> exact mul_nonneg this (by positivity)

lemma crossing (hI : 0 < I) : P.prob (d.hit I T) ≤ exp (-I) := by
  simpa [History.prob, P.norm] using d.maximal I hI (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ _ ↦ Or.inr fun _ _ _ ↦ rfl)

end Trial
end
end AdaptiveFTRL
