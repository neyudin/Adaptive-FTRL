import AdaptiveFTRL.Waterfill

/-!
# Tolerance when distributing mass among flat actions

The tolerance used by the implementation allows a marginal cost slightly above the
smallest flat cost. We bound the extra value of the local quadratic model in real
arithmetic. The bound concerns only the tie rule.
-/

namespace AdaptiveFTRL.Solver

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {D : Type} {s : Finset D} {g h l : D → ℝ} {m p τ : ℝ}

def near (s : Finset D) (g h : D → ℝ) (p τ : ℝ) :=
  (flat s h).filter fun i ↦ g i ≤ p + τ

def share (s : Finset D) (g h : D → ℝ) (m p τ : ℝ) (i : D) :=
  if i ∈ near s g h p τ then surplus s g h m p / (near s g h p τ).card else 0

lemma Clearing.share_nn (a : Clearing s g h m p) (τ : ℝ) (i : D) :
    0 ≤ share s g h m p τ i := by
  unfold share
  split
  · exact div_nonneg a.enough (Nat.cast_nonneg _)
  · exact le_rfl

lemma Clearing.share_sum (a : Clearing s g h m p) (ht : 0 ≤ τ) :
    ∑ i ∈ s, share s g h m p τ i = surplus s g h m p := by
  rcases a.enough.eq_or_lt with e|e
  · simp [share, ← e]
  have ne : (near s g h p τ).Nonempty := by
    obtain ⟨i, hi⟩ := a.absorber e
    obtain ⟨hf, eq⟩ := mem_filter.mp hi
    exact ⟨i, mem_filter.mpr ⟨hf, by linarith⟩⟩
  have hc : 0 < ((near s g h p τ).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have sub : near s g h p τ ⊆ s :=
    Finset.Subset.trans (filter_subset _ _) (filter_subset _ _)
  unfold share
  rw [sum_ite_mem, inter_eq_right.mpr sub, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']

def toleranceStep (s : Finset D) (g h l : D → ℝ) (m p τ : ℝ) (i : D) :=
  l i + (demand (marginal g h l) h p i + share s (marginal g h l) h m p τ i)

lemma Clearing.extra_cost (a : Clearing s (marginal g h l) h m p)
    (i : D) :
    let b := toleranceStep s g h l m p τ i
    let d := l i + allocation s (marginal g h l) h m p i
    g i * b + h i * b^2 / 2 ≤
      g i * d + h i * d^2 / 2 + ((p+τ) * share s (marginal g h l) h m p τ i -
        p * allowance s (marginal g h l) h m p i) := by
  intro b d
  by_cases hi : h i = 0
  · have top : g i * share s (marginal g h l) h m p τ i ≤
        (p+τ) * share s (marginal g h l) h m p τ i := by
      by_cases hne : i ∈ near s (marginal g h l) h p τ
      · exact mul_le_mul_of_nonneg_right (by simpa [marginal,hi] using
          (mem_filter.mp hne).2) (a.share_nn τ i)
      · simp [share,hne]
    have base : g i * allowance s (marginal g h l) h m p i =
        p * allowance s (marginal g h l) h m p i := by
      by_cases he : i ∈ cheapest s (marginal g h l) h p
      · exact congrArg (· * allowance s (marginal g h l) h m p i)
          (by simpa [marginal,hi] using (mem_filter.mp he).2)
      · simp [allowance, he]
    simp only [b, d, toleranceStep, allocation, hi]
    linarith only [top,base]
  · simp [b, d, toleranceStep, allocation, share, allowance, near, cheapest, flat, hi]

theorem water_tolerance (g : D → ℝ) (ne : s.Nonempty) (hp : ∀ i ∈ s, 0 ≤ h i)
    (hm : (∑ i ∈ s, l i) ≤ m) (ht : 0 ≤ τ) :
    let mass := m - ∑ i ∈ s, l i
    let w := marginal g h l
    let ν := waterPrice s g h l m
    let d := toleranceStep s g h l mass ν τ
    d ∈ constrained s l m ∧
      ∀ u ∈ constrained s l m, quad s g h d ≤ quad s g h u + τ * surplus s w h mass ν := by
  intro mass w ν d
  have a : Clearing s (marginal g h l) h mass ν := clearing ne hp (sub_nonneg.mpr hm) w
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold d toleranceStep
    rw [sum_add_distrib, sum_add_distrib, a.share_sum ht]
    unfold surplus mass
    ring
  · intro i _
    exact le_add_of_nonneg_right (add_nonneg (le_max_left _ _) (a.share_nn τ i))
  · intro u hu
    have bound : quad s g h (water s g h l m) ≤ quad s g h u :=
      (waterfill g ne hp hm).2 hu
    refine le_trans ?_ (add_le_add bound le_rfl)
    have price := sum_le_sum (s := s) (fun i _ ↦ a.extra_cost (τ := τ) i)
    simp only [sum_add_distrib,sum_sub_distrib, ← mul_sum, a.share_sum ht, a.allowance_sum]
      at price
    simp only [d, quad, water, w, mass, ν, sum_add_distrib] at price ⊢
    linarith only [price]

end
end AdaptiveFTRL.Solver
