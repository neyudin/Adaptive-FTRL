import AdaptiveFTRL.Quadratic

/-!
# The active set for a menu of positive curvatures

Subtract the lower bounds from the variables and let `m` be the mass left to
allocate. The routine solves the equality-constrained problem on the current set,
then removes all coordinates that would be negative. Every nonfinal round removes
at least one coordinate. The price can only decrease, so a removed coordinate
never needs to return.
-/

namespace AdaptiveFTRL.Solver

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {D : Type} {s : Finset D} {g h : D → ℝ} {m p r : ℝ}

def demand (g h : D → ℝ) (p : ℝ) (i : D) := max 0 (splitMass g h p i)

lemma demand_mono {i : D} (hi : 0 ≤ h i) (le : p ≤ r) : demand g h p i ≤ demand g h r i :=
  max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right le _) hi)

def keep (s : Finset D) (g : D → ℝ) (p : ℝ) := s.filter fun i ↦ g i ≤ p

lemma keep_nonempty (ne : s.Nonempty) (hp : ∀ i ∈ s, 0 < h i)
    (hm : 0 ≤ m) (g : D → ℝ) : (keep s g (price s g h m)).Nonempty := by
  by_contra no
  have neg : ∑ i ∈ s, splitMass g h (price s g h m) i < 0 := by
    apply sum_neg _ ne
    intro i hi
    apply div_neg_of_neg_of_pos _ (hp i hi)
    exact sub_neg.mpr (lt_of_not_ge (fun e ↦ no ⟨i,mem_filter.mpr ⟨hi,e⟩⟩))
  exact hm.not_gt ((price_sum g ne hp m) ▸ neg)

lemma keep_lower (ne : s.Nonempty) (hp : ∀ i ∈ s, 0 < h i)
    (hm : 0 ≤ m) (g : D → ℝ) :
    price (keep s g (price s g h m)) g h m ≤ price s g h m := by
  let p := price s g h m
  let u := keep s g p
  have pos : ∀ i ∈ u, 0 < h i := fun i hi ↦ hp i (mem_filter.mp hi).1
  have full : m ≤ ∑ i ∈ u, splitMass g h p i := by
    have le : m ≤ ∑ i ∈ s, if g i ≤ p then splitMass g h p i else 0 := by
      refine (price_sum g ne hp m).symm.le.trans (sum_le_sum fun i hi ↦ ?_)
      split
      · exact le_rfl
      · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge ‹_›)) (hp i hi).le
    rwa [← sum_filter] at le
  have e := (price_sum g (keep_nonempty ne hp hm g) pos m).le.trans full
  rw [split_sum,split_sum,sub_le_sub_iff_right,
    mul_le_mul_iff_left₀ (invSum_pos (keep_nonempty ne hp hm g) pos)] at e
  exact e

/-- Fuel bounds the number of scans. For nonempty inputs the correct run does not
reach the zero case. -/
def clip (g h : D → ℝ) (m : ℝ) : ℕ → Finset D → ℝ
  | 0, _ => 0
  | k+1, s =>
    let p := price s g h m
    let u := keep s g p
    if u = s then p else clip g h m k u

theorem clip_correct (g : D → ℝ) (hm : 0 ≤ m) (k : ℕ) (ne : s.Nonempty)
    (hp : ∀ i ∈ s, 0 < h i) (fuel : s.card ≤ k) :
    clip g h m k s ≤ price s g h m ∧
    (∑ i ∈ s, demand g h (clip g h m k s) i) = m := by
  induction k generalizing s with
  | zero => exact False.elim ((card_pos.mpr ne).not_ge fuel)
  | succ k ih =>
    rw [clip]
    let p := price s g h m
    let u := keep s g p
    split
    next same =>
      refine ⟨le_rfl, (sum_congr rfl fun i hi ↦ ?_).trans (price_sum g ne hp m)⟩
      have le : g i ≤ p := (mem_filter.mp (show i ∈ u by rw [show u = s from same]; exact hi)).2
      exact max_eq_right (div_nonneg (sub_nonneg.mpr le) (hp i hi).le)
    next diff =>
      have ss : u ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,diff⟩
      have few := card_lt_card ss
      obtain ⟨a,b⟩ := ih (s := u) (keep_nonempty ne hp hm g)
        (fun i hi ↦ hp i (mem_filter.mp hi).1) (by omega)
      have lower := a.trans (keep_lower ne hp hm g)
      refine ⟨lower, Eq.trans ?_ b⟩
      apply Eq.symm
      apply sum_subset (filter_subset _ _)
      intro i hi gone
      have below : p ≤ g i := le_of_not_ge fun le ↦ gone (mem_filter.mpr ⟨hi,le⟩)
      exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (lower.trans below)) (hp i hi).le)

end
end AdaptiveFTRL.Solver
