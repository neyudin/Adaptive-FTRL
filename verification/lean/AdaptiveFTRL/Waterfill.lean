import AdaptiveFTRL.Clipping

/-!
# Water filling with an arbitrary number of flat actions

All variables are shifted by their lower bounds before the allocation. The price
cannot exceed the lowest slope of a flat action. The slack at that price is shared
equally by all flat actions attaining it. A menu containing only flat actions is
included in the construction.
-/

namespace AdaptiveFTRL.Solver

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {D : Type} {s : Finset D} {g h l : D → ℝ} {m p : ℝ}

def curved (s : Finset D) (h : D → ℝ) := s.filter fun i ↦ 0 < h i
def flat (s : Finset D) (h : D → ℝ) := s.filter fun i ↦ h i = 0
def cheapest (s : Finset D) (g h : D → ℝ) (p : ℝ) :=
  (flat s h).filter fun i ↦ g i = p

def tentative (s : Finset D) (g h : D → ℝ) (m : ℝ) :=
  clip g h m (curved s h).card (curved s h)

def multiplier (s : Finset D) (g h : D → ℝ) (m : ℝ) :=
  if ne : (flat s h).Nonempty then
    let cap := (flat s h).inf' ne g
    if (curved s h).Nonempty then min (tentative s g h m) cap else cap
  else tentative s g h m

def surplus (s : Finset D) (g h : D → ℝ) (m p : ℝ) :=
  m - ∑ i ∈ s, demand g h p i

structure Clearing (s : Finset D) (g h : D → ℝ) (m p : ℝ) : Prop where
  cap : ∀ i ∈ flat s h, p ≤ g i
  enough : 0 ≤ surplus s g h m p
  absorber : 0 < surplus s g h m p → (cheapest s g h p).Nonempty

lemma curved_ne (ne : s.Nonempty) (hp : ∀ i ∈ s, 0 ≤ h i) (no : ¬ (flat s h).Nonempty) :
    (curved s h).Nonempty := by
  obtain ⟨i,hi⟩ := ne
  exact ⟨i,mem_filter.mpr ⟨hi,(hp i hi).lt_of_ne (fun e ↦ no
    ⟨i,mem_filter.mpr ⟨hi,e.symm⟩⟩)⟩⟩

lemma total_demand (hp : ∀ i ∈ s, 0 ≤ h i) (g : D → ℝ) (p : ℝ) :
    ∑ i ∈ s, demand g h p i = ∑ i ∈ curved s h, demand g h p i := by
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi no
  have eq := (hp i hi).eq_of_not_lt (fun e ↦ no (mem_filter.mpr ⟨hi,e⟩))
  simp [demand,splitMass,← eq]

lemma tentative_eq (hp : ∀ i ∈ s, 0 ≤ h i) (hm : 0 ≤ m)
    (ne : (curved s h).Nonempty) (g : D → ℝ) :
    ∑ i ∈ s, demand g h (tentative s g h m) i = m := by
  rw [total_demand hp]
  exact (clip_correct g hm _ ne (fun i hi ↦ (mem_filter.mp hi).2) le_rfl).2

theorem clearing (ne : s.Nonempty) (hp : ∀ i ∈ s, 0 ≤ h i) (hm : 0 ≤ m) (g : D → ℝ) :
    Clearing s g h m (multiplier s g h m) := by
  unfold multiplier
  split
  next hf =>
    let cap := (flat s h).inf' hf g
    have smallest : ∀ i ∈ flat s h, cap ≤ g i := fun _ hi ↦ inf'_le _ hi
    have att : (cheapest s g h cap).Nonempty := by
      obtain ⟨i,hi,eq⟩ := exists_mem_eq_inf' hf g
      exact ⟨i,mem_filter.mpr ⟨hi,eq.symm⟩⟩
    split
    next hc =>
      have eq := tentative_eq hp hm hc g
      by_cases e : tentative s g h m ≤ cap
      · rw [min_eq_left e]
        have hz : surplus s g h m (tentative s g h m) = 0 := by rw [surplus,eq,sub_self]
        exact ⟨fun i hi ↦ e.trans (smallest i hi),hz.ge,fun pos ↦ False.elim (hz.not_gt pos)⟩
      · rw [min_eq_right (le_of_not_ge e)]
        exact ⟨smallest,sub_nonneg.mpr ((sum_le_sum fun i hi ↦
          demand_mono (hp i hi) (le_of_not_ge e)).trans_eq eq),fun _ ↦ att⟩
    next no =>
      have empty := not_nonempty_iff_eq_empty.mp no
      refine ⟨smallest, ?_,fun _ ↦ att⟩
      simpa only [surplus,total_demand hp,empty,sum_empty,sub_zero] using hm
  next hf =>
    have eq := tentative_eq hp hm (curved_ne ne hp hf) g
    have hz : surplus s g h m (tentative s g h m) = 0 := by rw [surplus,eq,sub_self]
    exact ⟨fun i hi ↦ False.elim (hf ⟨i,hi⟩),hz.ge,fun pos ↦ False.elim (hz.not_gt pos)⟩


def allowance (s : Finset D) (g h : D → ℝ) (m p : ℝ) (i : D) :=
  if i ∈ cheapest s g h p then surplus s g h m p / (cheapest s g h p).card else 0

def allocation (s : Finset D) (g h : D → ℝ) (m p : ℝ) (i : D) :=
  demand g h p i + allowance s g h m p i

namespace Clearing

variable (a : Clearing s g h m p)
include a

lemma allowance_nn (i : D) : 0 ≤ allowance s g h m p i := by
  unfold allowance
  split
  · exact div_nonneg a.enough (Nat.cast_nonneg _)
  · exact le_rfl

lemma allowance_sum : ∑ i ∈ s, allowance s g h m p i = surplus s g h m p := by
  rcases a.enough.eq_or_lt with e|e
  · simp [allowance,← e]
  have hne : 0 < ((cheapest s g h p).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (a.absorber e))
  have sub : cheapest s g h p ⊆ s :=
    Finset.Subset.trans (filter_subset _ _) (filter_subset _ _)
  unfold allowance
  rw [sum_ite_mem,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hne.ne']

theorem conditions (hp : ∀ i ∈ s, 0 ≤ h i) :
    Optimal s g h 0 m p (allocation s g h m p) := by
  have marginal_conditions (i) (hi : i ∈ s) :
      p ≤ marginal g h (allocation s g h m p) i ∧
      (0 < allocation s g h m p i → marginal g h (allocation s g h m p) i = p) := by
    rcases (hp i hi).eq_or_lt with e|e
    · have hn : i ∈ flat s h := mem_filter.mpr ⟨hi,e.symm⟩
      have eq : marginal g h (allocation s g h m p) i = g i := by simp [marginal,← e]
      rw [eq]
      refine ⟨a.cap i hn, fun pos ↦ ?_⟩
      by_contra no
      have miss : i ∉ cheapest s g h p := fun he ↦ no (mem_filter.mp he).2
      simp [allocation,demand,splitMass,allowance,miss,← e] at pos
    · have miss : i ∉ cheapest s g h p := fun he ↦
        e.ne' (mem_filter.mp (mem_filter.mp he).1).2
      have u : allocation s g h m p i = max 0 ((p-g i)/h i) := by
        simp [allocation,demand,splitMass,allowance,miss]
      rw [marginal,u]
      rcases le_total (g i) p with le|le
      · rw [max_eq_right (div_nonneg (sub_nonneg.mpr le) e.le),mul_div_cancel₀ _ e.ne']
        constructor <;> intros <;> linarith
      · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) e.le)]
        simp [le]
  refine ⟨⟨?_, fun i _ ↦ add_nonneg (le_max_left _ _) (a.allowance_nn i)⟩,
    fun i hi ↦ (marginal_conditions i hi).1,fun i hi ↦ (marginal_conditions i hi).2⟩
  unfold allocation
  rw [sum_add_distrib,a.allowance_sum,surplus,add_sub_cancel]

end Clearing


def waterPrice (s : Finset D) (g h l : D → ℝ) (m : ℝ) :=
  multiplier s (marginal g h l) h (m-∑ i ∈ s, l i)

def water (s : Finset D) (g h l : D → ℝ) (m : ℝ) (i : D) :=
  l i + allocation s (marginal g h l) h (m-∑ i ∈ s, l i) (waterPrice s g h l m) i

lemma water_optimal (g : D → ℝ) (ne : s.Nonempty) (hp : ∀ i ∈ s, 0 ≤ h i)
    (hm : (∑ i ∈ s, l i) ≤ m) :
    Optimal s g h l m (waterPrice s g h l m) (water s g h l m) := by
  let p := waterPrice s g h l m
  let d := allocation s (marginal g h l) h (m-∑ i ∈ s, l i) p
  have a : Optimal s (marginal g h l) h 0 (m-∑ i ∈ s, l i) p d :=
    (clearing ne hp (sub_nonneg.mpr hm) _).conditions hp
  have eq (i) : marginal g h (water s g h l m) i = marginal (marginal g h l) h d i := by
    change g i + h i * (l i + d i) = g i + h i * l i + h i * d i
    ring
  refine ⟨⟨?_,fun i hi ↦ le_add_of_nonneg_right (a.feasible.2 i hi)⟩, ?_, ?_⟩
  · change (∑ i ∈ s, (l i + d i)) = m
    rw [sum_add_distrib,a.feasible.1,add_sub_cancel]
  · intro i hi
    rw [eq]
    exact a.above _ hi
  · intro i hi le
    rw [eq]
    change l i < l i + d i at le
    exact a.tight _ hi (show 0 < d i by linarith)

theorem waterfill (g : D → ℝ) (ne : s.Nonempty) (hp : ∀ i ∈ s, 0 ≤ h i)
    (hm : (∑ i ∈ s, l i) ≤ m) :
    water s g h l m ∈ constrained s l m ∧
    IsMinOn (quad s g h) (constrained s l m) (water s g h l m) :=
  ⟨(water_optimal g ne hp hm).feasible, (water_optimal g ne hp hm).minimum hp⟩

end
end AdaptiveFTRL.Solver
