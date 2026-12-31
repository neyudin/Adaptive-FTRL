import AdaptiveFTRL.ExampleLog
import AdaptiveFTRL.Entropy

/-!
# Rational enclosures of the worked updates

The single observed loss in these games leads to a scalar exponential tilt. The
bounds below retain enough digits to check the rounded masses in the figure.
-/

namespace AdaptiveFTRL.Examples

open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- A closed numerical enclosure. -/
def Encloses (x lo hi : ℝ) : Prop := lo ≤ x ∧ x ≤ hi

namespace Encloses

variable {a b x y s t lo hi : ℝ}

lemma point (x : ℝ) : Encloses x x x := ⟨le_rfl, le_rfl⟩

lemma add (hx : Encloses x a b) (hy : Encloses y s t) :
    Encloses (x + y) (a + s) (b + t) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma times (hx : Encloses x a b) (hy : Encloses y s t) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    Encloses (x * y) (a * s) (b * t) :=
  ⟨mul_le_mul hx.1 hy.1 hs (ha.trans hx.1), mul_le_mul hx.2 hy.2 (hs.trans hy.1)
    (ha.trans (hx.1.trans hx.2))⟩

lemma divide (hx : Encloses x a b) (hy : Encloses y s t) (ha : 0 ≤ a) (hs : 0 < s) :
    Encloses (x / y) (a / t) (b / s) :=
  ⟨div_le_div₀ (ha.trans hx.1) hx.1 (hs.trans_le hy.1) hy.2,
    div_le_div₀ (ha.trans (hx.1.trans hx.2)) hx.2 hs hy.1⟩

lemma widen (h : Encloses x a b) (hl : lo ≤ a) (hu : b ≤ hi) :
    Encloses x lo hi := ⟨hl.trans h.1, h.2.trans hu⟩

lemma radical (hp : 0 ≤ x) (hb : 0 ≤ b) (h₁ : a^2 ≤ x) (h₂ : x ≤ b^2) :
    Encloses (√x) a b := by
  have p := sqrt_nonneg x
  have h := sq_sqrt hp
  constructor <;> nlinarith

/-- The cubic error bound is enough for the changes in mass. -/
lemma tilt (hx : Encloses x a b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    Encloses (exp (-x)) (1-b+b^2/2-b^3) (1-a+a^2/2) := by
  have h := abs_le.mp (exp_bound (x := -b) (by
    rw [abs_neg, abs_of_nonneg (ha.trans (hx.1.trans hx.2))]
    exact hb) (n := 3) (by decide))
  rw [abs_neg, abs_of_nonneg (ha.trans (hx.1.trans hx.2))] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  refine ⟨le_trans ?_ (exp_le_exp.mpr (neg_le_neg hx.2)),
    (exp_le_exp.mpr (neg_le_neg hx.1)).trans (exp_lower_tail a ha)⟩
  linarith [pow_nonneg (ha.trans (hx.1.trans hx.2)) 3]


lemma diff (hx : Encloses x a b) (hy : Encloses y s t) :
    Encloses (x-y) (a-t) (b-s) := ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

lemma inv (hx : Encloses x a b) (ha : 0 < a) :
    Encloses (1/x) (1/b) (1/a) := (point 1).divide hx zero_le_one ha

lemma wt (hx : Encloses x a b) (hy : Encloses y s t) (ha : 0 < a) (hs : 0 ≤ s) :
    Encloses (inverseRate x y) (1/b + a*s) (1/a + b*t) :=
  (hx.inv ha).add (hx.times hy ha.le hs)

end Encloses

open Encloses

lemma scale₀ : scale 10000 0 = 0.01 := by
  unfold scale
  rw [show (1 + (0 : ℕ) : ℝ) / (10000 : ℕ) = 0.01 ^ 2 by norm_num, sqrt_sq (by norm_num)]

lemma scale₁ : Encloses (scale 10000 1) 0.0141421356 0.0141421357 :=
  Encloses.radical (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma scale₂ : Encloses (scale 10000 2) 0.0173205080 0.0173205081 :=
  Encloses.radical (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def I (H : ℕ) := confidence H 10000 0.05
def c (H : ℕ) := shift 10000 (I H)
def first (H : ℕ) := offset (I H) 1 (scale 10000 0) 0
def reach (H : ℕ) (v : ℝ) := 1 / (v + first H)
def w (H : ℕ) (v : ℝ) := inverseRate (scale 10000 1) (reach H v)
def tiltSize (H : ℕ) (v loss : ℝ) := loss * reach H v / (2 * w H v)
def mass (H : ℕ) (v loss : ℝ) := (v + c H) * exp (-tiltSize H v loss) - c H

lemma initial_eq (H : ℕ) : first H = 0.01 + 0.0002 * I H := by
  unfold first offset inverseRate
  rw [scale₀]
  ring

lemma first_two : Encloses (first 2) 0.01343623 0.01343624 := by
  rw [initial_eq]
  unfold I
  constructor <;> linarith [confidence_two]

lemma first_three : Encloses (first 3) 0.01351732 0.01351734 := by
  rw [initial_eq]
  unfold I
  constructor <;> linarith [confidence_three]
lemma reach_two : Encloses (reach 2 0.5) 1.9476615 1.9476616 :=
  (((point 0.5).add first_two).inv (by norm_num)).widen (by norm_num) (by norm_num)

lemma reach_three : Encloses (reach 3 0.25) 3.7948166 3.7948170 :=
  (((point 0.25).add first_three).inv (by norm_num)).widen (by norm_num) (by norm_num)

lemma entering : Encloses (reach 3 0.5) 1.9473 1.9475 :=
  (((point 0.5).add first_three).inv (by norm_num)).widen (by norm_num) (by norm_num)

lemma weight_two : Encloses (w 2 0.5) 70.73822 70.73823 :=
  (scale₁.wt reach_two (by norm_num) (by norm_num)).widen (by norm_num) (by norm_num)

lemma weight_three : Encloses (w 3 0.25) 70.76434 70.76435 :=
  (scale₁.wt reach_three (by norm_num) (by norm_num)).widen (by norm_num) (by norm_num)

lemma exponent_two : Encloses (tiltSize 2 0.5 1) 0.0137666 0.0137668 :=
  (((point 1).times reach_two (by norm_num) (by norm_num)).divide
    ((point 2).times weight_two (by norm_num) (by norm_num)) (by norm_num) (by norm_num)).widen
    (by norm_num) (by norm_num)

lemma exponent_three : Encloses (tiltSize 3 0.25 0.5) 0.0134065 0.0134066 :=
  (((point 0.5).times reach_three (by norm_num) (by norm_num)).divide
    ((point 2).times weight_three (by norm_num) (by norm_num)) (by norm_num) (by norm_num)).widen
    (by norm_num) (by norm_num)

lemma mass_two : Encloses (mass 2 0.5 1) 0.493152 0.493154 := by
  have hc : Encloses (c 2) 0.000763606 0.000763608 := by
    unfold c shift I
    push_cast
    constructor <;> linarith [confidence_two]
  have tilt := exponent_two.tilt (by norm_num) (by norm_num)
  exact ((((point 0.5).add hc).times tilt (by norm_num) (by norm_num)).diff hc).widen
    (by norm_num) (by norm_num)

lemma mass_three : Encloses (mass 3 0.25 0.5) 0.246659 0.246661 := by
  have hc : Encloses (c 3) 0.000781627 0.000781629 := by
    unfold c shift I
    push_cast
    constructor <;> linarith [confidence_three]
  have tilt := exponent_three.tilt (by norm_num) (by norm_num)
  exact ((((point 0.25).add hc).times tilt (by norm_num) (by norm_num)).diff hc).widen
    (by norm_num) (by norm_num)

end
end AdaptiveFTRL.Examples
