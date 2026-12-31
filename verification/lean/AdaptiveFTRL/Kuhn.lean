import Mathlib

/-!
# Exact reference checks for Kuhn poker

Cards 0, 1 and 2 are ordered from lowest to highest. The first player's
second decision comes after checking and facing a bet. Its realization
weight for calling therefore includes the probability of checking. The
second player's two menus both have unit parent mass.
-/

namespace AdaptiveFTRL.Kuhn

open Finset
noncomputable section
set_option autoImplicit false

abbrev Card := Fin 3
abbrev Plan := (Card → ℝ) × (Card → ℝ)

def row (x : Plan) := ∀ i, 0 ≤ x.1 i ∧ 0 ≤ x.2 i ∧ x.1 i + x.2 i ≤ 1

def column (y : Plan) := ∀ i, y.1 i ∈ Set.Icc (0:ℝ) 1 ∧ y.2 i ∈ Set.Icc (0:ℝ) 1

def realize (p : Plan) : Plan := (p.1, fun i ↦ (1-p.1 i)*p.2 i)

theorem behavioral (x : Plan) : row x ↔ ∃ p, column p ∧ x = realize p := by
  constructor
  · intro h
    let p : Plan := (x.1, fun i ↦ if x.1 i < 1 then x.2 i/(1-x.1 i) else 0)
    refine ⟨p,?_,?_⟩
    · intro i
      obtain ⟨ha,hb,hc⟩ := h i
      refine ⟨⟨ha,by change x.1 i ≤ 1; linarith⟩,?_⟩
      change (if x.1 i < 1 then x.2 i/(1-x.1 i) else 0) ∈ Set.Icc _ _
      split
      · refine ⟨div_nonneg hb (by linarith), (div_le_iff₀ (by linarith : 0 < 1-x.1 i)).mpr ?_⟩
        linarith
      · exact ⟨le_rfl,zero_le_one⟩
    · refine Prod.ext rfl ?_
      funext i
      obtain ⟨_,hb,hc⟩ := h i
      change x.2 i = (1-x.1 i)*(if x.1 i < 1 then x.2 i/(1-x.1 i) else 0)
      split
      · exact (mul_div_cancel₀ _ (by linarith : 1-x.1 i ≠ 0)).symm
      · linarith
  · rintro ⟨p,h,rfl⟩ i
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := h i
    have hb := sub_nonneg.mpr b
    refine ⟨a, mul_nonneg hb c, ?_⟩
    change p.1 i + (1-p.1 i)*p.2 i ≤ 1
    linarith [mul_le_mul_of_nonneg_left d hb]

/-- Chip payoff conditional on one of the six ordered deals. The terms
correspond to a fold or call after a bet, two checks, and a fold or call
after a check followed by a bet. -/
def hand (x y : Plan) (i j : Card) : ℝ :=
  let s : ℝ := if j < i then 1 else -1
  x.1 i * (1-y.2 j) + 2*s*x.1 i*y.2 j +
  s*(1-x.1 i)*(1-y.1 j) - (1-x.1 i-x.2 i)*y.1 j + 2*s*x.2 i*y.1 j

def chips (x y : Plan) : ℝ :=
  ((hand x y 0 1 + hand x y 0 2) + (hand x y 1 0 + hand x y 1 2) +
    (hand x y 2 0 + hand x y 2 1)) / 6

theorem deal (x y : Plan) :
    chips x y = (∑ i, ∑ j, if i = j then 0 else hand x y i j) / 6 := by
  simp +decide [chips,Fin.sum_univ_three]

private lemma top_val (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl

def first : Plan := (![1/3,0,1], ![0,2/3,0])

def second : Plan := (![1/3,0,1], ![0,1/3,1])

theorem saddle :
    row first ∧ column second ∧ chips first second = -1/18 ∧
    (∀ x, row x → chips x second ≤ -1/18) ∧
    (∀ y, column y → -1/18 ≤ chips first y) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [first]
  · intro i
    fin_cases i <;> norm_num [second]
  · simp +decide [chips,hand,top_val,first,second]
    norm_num
  · intro x hx
    simp +decide [chips,hand,top_val,second]
    linarith only [(hx 1).1,(hx 0).2.1,(hx 2).2.2]
  · intro y hy
    simp +decide [chips,hand,top_val,first]
    linarith only [(hy 2).1.2,(hy 0).2.1,(hy 2).2.2]

def uniformPolicy : Plan := (fun _ ↦ 1/2, fun _ ↦ 1/2)

def normalized (x y : Plan) := 1/2 + chips x y / 4

theorem uniform :
    let x := realize uniformPolicy
    let y := uniformPolicy
    row x ∧ column y ∧ chips x y = 1/8 ∧
    ∃ a b : ℝ,
      IsGreatest {u | ∃ v, row v ∧ normalized v y = u} a ∧
      IsLeast {u | ∃ v, column v ∧ normalized x v = u} b ∧ a-b = 11/48 := by
  intro x y
  have hy : column y := by
    intro i
    norm_num [y,uniformPolicy]
  refine ⟨(behavioral x).mpr ⟨y,hy,rfl⟩, hy, ?_, 5/8, 19/48, ⟨?_,?_⟩, ⟨?_,?_⟩, by norm_num⟩
  · simp +decide [x,y,uniformPolicy,realize,chips,hand]
    norm_num
  · refine ⟨(fun _ ↦ 1, fun _ ↦ 0), fun _ ↦ ⟨zero_le_one,le_rfl,by simp⟩, ?_⟩
    simp +decide [y,uniformPolicy,normalized,chips,hand]
    norm_num
  · rintro _ ⟨v,hv,rfl⟩
    simp +decide [y,uniformPolicy,normalized,chips,hand]
    linarith only [(hv 0).2.1,(hv 0).2.2,(hv 1).2.1,(hv 1).2.2,(hv 2).2.2]
  · refine ⟨(fun _ ↦ 1, ![0,1,1]),?_,?_⟩
    · intro i
      fin_cases i <;> norm_num
    · simp +decide [x,uniformPolicy,realize,normalized,chips,hand,top_val]
      norm_num
  · rintro _ ⟨v,hv,rfl⟩
    simp +decide [x,uniformPolicy,realize,normalized,chips,hand]
    linarith only [(hv 0).1.2,(hv 1).1.2,(hv 2).1.2,(hv 0).2.1,(hv 1).2.2,(hv 2).2.2]

/-- A private card and one of two betting histories determine a menu.
Each menu has two actions. -/
theorem counts : Fintype.card (Card × Bool) = 6 ∧ Fintype.card (Card × Bool × Bool) = 12 :=
  by decide

end
end AdaptiveFTRL.Kuhn
