import Mathlib

/-!
# Leduc poker with the two suits distinguished

A player sees the private card and, from the second round on, the public
card. The other private card is hidden. Counts of information sets branch
over five possible public cards for a given player. Counts of terminal
histories branch over four after the ordered private deal has been fixed.
-/

namespace AdaptiveFTRL.Leduc

noncomputable section
set_option autoImplicit false

abbrev Card := Fin 6
abbrev Different (a : Card) := {b : Card // b ≠ a}
abbrev Available (a b : Card) := {c : Card // c ≠ a ∧ c ≠ b}

lemma different (a : Card) : Fintype.card (Different a) = 5 := by
  unfold Different
  rw [Fintype.card_subtype_compl (fun b ↦ b = a), Fintype.card_subtype_eq,Fintype.card_fin]

lemma available (a b : Card) (h : a ≠ b) : Fintype.card (Available a b) = 4 := by
  rw [show Fintype.card (Available a b) = ((Finset.univ.erase a).erase b).card by
    unfold Available
    rw [Fintype.card_subtype]
    congr 1
    ext c
    simp [and_comm]]
  rw [Finset.card_erase_of_mem (by simp [Ne.symm h]),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]

/-- Each observable pair has an admissible hidden card. -/
theorem realizable (a c : Card) (h : a ≠ c) : ∃ b : Card, b ≠ a ∧ c ≠ b := by
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Available a c) by
    rw [available _ _ h]; decide)
  exact ⟨b.val,b.property.1,b.property.2.symm⟩

/-- Count the menus and actions of either player, or the leaves of the
full game, by giving a weight to each menu and to each terminal history. -/
structure Weight where
  menu : Bool → ℕ → ℕ
  leaf : ℕ

namespace Weight

def capped (w : Weight) (p : Bool) (finish : ℕ) :=
  w.menu p 2 + w.leaf + finish

def facing (w : Weight) (p : Bool) (finish : ℕ) :=
  w.menu p 3 + w.leaf + finish + w.capped (!p) finish

/-- At the start the first player checks or raises. After a check the
second player may check or raise. After the second raise the only
remaining choices are to fold and to call. -/
def round (w : Weight) (finish : ℕ) :=
  w.menu false 2 + (w.menu true 2 + finish + w.facing false finish) + w.facing true finish

lemma round_count (w : Weight) (k : ℕ) :
    w.round k = (w.menu false 2*2 + w.menu false 3) +
      (w.menu true 2*2 + w.menu true 3) + 4*w.leaf + 5*k := by
  simp only [round,facing,capped,Bool.not_false,Bool.not_true]
  ring

end Weight

def menus (p : Bool) : Weight := ⟨fun q _ ↦ if p = q then 1 else 0,0⟩

def actions (p : Bool) : Weight := ⟨fun q n ↦ if p = q then n else 0,0⟩

def terminals : Weight := ⟨fun _ _ ↦ 0,1⟩

def observed (w : Weight) :=
  ∑ a : Card, w.round (Fintype.card (Different a) * w.round 0)

def histories :=
  ∑ a : Card, ∑ b : Different a,
    terminals.round (Fintype.card (Available a b.val) * terminals.round 1)

theorem counts (p : Bool) :
    observed (menus p) = 468 ∧ observed (actions p) = 1092 ∧ histories = 5520 := by
  have ht : histories = 5520 := by
    have h (a : Card) (b : Different a) : Fintype.card (Available a b.val) = 4 :=
      available _ _ b.property.symm
    simp [histories,h,Weight.round_count,terminals]
  refine ⟨?_,?_,ht⟩ <;>
    cases p <;> simp [observed,Weight.round_count,actions,menus]

/-- At most two raises per round can be charged to one player's stack.
The initial ante is one chip. -/
lemma stake (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) : 1 + 2*a + 4*b ≤ 13 := by omega

theorem payoff_range (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (u : ℝ)
    (h : |u| ≤ ↑(1 + 2*a + 4*b : ℕ)) : 1/2 + u/26 ∈ Set.Icc (0:ℝ) 1 := by
  have hs : ((1 + 2*a + 4*b : ℕ) : ℝ) ≤ 13 := by exact_mod_cast stake a b ha hb
  obtain ⟨l,r⟩ := abs_le.mp (h.trans hs)
  constructor <;> linarith

end
end AdaptiveFTRL.Leduc
