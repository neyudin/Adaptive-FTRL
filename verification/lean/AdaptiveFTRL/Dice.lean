import Mathlib

/-!
# Information sets and actions in Liar's dice

With s possible faces, the two quantities and s faces give 2s ordered
bids. A public history is a set of bids read in increasing order. Its
parity determines the player to act. An action either appends a strictly
larger bid or challenges the current bid, which requires a nonempty history.
-/

namespace AdaptiveFTRL.Dice

open Finset Fintype
noncomputable section
set_option autoImplicit false

abbrev History (m : ℕ) := Finset (Fin m)
variable {m : ℕ}

def turn (h : History m) : Bool := decide (h.card % 2 = 1)

def toggle (a : Fin m) (h : History m) := if a ∈ h then h.erase a else insert a h

lemma flip {a : Fin m} {h : History m} (ha : a ∉ h) :
    turn (insert a h) = !turn h := by
  unfold turn
  rw [card_insert_of_notMem ha]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

lemma change (a : Fin m) (h : History m) : turn (toggle a h) = !turn h := by
  by_cases ha : a ∈ h
  · have hi := flip (notMem_erase a h)
    rw [insert_erase ha] at hi
    rw [toggle, if_pos ha,hi,Bool.not_not]
  · rw [toggle, if_neg ha,flip ha]

lemma twice (a : Fin m) (h : History m) : toggle a (toggle a h) = h := by
  by_cases ha : a ∈ h <;> simp [toggle,ha,insert_erase]

lemma halves (a : Fin m) (p : Bool) :
    2 * Fintype.card {h : History m // turn h = p} = 2^m := by
  let f : {h : History m // turn h = p} ≃ {h : History m // ¬turn h = p} :=
    { toFun := fun h ↦ ⟨toggle a h.val, by rw [change,h.property]; simp⟩
      invFun := fun h ↦ ⟨toggle a h.val, by have hc := h.property; rw [change]; cases p <;> simp_all⟩
      left_inv := fun h ↦ Subtype.ext (twice a h.val)
      right_inv := fun h ↦ Subtype.ext (twice a h.val) }
  have he := Fintype.card_congr f
  rw [Fintype.card_subtype_compl,Fintype.card_finset,Fintype.card_fin] at he
  have le := Fintype.card_subtype_le (fun h : History m ↦ turn h = p)
  rw [Fintype.card_finset,Fintype.card_fin] at le
  omega

abbrev Raise (m : ℕ) (p : Bool) :=
  {v : History m × Fin m // turn v.1 = p ∧ ∀ i ∈ v.1, i < v.2}

abbrev Challenge (m : ℕ) (p : Bool) := {h : History m // turn h = p ∧ h ≠ ∅}

abbrev Choice (m : ℕ) (p : Bool) := Raise m p ⊕ Challenge m p

abbrev Record (m : ℕ) := {h : History m // h ≠ ∅}

variable {p : Bool}

def addBid (v : Raise m p) : History m := insert v.val.2 v.val.1

lemma fresh (v : Raise m p) : v.val.2 ∉ v.val.1 :=
  fun h ↦ lt_irrefl _ (v.property.2 _ h)

lemma switched (v : Raise m p) : turn (addBid v) ≠ p := by
  rw [addBid,flip (fresh v),v.property.1]
  simp

lemma largest (v : Raise m p) (h : (addBid v).Nonempty) : (addBid v).max' h = v.val.2 := by
  apply (max'_eq_iff _ _ _).mpr
  refine ⟨mem_insert_self _ _,fun j hj ↦ ?_⟩
  rcases mem_insert.mp hj with rfl | l
  · exact le_rfl
  · exact (v.property.2 j l).le

def record : Choice m p → Record m
  | .inl v => ⟨addBid v, insert_ne_empty _ _⟩
  | .inr h => ⟨h.val,h.property.2⟩

lemma append_injective {v w : Raise m p} (e : addBid v = addBid w) : v = w := by
  have hm : v.val.2 = w.val.2 := by
    have hv : (addBid v).Nonempty := insert_nonempty _ _
    rw [← largest v hv]
    simp_rw [e]
    exact largest w _
  apply Subtype.ext
  refine Prod.ext ?_ hm
  have h := congrArg (fun s ↦ (s : History m).erase v.val.2) e
  change (addBid v).erase v.val.2 = (addBid w).erase v.val.2 at h
  rwa [addBid,erase_insert (fresh v),hm,addBid,erase_insert (fresh w)] at h

/-- From any nonempty history, its parity tells whether the last bid
was just made by p or is about to be challenged by p. -/
theorem unique_record : Function.Bijective (record (m := m) (p := p)) := by
  constructor
  · rintro (v|h) (w|k) he
    · exact congrArg Sum.inl (append_injective (congrArg Subtype.val he))
    · have e : addBid v = k.val := congrArg Subtype.val he
      exact (switched v (e ▸ k.property.1)).elim
    · have e : addBid w = h.val := congrArg Subtype.val he.symm
      exact (switched w (e ▸ h.property.1)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun u : Record m ↦ u.val) he))
  · rintro ⟨s,hs⟩
    by_cases h : turn s = p
    · exact ⟨.inr ⟨s,h,hs⟩,rfl⟩
    · have hn := nonempty_iff_ne_empty.mpr hs
      let a := s.max' hn
      have ha : a ∈ s := max'_mem s hn
      have hh : turn (s.erase a) = p := by
        have hf := flip (notMem_erase a s)
        rw [insert_erase ha] at hf
        cases p <;> cases ht : turn (s.erase a) <;> simp_all
      let v : Raise m p :=
        ⟨(s.erase a,a), hh, fun _ l ↦ lt_max'_of_mem_erase_max' s hn l⟩
      exact ⟨.inl v,Subtype.ext (insert_erase ha)⟩

/-- The private die is visible at every menu. -/
abbrev Menus (s : ℕ) (p : Bool) := Fin s × {h : History (2*s) // turn h = p}

abbrev Actions (s : ℕ) (p : Bool) := Fin s × Choice (2*s) p

theorem counts (s : ℕ) (hs : 0 < s) (p : Bool) :
    Fintype.card (Menus s p) = s * 2^(2*s-1) ∧
    Fintype.card (Actions s p) = s * (2^(2*s)-1) := by
  constructor
  · unfold Menus
    rw [Fintype.card_prod,Fintype.card_fin]
    have h := halves (m := 2*s) ⟨0,by omega⟩ p
    have he : 2^(2*s) = 2*2^(2*s-1) := by
      nth_rw 1 [show 2*s = 2*s-1+1 by omega]
      rw [pow_succ,mul_comm]
    rw [he] at h
    exact congrArg (s * ·) (by omega)
  · unfold Actions
    rw [Fintype.card_prod,Fintype.card_fin,
      Fintype.card_congr (Equiv.ofBijective _ unique_record)]
    unfold Record
    rw [Fintype.card_subtype_compl (fun h : History (2*s) ↦ h = ∅),
      Fintype.card_subtype_eq,Fintype.card_finset,Fintype.card_fin]

theorem benchmarks (p : Bool) :
    Fintype.card (Menus 4 p) = 512 ∧ Fintype.card (Actions 4 p) = 1020 ∧
    Fintype.card (Menus 6 p) = 12288 ∧ Fintype.card (Actions 6 p) = 24570 := by
  obtain ⟨h₄,k₄⟩ := counts 4 (by decide) p
  obtain ⟨h₆,k₆⟩ := counts 6 (by decide) p
  exact ⟨h₄,k₄,h₆,k₆⟩

end
end AdaptiveFTRL.Dice
