import AdaptiveFTRL.TreeTraining
import AdaptiveFTRL.Strategic

/-!
# Locating the first reachable choice

Changes in private observations can produce many distinct forced actions before the first
choice. The definition of `active` therefore uses menu sizes along the tree, rather than a
test on the number of distinct names.
-/

namespace AdaptiveFTRL.GameTree

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H T : ℕ}
variable {K : Fin 2 → ℕ} (g : GameTree N X D H)

def active (i : Bool) (j : ℕ) :=
  ∃ k ≤ j, ∃ e ∈ g.actions i k, 2 ≤ (g.menu i (g.own i e)).card

lemma active_mono (i : Bool) {j k : ℕ} (hj : g.active i j) (hk : j ≤ k) :
    g.active i k := by
  obtain ⟨r, hr, he⟩ := hj
  exact ⟨r, hr.trans hk, he⟩

namespace Labels
variable {g} (l : g.Labels)

lemma active_two (pool : Bool) (i : Bool) {j : ℕ} (hj : j < H) (ha : g.active i j) :
    2 ≤ l.width pool i j := by
  obtain ⟨k, hk, e, he, hmenu⟩ := ha
  refine le_trans ?_ (l.width_mono pool i hj hk)
  by_contra! h
  have he' := l.singleton pool i k (hk.trans_lt hj) (Nat.le_of_lt_succ h) e he
  rw [l.rule, if_pos hmenu] at he'
  contradiction

lemma before (i : Bool) {j : ℕ} (hj : j < H) (ha : ¬ g.active i j)
    (z) (hz : z ∈ g.nodes (j+1)) : l.last i (g.act i z) = none := by
  induction j generalizing z with
  | zero =>
    have small : ¬ 2 ≤ (g.menu i (g.own i (g.act i z))).card :=
      fun hh ↦ ha ⟨0, le_rfl, _, mem_image.mpr ⟨z,hz,rfl⟩, hh⟩
    rw [l.rule, if_neg small, g.legal _ hj _ hz, g.perfect _ hj _ (g.prev _ hj _ hz)]
    rfl
  | succ j ih =>
    have small : ¬ 2 ≤ (g.menu i (g.own i (g.act i z))).card :=
      fun hh ↦ ha ⟨j+1, le_rfl, _, mem_image.mpr ⟨z,hz,rfl⟩, hh⟩
    rw [l.rule, if_neg small, g.legal _ hj _ hz, g.perfect _ hj _ (g.prev _ hj _ hz),
      if_neg (Nat.succ_ne_zero _)]
    exact ih (by omega) (fun h ↦ ha (g.active_mono _ h (by omega))) _ (g.prev _ hj _ hz)

lemma pooled_iff (i : Bool) {j : ℕ} (hj : j < H) :
    2 ≤ l.width true i j ↔ g.active i j := by
  refine ⟨fun h ↦ ?_, l.active_two true i hj⟩
  by_contra hn
  have sub : (g.actions i j).image (symbol l.last true i) ⊆ {tag (D := D) i none} := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp he
    simp [symbol, l.before i hj hn z hz]
  have hh : l.width true i j ≤ 1 := (card_le_card sub).trans_eq (card_singleton _)
  omega

end Labels

namespace Selection
variable {g} (s : g.Selection K)

def stages (i : Fin 2) := univ.filter fun j ↦ g.active (i == 1) (s.atStage i j).val

def sizeActive (i : Fin 2) := (s.stages i).card

def enumeration (i : Fin 2) : Fin (s.sizeActive i) ≃ ↥(s.stages i) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

def retained : Indices K s.sizeActive :=
  fun i j ↦ (s.enumeration i j).val

lemma retained_inj (i : Fin 2) : Function.Injective (s.retained i) :=
  Subtype.val_injective.comp (s.enumeration i).injective

lemma retained_iff (i : Fin 2) (j : Fin (K i)) :
    j ∈ Set.range (s.retained i) ↔ g.active (i == 1) (s.atStage i j).val := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (mem_filter.mp (s.enumeration i k).property).2
  · intro h
    obtain ⟨k,hk⟩ := (s.enumeration i).surjective ⟨j, mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact ⟨k, congrArg Subtype.val hk⟩

lemma retained_le (i : Fin 2) : s.sizeActive i ≤ K i := by
  simpa using Fintype.card_le_of_injective _ (s.retained_inj i)

lemma retained_two (l : g.Labels) (pool : Bool) (i : Fin 2) (j : Fin (s.sizeActive i)) :
    2 ≤ s.width l pool i (s.retained i j) :=
  l.active_two pool _ (s.atStage i _).isLt ((s.retained_iff i _).mp ⟨j,rfl⟩)

lemma sum_retained (i : Fin 2) (f : Fin (K i) → ℝ) :
    ∑ j, f (s.retained i j) = ∑ h ∈ s.stages i, f h := by
  rw [← sum_coe_sort (s.stages i) f]
  exact Fintype.sum_equiv (s.enumeration i) (fun j ↦ f (s.retained i j))
    (fun j ↦ f j.val) (fun _ ↦ rfl)

variable (l : g.Labels) (pool : Bool) (u : g.Strategies K T)

lemma fixed_mass (i : Fin 2) (h : Fin (K i)) (hn : h ∉ Set.range (s.retained i))
    (z) (hz : z ∈ g.nodes ((s.atStage i h).val+1)) (q) (hq : q ∈ g.Q K i) :
    q (h,label l pool i h z) = 1 := by
  obtain ⟨v,hv,rfl⟩ := hq
  have hm := l.before (i == 1) (s.atStage i h).isLt (mt (s.retained_iff i h).mpr hn) z hz
  change (l.code pool (i == 1) (g.act (i == 1) z) (i == 1)).elim (1 : ℝ) v = 1
  rw [l.mass_eq pool _ v hv, ← l.mass _ v hv, hm]
  rfl

lemma fixed (i : Fin 2) (ω : s.Support l pool u) :
    (s.plays l pool u i ω).Fixed T (g.Q K i) (s.retained i) where
  inj := s.retained_inj i
  pick := by
    intro h hn q hq v hv e he
    rw [← Stage.first_pick he, plays, pick_eq]
    have mem := g.node_mem (s.atStage i h)
      (g.draw ((s.trajectory l pool u i ω.val h).first e) ω.val)
    exact (s.fixed_mass l pool i h hn _ mem _ hq).trans (s.fixed_mass l pool i h hn _ mem _ hv).symm
  loss := by
    intro h hn q hq v hv t _ e he
    change s.means l pool u false i t (g.past t ω.val) (h,e) ≠ 0 at he
    obtain ⟨z,hz,_⟩ := exists_ne_zero_of_sum_ne_zero he
    obtain ⟨mem, eq⟩ := mem_filter.mp hz
    change label l pool i h z = e at eq
    rw [← eq]
    exact (s.fixed_mass l pool i h hn _ mem _ hq).trans (s.fixed_mass l pool i h hn _ mem _ hv).symm

end Selection
end
end AdaptiveFTRL.GameTree
