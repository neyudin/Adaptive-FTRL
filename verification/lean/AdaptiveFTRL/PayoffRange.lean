import AdaptiveFTRL.TreeTraining
import AdaptiveFTRL.Foundations.PlayLaw

/-!
# The range of the deviation gap

The expected payoff is an average over complete plays, with weights fixed by the chance
kernel and the two realization plans. If all preterminal rewards are constant, only the
last reward contributes to the length of the payoff interval.
-/

namespace AdaptiveFTRL.GameTree

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H : ℕ}
variable (g : GameTree N X D H)

def leafLaw (u : D false → ℝ) (v : D true → ℝ) (y : g.Leaf) :=
  g.chance y * u (g.act false y.val) * v (g.act true y.val)

def pair (u : D false → ℝ) (v : D true → ℝ) (i : Bool) : D i → ℝ :=
  match i with
  | false => u
  | true => v

lemma law {u v} (hu : u ∈ g.U false) (hv : v ∈ g.U true) :
    (∑ y, g.leafLaw u v y) = 1 ∧ ∀ y, 0 ≤ g.leafLaw u v y := by
  have hf : ∀ i, pair u v i ∈ g.U i := by
    intro i
    cases i
    · exact hu
    · exact hv
  have h := ((Foundations.PlayLaw.result H g.nodes g.up X D g.own g.obs g.act g.par g.dep
    g.hmenu g.hdep g.hpar g.prev g.legal g.perfect g.c g.hc g.init g.kernel g.cost
    g.range_cost).2.2 (pair u v) hf).1 H le_rfl
  have hh := g.hh.ne'
  simp only [if_neg hh] at h
  refine ⟨?_, fun y ↦ (h.2 _ y.property).1.trans_eq (h.2 _ y.property).2⟩
  rw [← h.1, ← sum_coe_sort (g.nodes H)]
  exact sum_congr rfl fun y _ ↦ (h.2 _ y.property).2.symm

lemma payoff_range {r R : ℝ} (box : ∀ y, g.reward y ∈ Set.Icc r R)
    {u v} (hu : u ∈ g.U false) (hv : v ∈ g.U true) : g.payoff u v ∈ Set.Icc r R := by
  obtain ⟨norm, pos⟩ := g.law hu hv
  constructor
  · calc
      r = ∑ y, g.leafLaw u v y * r := by rw [← sum_mul, norm, one_mul]
      _ ≤ _ := sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (box y).1 (pos y)
  · calc
      _ ≤ ∑ y, g.leafLaw u v y * R :=
        sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (box y).2 (pos y)
      _ = R := by rw [← sum_mul, norm, one_mul]

lemma gap_range {r R : ℝ} (box : ∀ y, g.reward y ∈ Set.Icc r R)
    {u v} (hu : u ∈ g.U false) (hv : v ∈ g.U true) :
    g.gap u v ∈ Set.Icc 0 (R-r) := by
  have upper : ∀ a ∈ (fun b ↦ g.payoff b v) '' g.U false, a ≤ R := by
    rintro _ ⟨b,hb,rfl⟩
    exact (g.payoff_range box hb hv).2
  have lower : ∀ a ∈ g.payoff u '' g.U true, r ≤ a := by
    rintro _ ⟨b,hb,rfl⟩
    exact (g.payoff_range box hu hb).1
  have h1 : g.payoff u v ∈ (fun b ↦ g.payoff b v) '' g.U false := ⟨u,hu,rfl⟩
  have h2 : g.payoff u v ∈ g.payoff u '' g.U true := ⟨v,hv,rfl⟩
  exact ⟨sub_nonneg.mpr ((csInf_le ⟨r,lower⟩ h2).trans (le_csSup ⟨R,upper⟩ h1)),
    sub_le_sub (csSup_le ⟨_,h1⟩ upper) (le_csInf ⟨_,h2⟩ lower)⟩

lemma gap_le {u v} (hu : u ∈ g.U false) (hv : v ∈ g.U true) :
    g.gap u v ∈ Set.Icc (0 : ℝ) H := by
  have box (y : g.Leaf) : g.reward y ∈ Set.Icc (0 : ℝ) H := by
    refine ⟨sum_nonneg fun _ _ ↦ (g.range_cost true _).1, ?_⟩
    simpa [reward] using sum_le_sum (s := univ) fun j _ ↦ (g.range_cost true (g.node j y)).2
  simpa only [sub_zero] using g.gap_range box hu hv

lemma terminal_difference (terminal : g.Terminal) (x y : g.Leaf) :
    g.reward x - g.reward y = g.cost true x.val - g.cost true y.val := by
  let k : Fin H := ⟨H-1, Nat.sub_lt g.hh one_pos⟩
  have last (z : g.Leaf) : g.node k z = z.val := by
    have hk : H - (k.val+1) = 0 := by have := g.hh; unfold k; simp; omega
    rw [node, hk, Function.iterate_zero_apply]
  unfold reward
  rw [← sum_sub_distrib, sum_eq_single_of_mem k (mem_univ k) _, last, last]
  intro j _ hj
  have h : j.val+1 < H := by
    by_contra! hn
    exact hj (Fin.ext (show j.val = H-1 by omega))
  obtain ⟨b,hb⟩ := terminal j.val h
  rw [hb _ (g.node_mem j x), hb _ (g.node_mem j y), sub_self]

lemma terminal_gap (terminal : g.Terminal) {u v} (hu : u ∈ g.U false) (hv : v ∈ g.U true) :
    g.gap u v ∈ Set.Icc 0 1 := by
  let c := g.reward g.defaultLeaf - g.cost true g.defaultLeaf.val
  have box (y : g.Leaf) : g.reward y ∈ Set.Icc c (c+1) := by
    have h := g.terminal_difference terminal y g.defaultLeaf
    obtain ⟨lo, hi⟩ := g.range_cost true y.val
    unfold c
    constructor <;> linarith
  simpa using g.gap_range box hu hv

end
end AdaptiveFTRL.GameTree
