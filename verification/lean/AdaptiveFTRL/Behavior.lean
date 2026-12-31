import AdaptiveFTRL.BestResponse
import AdaptiveFTRL.Reachable

/-!
# Local policies and realization plans

A recommendation at a menu need not be uniform when the parent mass is
zero. We show that any such recommendation gives the same history law
as its realization plan. The payoff summed over stages in the zero-episode
problem therefore gives exactly the gap used in the regret bounds.
-/

namespace AdaptiveFTRL.GameTree

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] {H : ℕ}
variable (g : GameTree N X D H)

def Policy (i : Bool) (b : D i → ℝ) :=
  (∀ e, 0 ≤ b e) ∧ ∀ x, ∑ e ∈ g.menu i x, b e = 1

def Realizes (i : Bool) (b u : D i → ℝ) :=
  u ∈ g.U i ∧ ∀ e, u e = g.base i u (g.own i e) * b e

lemma behavior_realizes {i : Bool} {u : D i → ℝ} (hu : u ∈ g.U i) :
    g.Policy i (g.behavior i u) ∧ g.Realizes i (g.behavior i u) u := by
  have fact := (Foundations.PlayLaw.result H g.nodes g.up X D g.own g.obs g.act g.par g.dep
    g.hmenu g.hdep g.hpar g.prev g.legal g.perfect g.c g.hc g.init g.kernel g.cost
    g.range_cost).2.1 i u hu
  exact ⟨⟨fun e ↦ (fact.1 e).1, fact.2⟩, hu, fun e ↦ (fact.1 e).2⟩

def realize (i : Bool) (b : D i → ℝ) :=
  (g.forest i).forward 1 (fun e m ↦ m * b e)

lemma realize_eq (i : Bool) (b : D i → ℝ) (e : D i) :
    g.realize i b e = g.base i (g.realize i b) (g.own i e) * b e :=
  (g.forest i).forward_eq 1 (fun a m ↦ m * b a) e

lemma realize_plan {i : Bool} {b : D i → ℝ} (hb : g.Policy i b) :
    g.Realizes i b (g.realize i b) := by
  refine ⟨⟨?_, (g.forest i).forward_flow 1 (fun e m ↦ m * b e) ?_⟩, g.realize_eq i b⟩
  · apply (g.forest i).forward_induction (fun e ↦ 0 ≤ g.realize i b e)
    intro e ih
    rw [g.realize_eq]
    refine mul_nonneg ?_ (hb.1 e)
    unfold base
    cases hp : g.par i (g.own i e)
    · exact zero_le_one
    · exact ih _ hp
  · intro x m
    change ∑ e ∈ g.menu i x, m * b e = m
    rw [← mul_sum, hb.2, mul_one]

lemma realize_unique {i : Bool} {b u : D i → ℝ} (h : g.Realizes i b u) :
    g.realize i b = u := by
  funext e
  apply (g.forest i).forward_induction (fun a ↦ g.realize i b a = u a) _ e
  intro a ih
  rw [g.realize_eq, h.2 a]
  unfold base
  cases hp : g.par i (g.own i a) with
  | none => rfl
  | some c => exact congrArg (· * b a) (ih c hp)


def policyLaw (a : D false → ℝ) (b : D true → ℝ) : ℕ → N → ℝ :=
  Nat.rec (motive := fun _ ↦ N → ℝ) g.c (fun _ prev z ↦
    prev (g.up z) * a (g.act false z) * b (g.act true z) * g.c z)

lemma policy_mass {a b u v} (ha : g.Realizes false a u) (hb : g.Realizes true b v)
    {t : ℕ} (ht : t ≤ H) {z : N} (hz : z ∈ g.nodes t) :
    g.policyLaw a b t z = g.chanceReach t z *
      (if t = 0 then 1 else u (g.act false z)) *
      (if t = 0 then 1 else v (g.act true z)) := by
  induction t generalizing z with
  | zero => simp [policyLaw, chanceReach]
  | succ t ih =>
    have prev := g.prev t ht z hz
    have step (i : Bool) (f w : D i → ℝ) (h : g.Realizes i f w) :
        w (g.act i z) =
          (if t = 0 then 1 else w (g.act i (g.up z))) * f (g.act i z) := by
      rw [h.2, base, g.legal t ht z hz i, g.perfect t ht _ prev i]
      split <;> rfl
    change g.policyLaw a b t (g.up z) * a (g.act false z) * b (g.act true z) * g.c z =
      g.chanceReach t (g.up z) * g.c z * _ * _
    rw [ih (Nat.le_of_succ_le ht) prev, if_neg (Nat.succ_ne_zero t),
      if_neg (Nat.succ_ne_zero t), step false a u ha, step true b v hb]
    ring

def stageReward (a : D false → ℝ) (b : D true → ℝ) :=
  ∑ j : Fin H, ∑ z ∈ g.nodes (j.val + 1), g.policyLaw a b (j.val + 1) z * g.cost true z

lemma stage_reward_eq {a b u v} (ha : g.Realizes false a u) (hb : g.Realizes true b v) :
    g.stageReward a b = g.payoff u v := by
  let q := pair u v
  have feasible (i : Bool) : q i ∈ g.U i := by
    cases i
    · exact ha.1
    · exact hb.1
  have same {t : ℕ} (ht : t ≤ H) {z : N} (hz : z ∈ g.nodes t) :
      g.policyLaw a b t z = g.pathLaw q t z := by
    exact (g.policy_mass ha hb ht hz).trans
      (g.policy_mass (g.behavior_realizes ha.1).2 (g.behavior_realizes hb.1).2 ht hz).symm
  have facts := (Foundations.PlayLaw.result H g.nodes g.up X D g.own g.obs g.act g.par g.dep
    g.hmenu g.hdep g.hpar g.prev g.legal g.perfect g.c g.hc g.init g.kernel g.cost
    g.range_cost).2.2 q feasible
  unfold stageReward payoff reward
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have h := facts.2.2.1 (j.val + 1) j.isLt (g.cost true)
  calc
    _ = ∑ z ∈ g.nodes (j.val + 1), g.pathLaw q (j.val + 1) z * g.cost true z :=
      sum_congr rfl fun z hz ↦ congrArg (· * g.cost true z) (same j.isLt hz)
    _ = ∑ z ∈ g.nodes H, g.pathLaw q H z * g.cost true ((g.up^[H-(j.val+1)]) z) :=
      h.symm
    _ = _ := by
      rw [← sum_coe_sort (g.nodes H)]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [← same le_rfl y.property, g.policy_mass ha hb le_rfl y.property, if_neg g.hh.ne',
        if_neg g.hh.ne']
      rfl


def policyGap (a : D false → ℝ) (b : D true → ℝ) :=
  sSup ((fun x ↦ g.stageReward (g.behavior false x) b) '' g.U false) -
  sInf ((fun y ↦ g.stageReward a (g.behavior true y)) '' g.U true)

theorem policy_gap_eq {a b u v} (ha : g.Realizes false a u) (hb : g.Realizes true b v) :
    g.policyGap a b = g.gap u v := by
  unfold policyGap gap
  congr 2
  · apply Set.image_congr
    exact fun _ h ↦ g.stage_reward_eq (g.behavior_realizes h).2 hb
  · apply Set.image_congr
    exact fun _ h ↦ g.stage_reward_eq ha (g.behavior_realizes h).2

lemma policy_gap_range {a b} (ha : g.Policy false a) (hb : g.Policy true b) :
    g.policyGap a b ∈ Set.Icc (0 : ℝ) H := by
  have x := g.realize_plan ha
  have y := g.realize_plan hb
  rw [g.policy_gap_eq x y]
  exact g.gap_le x.1 y.1

end
end AdaptiveFTRL.GameTree
