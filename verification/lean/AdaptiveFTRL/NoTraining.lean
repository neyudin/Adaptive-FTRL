import AdaptiveFTRL.Behavior
import AdaptiveFTRL.Minimax
import AdaptiveFTRL.Foundations.RadiusThree
import AdaptiveFTRL.Foundations.TotalLinkRadius

/-!
# The zero-episode threshold

Theorem 24 concerns expected gap. A uniform high-probability guarantee
also bounds this expectation because every gap lies between zero and
the horizon. We apply that observation to exactly the finite trees and
randomized menu recommendations of the minimax theorem.
-/

namespace AdaptiveFTRL.NoTraining

open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {H : ℕ} {Ω : Type} {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)]

abbrev Record (H : ℕ) := ℕ × (Fin H → ℕ × ℕ)
abbrev Rule (H : ℕ) (Ω : Type) := Bool → Ω → Record H → ℕ → ℕ → ℝ

def Valid (d : Rule H Ω) :=
  ∀ i w h n, (∀ a : Fin (n+1), 0 ≤ d i w h (n+1) a.val) ∧
    (∑ a : Fin (n+1), d i w h (n+1) a.val) = 1

def uniform : Rule H Ω := fun _ _ _ n _ ↦ 1 / (n : ℝ)

def budget (k : Fin H → ℕ) := ∑ j, (H-j.val)*k j

def prefixMass (k : Fin H → ℕ) (h : Fin H) :=
  ∏ j : Fin H, if j ≤ h then 1 / ((k j : ℝ)+1) else 1

def value (k l : Fin H → ℕ) :=
  ∑ h : Fin H, (1 - min (prefixMass k h) (prefixMass l h))

variable (g : GameTree N X D H)

def Fits (A B : ℕ) := ∀ i,
  (∑ h : Fin H, ((g.live (h.val+1)).image (g.act i)).card) ≤ H + if i then B else A

def Index (num : ∀ i, D i → ℕ) := ∀ i x,
  Set.BijOn (num i) (g.menu i x : Set (D i)) (Set.Iio (g.menu i x).card)

variable (d : Rule H Ω) (code : ∀ i, X i → Record H) (num : ∀ i, D i → ℕ)

def play (w : Ω) (i : Bool) (e : D i) :=
  d i w (code i (g.own i e)) (g.menu i (g.own i e)).card (num i e)

def loss (w : Ω) :=
  g.policyGap (play g d code num w false) (play g d code num w true)

lemma local_policy (hd : Valid d) (hn : Index g num) (w : Ω) (i : Bool) :
    g.Policy i (play g d code num w i) := by
  have menu (x : X i) : (∀ e ∈ g.menu i x, 0 ≤ play g d code num w i e) ∧
      ∑ e ∈ g.menu i x, play g d code num w i e = 1 := by
    obtain ⟨a,ha⟩ := g.hmenu i x
    have hp : 0 < (g.menu i x).card := card_pos.mpr ⟨a,by simp [GameTree.menu,ha]⟩
    obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have pos (e) (he : e ∈ g.menu i x) : num i e < n + 1 := by
      change num i e < n.succ
      rw [← eq]
      exact (hn i x).mapsTo he
    have act (e) (he : e ∈ g.menu i x) :
        play g d code num w i e = d i w (code i x) (n + 1) (num i e) := by
      rw [play, (mem_filter.mp he).2, eq]
    obtain ⟨nn,tot⟩ := hd i w (code i x) n
    refine ⟨fun e he ↦ ?_, ?_⟩
    · rw [act e he]
      exact nn ⟨num i e,pos e he⟩
    rw [← tot]
    refine sum_bij (fun e he ↦ (⟨num i e, pos e he⟩ : Fin (n+1))) (fun _ _ ↦ mem_univ _)
      (fun _ he _ hf h ↦ (hn i x).injOn he hf (congrArg Fin.val h)) ?_ act
    intro b _
    have lt : b.val < (g.menu i x).card := eq.symm ▸ b.isLt
    obtain ⟨e,he,eb⟩ := (hn i x).surjOn lt
    exact ⟨e,he,Fin.ext eb⟩
  exact ⟨fun e ↦ (menu (g.own i e)).1 e (by simp [GameTree.menu]), fun x ↦ (menu x).2⟩

lemma loss_range (hd : Valid d) (hn : Index g num) (w : Ω) :
    loss g d code num w ∈ Set.Icc (0 : ℝ) H :=
  g.policy_gap_range (local_policy g d code num hd hn w false)
    (local_policy g d code num hd hn w true)


variable [MeasurableSpace Ω] (μ : Measure Ω)

def Success (A B : ℕ) (ε δ : ℝ) : Prop :=
  ∀ {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] (g : GameTree N X D H),
    Fits g A B → ∀ (code : ∀ i, X i → Record H) (num : ∀ i, D i → ℕ), Index g num →
      Measurable (loss g d code num) ∧ 1 - δ ≤ μ.real {w | loss g d code num w ≤ ε}

def Expected (A B : ℕ) (r : ℝ) : Prop :=
  ∀ {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] (g : GameTree N X D H),
    Fits g A B → ∀ (code : ∀ i, X i → Record H) (num : ∀ i, D i → ℕ), Index g num →
      Integrable (loss g d code num) μ ∧ (∫ w, loss g d code num w ∂μ) ≤ r

variable [IsProbabilityMeasure μ] {A B : ℕ} {ε δ : ℝ}

lemma expectation (hd : Valid d) (he : ε ≤ H) (hs : Success d μ A B ε δ) :
    Expected d μ A B (ε + (H-ε)*δ) := by
  intro N X D ft g fits code num hn
  obtain ⟨meas,good⟩ := hs g fits code num hn
  have range := loss_range g d code num hd hn
  constructor
  · exact Integrable.of_bound meas.aestronglyMeasurable H (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (range w).1]
      exact (range w).2)
  · exact Foundations.RadiusUpper.result μ H ε δ _ he (fun _ : Unit ↦ loss g d code num)
      (fun _ ↦ meas) (fun _ ↦ range) ⟨(),le_rfl⟩ (fun _ ↦ good)

omit [∀ i, Fintype (D i)] in
/-- Nonempty support at every level follows from the initial and transition
normalizations. This supplies the default leaf of the finite-tree model. -/
private lemma leaf (nodes : ℕ → Finset N) (up : N → N) (own : ∀ i, D i → X i)
    (obs : ∀ i, N → X i) (act : ∀ i, N → D i) (menu : ∀ i x, ∃ e, own i e = x)
    (c : N → ℝ) (initial : ∑ z ∈ nodes 0, c z = 1)
    (kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
      own false a = obs false y → own true b = obs true y →
      (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1) :
    (nodes H).Nonempty := by
  suffices all : ∀ t ≤ H, (nodes t).Nonempty from all H le_rfl
  intro t ht
  induction t with
  | zero =>
    obtain ⟨z,hz,_⟩ := exists_ne_zero_of_sum_ne_zero (initial.trans_ne one_ne_zero)
    exact ⟨z,hz⟩
  | succ t ih =>
    obtain ⟨y,hy⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨a,ha⟩ := menu false (obs false y)
    obtain ⟨b,hb⟩ := menu true (obs true y)
    obtain ⟨z,hz,_⟩ := exists_ne_zero_of_sum_ne_zero
      ((kernel t ht y hy a b ha hb).trans_ne one_ne_zero)
    exact ⟨z,(mem_filter.mp hz).1⟩


/-- The expected minimax gap over finite trees equals the largest value
of the menu-size problem. At zero episodes even a shared random seed
cannot improve on uniform play. -/
theorem minimax (H A B : ℕ) (hp : 0 < H) :
    ∃ k l : Fin H → ℕ, budget k ≤ A ∧ budget l ≤ B ∧
      (∀ x y : Fin H → ℕ, budget x ≤ A → budget y ≤ B → value x y ≤ value k l) ∧
      Valid (uniform : Rule H Ω) ∧ Expected (uniform : Rule H Ω) μ A B (value k l) ∧
      ∀ (d : Rule H Ω), Valid d → ∀ r, Expected d μ A B r → value k l ≤ r := by
  obtain ⟨k,l,hk,hl,top,ok,unif,lower,_⟩ := zeroRadius H A B hp μ
  refine ⟨k,l,hk,hl,top,ok,?_,?_⟩
  · intro N X D ft g fits code num hn
    exact unif g.nodes g.up X D ft g.own g.obs g.act g.par g.dep g.hmenu g.hdep g.hpar
      g.prev g.legal g.perfect g.c g.hc g.init g.kernel (g.cost true) (g.range_cost true)
      fits code num hn
  · intro d hd r h
    apply lower d hd r
    intro N nodes up X D ft own obs act par dep menu depth earlier prev legal perfect c
      cn init kernel reward box
    let _ : ∀ i, Fintype (D i) := ft
    let cost := fun (i : Bool) z ↦ if i then reward z else 1 - reward z
    have range (i : Bool) (z : N) : cost i z ∈ Set.Icc (0 : ℝ) 1 := by
      cases i
      · exact ⟨sub_nonneg.mpr (box z).2, sub_le_self _ (box z).1⟩
      · exact box z
    obtain ⟨y,hy⟩ := leaf nodes up own obs act menu c init kernel
    let g : GameTree N X D H :=
      ⟨hp,nodes,up,own,obs,act,par,dep,menu,depth,earlier,prev,legal,perfect,c,cn,
        init,kernel,cost,range,fun _ ↦ rfl,⟨y,hy⟩⟩
    exact h g


def attainable (H A B : ℕ) := {r : ℝ | ∃ k l : Fin H → ℕ,
  budget k ≤ A ∧ budget l ≤ B ∧ value k l = r}

def radius (H A B : ℕ) := sSup (attainable H A B)

/-- The same value is a maximum over menu sizes and a minimum over
achievable expected-gap guarantees. -/
theorem extremal (H A B : ℕ) (hp : 0 < H) :
    IsGreatest (attainable H A B) (radius H A B) ∧
    IsLeast {r : ℝ | ∃ d : Rule H Ω, Valid d ∧ Expected d μ A B r} (radius H A B) ∧
    Expected (uniform : Rule H Ω) μ A B (radius H A B) := by
  obtain ⟨k,l,hk,hl,top,ok,unif,lower⟩ := minimax μ H A B hp
  have h : IsGreatest (attainable H A B) (value k l) := by
    refine ⟨⟨k,l,hk,hl,rfl⟩, ?_⟩
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact top x y hx hy
  rw [radius,h.csSup_eq]
  refine ⟨h, ⟨⟨uniform,ok,unif⟩, ?_⟩, unif⟩
  rintro r ⟨d,hd,hr⟩
  exact lower d hd r hr

/-- Every seed leads to the same gap for uniform play. -/
theorem uniform_bound (hp : 0 < H) (fits : Fits g A B) (hn : Index g num) (w : Ω) :
    loss g uniform code num w ≤ radius H A B := by
  have h := ((extremal (Measure.dirac w) H A B hp).2.2 g fits code num hn).2
  change (∫ _ : Ω, loss g uniform code num w ∂Measure.dirac w) ≤ radius H A B at h
  simpa using h

/-- A successful rule with no training implies the last inequality
of Appendix F. Its contrapositive forces at least one episode. -/
theorem necessary (hp : 0 < H) (hd : Valid d) (he : ε ≤ H) (hs : Success d μ A B ε δ) :
    radius H A B ≤ ε + (H-ε)*δ :=
  (extremal μ H A B hp).2.1.2 ⟨d,hd,expectation d μ hd he hs⟩


theorem three : radius 3 3 3 = 7/4 := by
  obtain ⟨ha,hb,eq,up⟩ := Foundations.RadiusThree.result
  have top : IsGreatest (attainable 3 3 3) (7/4) := by
    refine ⟨⟨![1,0,0], ![0,1,1], ha.le, hb.le, eq⟩, ?_⟩
    rintro _ ⟨a,b,hx,hy,rfl⟩
    exact up a b hx hy
  exact top.csSup_eq

theorem one_sided (E : ℕ) (hf : E ≤ H) :
    radius H E 0 = (E : ℝ)/2 ∧ radius H 0 E = (E : ℝ)/2 := by
  obtain ⟨_,_,_,left,right,_⟩ := Foundations.TotalLinkRadius.result H E hf
  exact ⟨left,right⟩

end
end AdaptiveFTRL.NoTraining
