import AdaptiveFTRL.Dilated

/-!
# A path update for the uniform-reference method in Appendix E

An information set belongs to its own subtree. The rate at an ancestor
therefore depends on changes at the sampled descendants as well as on
its own mean count.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X D : Type} [Fintype X] [Fintype D] (f : Forest X D)

inductive Desc : X → X → Prop
  | self (x) : Desc x x
  | next {x y z e} : e ∈ f.menu x → y ∈ f.children e → Desc y z → Desc x z

def subtree (x : X) := univ.filter (f.Desc x)

lemma contains (x : X) : x ∈ f.subtree x := by simp [subtree, Desc.self]

def meanCount (n : D → ℝ) (x : X) :=
  (∑ e ∈ f.menu x, n e) / (f.menu x).card

def peak (n : D → ℝ) (x : X) :=
  (f.subtree x).sup' ⟨x, f.contains x⟩ (f.meanCount n)

theorem peak_le (n : D → ℝ) (x : X) (b : ℝ) :
    f.peak n x ≤ b ↔ ∀ y, f.Desc x y → f.meanCount n y ≤ b := by
  simp [peak, sup'_le_iff, subtree]

theorem peak_rec (n : D → ℝ) (x : X) (b : ℝ) :
    f.peak n x ≤ b ↔ f.meanCount n x ≤ b ∧
      ∀ e ∈ f.menu x, ∀ y ∈ f.children e, f.peak n y ≤ b := by
  rw [f.peak_le]
  constructor
  · exact fun h ↦ ⟨h x (.self _), fun _ he y hy ↦ (f.peak_le n y b).mpr
      (fun _ hz ↦ h _ (.next he hy hz))⟩
  · rintro ⟨hx, ha⟩ z hz
    cases hz with
    | self => exact hx
    | next he hy hs => exact (f.peak_le _ _ _).mp (ha _ he _ hy) _ hs

lemma peak_nn {n : D → ℝ} (hn : ∀ e, 0 ≤ n e) (x : X) : 0 ≤ f.peak n x := by
  refine le_trans ?_ ((f.peak_le n x _).mp le_rfl x (.self _))
  exact div_nonneg (sum_nonneg fun i _ ↦ hn i) (by positivity)

lemma peak_mono {n m : D → ℝ} (hn : ∀ e, n e ≤ m e) (x : X) :
    f.peak n x ≤ f.peak m x := by
  rw [f.peak_le]
  intro y hy
  exact le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (s := f.menu y) fun e _ ↦ hn e) (Nat.cast_nonneg _))
      ((f.peak_le m x _).mp le_rfl y hy)

variable {f} {x : X} {n m : D → ℝ}

/-- A single pass updates the maximum. All other child subtrees retain
their previous maximum, even if there are several children per action. -/
theorem peak_step (hn : ∀ e, n e ≤ m e) (V : Finset X)
    (hV : ∀ e ∈ f.menu x, ∀ y ∈ f.children e, y ∉ V → f.peak m y = f.peak n y)
    (b : ℝ) :
    f.peak m x ≤ b ↔ f.peak n x ≤ b ∧ f.meanCount m x ≤ b ∧
      ∀ e ∈ f.menu x, ∀ y ∈ f.children e, y ∈ V → f.peak m y ≤ b := by
  constructor
  · intro hm
    have a := (f.peak_rec m x b).mp hm
    exact ⟨(f.peak_mono hn x).trans hm,a.1,fun e he y hy _ ↦ a.2 e he y hy⟩
  · rintro ⟨old,here,next⟩
    refine (f.peak_rec m x b).mpr ⟨here, ?_⟩
    intro e he y hy
    by_cases h : y ∈ V
    · exact next e he y hy h
    rw [hV e he y hy h]
    exact ((f.peak_rec n x b).mp old).2 e he y hy

variable (f)

def adaptive (L n : D → ℝ) (η : ℝ) (hn : ∀ e, 0 ≤ n e) (he : 0 < η) :
    Dilated f where
  cost := L
  inv x := (1 + f.peak n x) / η
  ref e := 1 / ((f.menu (f.own e)).card : ℝ)
  rate_pos x := div_pos (add_pos_of_pos_of_nonneg one_pos (f.peak_nn hn x)) he
  ref_pos e := one_div_pos.mpr (by exact_mod_cast card_pos.mpr (f.live _))
  ref_sum x := by
    calc
      _ = ∑ _ ∈ f.menu x, 1 / ((f.menu x).card : ℝ) :=
        sum_congr rfl fun e h ↦ by rw [(f.menu_mem e x).mp h]
      _ = 1 := by
        have hp : 0 < ((f.menu x).card : ℝ) := by exact_mod_cast card_pos.mpr (f.live x)
        rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hp.ne']

variable {f}

/-- A path contains all predecessors of every visited menu. -/
def ClosedPath (f : Forest X D) (V : Finset X) :=
  ∀ x ∉ V, ∀ e ∈ f.menu x, ∀ y ∈ f.children e, y ∉ V

lemma ClosedPath.away {V : Finset X} (hV : f.ClosedPath V) (hx : x ∉ V)
    {y : X} (hy : f.Desc x y) : y ∉ V := by
  induction hy with
  | self => exact hx
  | next he hj _ ih => exact ih (hV _ hx _ he _ hj)

lemma ClosedPath.unchanged {V : Finset X} (hV : f.ClosedPath V)
    (same : ∀ e, f.own e ∉ V → m e = n e) (hx : x ∉ V) :
    f.peak m x = f.peak n x := by
  apply sup'_congr _ rfl
  intro y hy
  have hn := hV.away hx (mem_filter.mp hy).2
  exact congrArg (· / ((f.menu y).card : ℝ))
    (sum_congr rfl fun e he ↦ same e (by rwa [(f.menu_mem e y).mp he]))

/-- The cached child values and conditional distributions outside the
path are still optimal after updating the observed losses and reaches. -/
theorem off_path {V : Finset X} (hV : f.ClosedPath V)
    {L M : D → ℝ} {η : ℝ} (he : 0 < η) (hn : ∀ i, 0 ≤ n i) (hm : ∀ i, 0 ≤ m i)
    (noCount : ∀ e, f.own e ∉ V → m e = n e)
    (noLoss : ∀ e, f.own e ∉ V → M e = L e) (hx : x ∉ V) :
    (f.adaptive M m η hm he).value x = (f.adaptive L n η hn he).value x ∧
      ∀ e ∈ f.menu x, (f.adaptive M m η hm he).policy e =
        (f.adaptive L n η hn he).policy e := by
  let a := f.adaptive M m η hm he
  let b := f.adaptive L n η hn he
  suffices h : ∀ y, y ∉ V → a.value y = b.value y ∧
      ∀ e ∈ f.menu y, a.policy e = b.policy e from h x hx
  intro y
  apply f.post_induction (fun z ↦ z ∉ V → a.value z = b.value z ∧
    ∀ e ∈ f.menu z, a.policy e = b.policy e) _ y
  intro z ih hz
  have rate : a.inv z = b.inv z := by simp [a,b,adaptive,hV.unchanged noCount hz]
  have wt : ∀ e ∈ f.menu z, a.weight a.value e = b.weight b.value e := by
    intro e he'
    have hs : f.below a.value e = f.below b.value e :=
      sum_congr rfl fun i hi ↦ (ih e he' i hi (hV _ hz e he' i hi)).1
    have cost : a.cost e = b.cost e := noLoss e (by rwa [(f.menu_mem e z).mp he'])
    have ref : a.ref e = b.ref e := rfl
    rw [Dilated.weight, Dilated.weight, hs, cost, ref, (f.menu_mem e z).mp he', rate]
  have part : a.partition a.value z = b.partition b.value z := sum_congr rfl wt
  constructor
  · rw [a.value_eq z,b.value_eq z,rate,part]
  · intro i hi
    rw [Dilated.policy,Dilated.policy,wt i hi,(f.menu_mem i z).mp hi,part]

end
end AdaptiveFTRL.Solver.Forest
