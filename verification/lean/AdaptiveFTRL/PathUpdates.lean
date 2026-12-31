import AdaptiveFTRL.AdaptiveMenus

/-!
# Normalizers in the path algorithms of Appendix H

The two formulas differ in their reference probabilities and their
treatment of the learning rate. The uniform-reference update subtracts
a minimum before exponentiating. In IXOMD the reference is the preceding
policy, and an observed action also carries its successor's log normalizer.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X D : Type} [Fintype X] [Fintype D] {f : Forest X D}

namespace Dilated

variable (d : Dilated f)

def adjusted (e : D) := d.cost e + f.below d.value e

def center (x : X) := (f.menu x).inf' (f.live x) d.adjusted

def scaled (e : D) := exp (-(d.adjusted e - d.center (f.own e)) / d.inv (f.own e))

def total (x : X) := ∑ e ∈ f.menu x, d.scaled e

lemma scaled_pos (e : D) : 0 < d.scaled e := exp_pos _

lemma total_bounds (x : X) : 1 ≤ d.total x ∧ d.total x ≤ (f.menu x).card := by
  obtain ⟨j, hj, hmin⟩ := exists_mem_eq_inf' (f.live x) d.adjusted
  have hone : d.scaled j = 1 := by
    rw [scaled,(f.menu_mem _ _).mp hj,center,hmin,sub_self,neg_zero,zero_div,exp_zero]
  have hle (e : D) : d.scaled e ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr (inf'_le _ (f.own_mem e)))) (d.rate_pos _).le)
  refine ⟨?_,?_⟩
  · rw [← hone]
    exact single_le_sum (f := d.scaled) (fun _ _ ↦ (d.scaled_pos _).le) hj
  · simpa [total] using sum_le_sum (s := f.menu x) (fun i _ ↦ hle i)

lemma rescaled (e : D) :
    d.weight d.value e = exp (-d.center (f.own e) / d.inv (f.own e)) * d.ref e * d.scaled e := by
  rw [weight, scaled, adjusted, mul_right_comm, ← exp_add,
    mul_comm (d.ref e)]
  congr 2
  ring

theorem uniform_step (x : X)
    (href : ∀ e ∈ f.menu x, d.ref e = 1 / (f.menu x).card) :
    d.value x = d.center x - d.inv x * log (d.total x / (f.menu x).card) ∧
    ∀ e ∈ f.menu x, d.policy e = d.scaled e / d.total x := by
  have hc : 0 < ((f.menu x).card : ℝ) := by exact_mod_cast card_pos.mpr (f.live x)
  have ht : 0 < d.total x := zero_lt_one.trans_le (d.total_bounds x).1
  have hβ := d.rate_pos x
  have factor : d.partition d.value x =
      exp (-d.center x / d.inv x) * (d.total x / (f.menu x).card) := by
    simp only [partition, total, sum_div, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [d.rescaled,href i hi,(f.menu_mem _ _).mp hi]
    ring
  constructor
  · rw [d.value_eq x,factor,log_mul (exp_pos _).ne' (div_pos ht hc).ne',log_exp]
    field_simp
    ring
  · intro e he
    rw [policy,d.rescaled,href e he,(f.menu_mem _ _).mp he,factor]
    field_simp

variable {d : Dilated f}

lemma unchanged (x : X) (h : ∀ i ∈ f.menu x, d.adjusted i = 0) :
    d.value x = 0 ∧ ∀ i ∈ f.menu x, d.policy i = d.ref i := by
  have hw (i) (hi : i ∈ f.menu x) : d.weight d.value i = d.ref i := by
    change d.ref i * exp (-d.adjusted i / d.inv (f.own i)) = d.ref i
    simp [h i hi]
  have hp : d.partition d.value x = 1 := (sum_congr rfl hw).trans (d.ref_sum x)
  refine ⟨by rw [d.value_eq, hp, log_one, mul_zero],fun i hi ↦ ?_⟩
  rw [policy,hw i hi,(f.menu_mem _ _).mp hi,hp,div_one]

def logMass (x : X) := log (d.partition d.value x)

def change (η : ℝ) (i : D) :=
  -η * d.cost i + ∑ y ∈ f.children i, d.logMass y

variable {V : Finset X} {η : ℝ}

/-- For a single constant learning rate, a child value contributes its
log normalizer to the exponent at the preceding action. -/
lemma exponent (he : 0 < η) (rate : ∀ x, d.inv x = 1 / η) (e : D) :
    -(d.cost e + f.below d.value e) / d.inv (f.own e) = d.change η e := by
  have h : f.below d.value e = -(1 / η) * ∑ y ∈ f.children e, d.logMass y := by
    rw [below,mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [d.value_eq i,rate]; rfl
  rw [h,rate,change]
  field_simp
  ring

theorem unvisited (path : f.ClosedPath V)
    (hz : ∀ i, f.own i ∉ V → d.cost i = 0) (x : X) (hx : x ∉ V) :
    d.value x = 0 ∧ ∀ i ∈ f.menu x, d.policy i = d.ref i := by
  revert hx
  apply f.post_induction (fun y ↦ y ∉ V → d.value y = 0 ∧
    ∀ i ∈ f.menu y, d.policy i = d.ref i) _ x
  intro y ih hy
  apply unchanged
  intro e he
  have h0 : f.below d.value e = 0 :=
    sum_eq_zero fun j hj ↦ (ih e he j hj (path _ hy e he j hj)).1
  rw [adjusted,h0,hz e (by rwa [(f.menu_mem _ _).mp he]),add_zero]

/-- One IXOMD update at a menu on the sampled path. The formula gives
the conditional policy and the scalar passed up the path. -/
theorem ixomd_step (path : f.ClosedPath V) (he : 0 < η) (rate : ∀ x, d.inv x = 1 / η)
    (hz : ∀ i, f.own i ∉ V → d.cost i = 0)
    {x : X} {a : D} (ha : a ∈ f.menu x)
    (others : ∀ i ∈ f.menu x, i ≠ a → d.cost i = 0 ∧ ∀ y ∈ f.children i, y ∉ V) :
    let Z := 1 - d.ref a + d.ref a * exp (d.change η a)
    0 < Z ∧ d.logMass x = log Z ∧ ∀ i ∈ f.menu x, d.policy i =
      (if i = a then d.ref i * exp (d.change η a) else d.ref i) / Z := by
  intro Z
  have h0 (i : D) (hi : i ∈ f.menu x) (hne : i ≠ a) : d.weight d.value i = d.ref i := by
    obtain ⟨hc,hu⟩ := others i hi hne
    have hb : f.below d.value i = 0 :=
      sum_eq_zero fun y hy ↦ (unvisited path hz y (hu y hy)).1
    simp [weight,hc,hb]
  have hw : d.weight d.value a = d.ref a * exp (d.change η a) := by
    rw [weight,exponent he rate]
  have partition_eq : d.partition d.value x = Z := by
    have s := d.ref_sum x
    rw [← add_sum_erase _ _ ha] at s
    unfold partition
    rw [← add_sum_erase _ _ ha,hw]
    have rest : ∑ i ∈ (f.menu x).erase a, d.weight d.value i =
        ∑ i ∈ (f.menu x).erase a, d.ref i :=
      sum_congr rfl fun i h ↦ h0 i (mem_erase.mp h).2 (mem_erase.mp h).1
    rw [rest]
    unfold Z
    linarith
  refine ⟨partition_eq ▸ d.partition_pos d.value x, by rw [logMass,partition_eq], ?_⟩
  intro i hi
  rw [policy,(f.menu_mem _ _).mp hi,partition_eq]
  by_cases u : i = a
  · rw [u,if_pos rfl,hw]
  · rw [if_neg u,h0 i hi u]

end Dilated
end
end AdaptiveFTRL.Solver.Forest
