import AdaptiveFTRL.Epochs

/-!
# Independent restarts and the first joint pass

Each epoch can have a different finite sample space. We only need the product through the
first deterministic epoch whose bounds pass with the full action counts. That epoch is an
analysis device. The stopping rule itself reads just a pair of bits after each epoch.
-/

namespace AdaptiveFTRL.Epoch

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {H J : ℕ} {δ ε : ℝ}
variable {X : ℕ → Type} [∀ j, Fintype (X j)]

abbrev Sequence (X : ℕ → Type) (J : ℕ) := (j : Fin (J+1)) → X j.val

def joint (p : ∀ j, X j → ℝ) (ω : Sequence X J) := ∏ j, p j.val (ω j)

structure ProductLaw (p : ∀ j, X j → ℝ) (J : ℕ) : Prop where
  pos : ∀ ω : Sequence X J, 0 ≤ joint p ω
  norm : ∑ ω : Sequence X J, joint p ω = 1
  independent : ∀ B : (j : Fin (J+1)) → X j.val → Prop,
    (∑ ω : Sequence X J, if ∀ j, B j (ω j) then joint p ω else 0) =
    ∏ j, (∑ x, if B j x then p j.val x else 0)
  marginal : ∀ j : Fin (J+1), ∀ B : X j.val → Prop,
    (∑ ω : Sequence X J, if B (ω j) then joint p ω else 0) =
    ∑ x, if B x then p j.val x else 0

lemma product (p : ∀ j, X j → ℝ) (hp : ∀ j x, 0 ≤ p j x) (hn : ∀ j, ∑ x, p j x = 1)
    (J : ℕ) : ProductLaw p J := by
  have independent (B : (j : Fin (J+1)) → X j.val → Prop) :
      (∑ ω : Sequence X J, if ∀ j, B j (ω j) then joint p ω else 0) =
      ∏ j, (∑ x, if B j x then p j.val x else 0) := by
    rw [Fintype.prod_sum (fun j x ↦ if B j x then p j.val x else 0)]
    apply sum_congr rfl
    intro ω _
    by_cases h : ∀ j, B j (ω j)
    · rw [if_pos h]
      exact prod_congr rfl fun j _ ↦ (if_pos (h j)).symm
    · rw [if_neg h]
      obtain ⟨j,hj⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm
  refine ⟨fun _ ↦ prod_nonneg fun _ _ ↦ hp _ _, ?_, independent, ?_⟩
  · unfold joint
    rw [← Fintype.prod_sum (fun j : Fin (J+1) ↦ p j.val)]
    simp [hn]
  intro j B
  let C : (i : Fin (J+1)) → X i.val → Prop := fun i x ↦ ∀ h : i = j, B (h ▸ x)
  have eq (ω : Sequence X J) : (∀ i, C i (ω i)) ↔ B (ω j) := by
    constructor
    · exact fun h ↦ h j rfl
    · intro h i hi
      subst i
      exact h
  have d := independent C
  simp_rw [eq] at d
  rw [d,prod_eq_single j]
  · simp [C]
  · intro i _ ne
    simp [C,ne,hn]
  · simp

lemma risk_sum (δ : ℝ) (n : ℕ) : ∑ j ∈ range n, risk δ j = δ - δ / 2^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, risk, pow_succ]
    ring

lemma episodes (n : ℕ) : (∑ j ∈ range n, length j) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, length, pow_succ]; omega

variable {p : ∀ j, X j → ℝ}

lemma ProductLaw.selected (a : ProductLaw p J) (hd : 0 < δ) (bad : ∀ j, X j → Prop)
    (hb : ∀ j, (∑ x, if bad j x then p j x else 0) ≤ risk δ j)
    (stop : Sequence X J → Fin (J+1)) (failure : Sequence X J → Prop)
    (h : ∀ ω, failure ω → bad (stop ω).val (ω (stop ω))) :
    (∑ ω, if failure ω then joint p ω else 0) ≤ δ := by
  let cost (j : Fin (J+1)) (ω : Sequence X J) :=
    if bad j.val (ω j) then joint p ω else 0
  have pos (j) (ω) : 0 ≤ cost j ω := by unfold cost; split <;> simp [a.pos]
  calc
    _ ≤ ∑ ω, ∑ j, cost j ω := by
      refine sum_le_sum fun ω _ ↦ ?_
      split
      next hf =>
        have hs : cost (stop ω) ω = joint p ω := if_pos (h ω hf)
        conv_lhs => rw [← hs]
        exact single_le_sum (f := fun j ↦ cost j ω) (fun j _ ↦ pos j ω) (mem_univ _)
      next => exact sum_nonneg fun j _ ↦ pos j ω
    _ = ∑ j, ∑ ω, cost j ω := sum_comm
    _ ≤ ∑ j : Fin (J+1), risk δ j.val :=
      sum_le_sum fun j _ ↦ (a.marginal j (bad j.val)).trans_le (hb _)
    _ = ∑ j ∈ range (J+1), risk δ j := Fin.sum_univ_eq_sum_range _ _
    _ ≤ δ := by rw [risk_sum]; exact sub_le_self _ (by positivity)

def Pass (δ ε : ℝ) (V : ∀ j, X j → Fin 2 → Fin H → ℕ)
    (j : Fin (J+1)) (ω : Sequence X J) :=
  ∀ i, bit δ ε j.val (V j.val (ω j) i) = true

structure Stops (δ ε : ℝ) (V : ∀ j, X j → Fin 2 → Fin H → ℕ)
    (stop : Sequence X J → Fin (J+1)) : Prop where
  passes : ∀ ω, Pass δ ε V (stop ω) ω
  earliest : ∀ ω, ∀ j < stop ω, ¬ Pass δ ε V j ω
  time : ∀ j ω, stop ω ≤ j ↔ ∃ k ≤ j, Pass δ ε V k ω
  cost : ∀ ω, ∑ j ∈ range ((stop ω).val + 1), length j ≤ 2^(J+1) - 1

omit [∀ j, Fintype (X j)] in
theorem stops (hh : 0 < H) (hd : 0 < δ) (hd' : δ < 1)
    {A : Fin 2 → Fin H → ℕ} (hj : Ready δ ε A J)
    (V : ∀ j, X j → Fin 2 → Fin H → ℕ) (hc : ∀ j x i h, V j x i h ≤ A i h) :
    ∃ stop : Sequence X J → Fin (J+1), Stops δ ε V stop := by
  let S (ω : Sequence X J) := univ.filter fun j ↦ Pass δ ε V j ω
  have nonempty (ω : Sequence X J) : (S ω).Nonempty := by
    let j : Fin (J+1) := ⟨J, Nat.lt_succ_self J⟩
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,fun i ↦ decide_eq_true ?_⟩⟩
    exact (monotone hh hd hd' (hc J (ω j) i) J).trans (hj i)
  let stop := fun ω ↦ (S ω).min' (nonempty ω)
  have good (ω : Sequence X J) : Pass δ ε V (stop ω) ω :=
    (mem_filter.mp (min'_mem (S ω) (nonempty ω))).2
  have least (ω : Sequence X J) (j) (h : Pass δ ε V j ω) : stop ω ≤ j :=
    min'_le (S ω) _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨stop, good, fun ω j lt h ↦ lt.not_ge (least ω j h), ?_, ?_⟩
  · intro j ω
    exact ⟨fun h ↦ ⟨stop ω,h,good ω⟩,fun ⟨k,hk,h⟩ ↦ (least ω k h).trans hk⟩
  · intro ω
    have le : 2^((stop ω).val + 1) ≤ (2:ℕ)^(J+1) :=
      Nat.pow_le_pow_right (by decide) (stop ω).isLt
    have := episodes ((stop ω).val + 1)
    omega

def Qualifies (δ : ℝ) (V : ∀ j, X j → Fin 2 → Fin H → ℕ) (R : ∀ j, X j → Fin 2 → ℝ)
    (j : ℕ) (x : X j) :=
  ∀ i, R j x i / length j ≤ test δ j (V j x i)

/-- Selection is based solely on the bit history. The regret identity refers to the
current epoch's output, so earlier epochs are never included in the deployment average. -/
theorem selected_accuracy (hd : 0 < δ) (a : ProductLaw p J)
    {V : ∀ j, X j → Fin 2 → Fin H → ℕ} {stop : Sequence X J → Fin (J+1)}
    (st : Stops δ ε V stop) (R : ∀ j, X j → Fin 2 → ℝ) (gap : ∀ j, X j → ℝ)
    (identity : ∀ j x, (length j : ℝ) * gap j x = ∑ i, R j x i)
    (hb : ∀ j, (∑ x, if ¬ Qualifies δ V R j x then p j x else 0) ≤ risk δ j) :
    (∑ ω, if ε < gap (stop ω).val (ω (stop ω)) then joint p ω else 0) ≤ δ := by
  let bad : ∀ j, X j → Prop := fun j x ↦ ¬ Qualifies δ V R j x
  let failEvent := fun ω ↦ ε < gap (stop ω).val (ω (stop ω))
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (a.selected hd bad ?_ stop failEvent ?_)
  · intro ω _
    unfold failEvent
    split_ifs <;> rfl
  · intro j
    refine le_trans (le_of_eq (sum_congr rfl fun x _ ↦ ?_)) (hb j)
    unfold bad
    split_ifs <;> rfl
  intro ω fail good
  let j := stop ω
  have le (i) : R j.val (ω j) i / length j.val ≤ ε / 2 :=
    (good i).trans (of_decide_eq_true (st.passes ω i))
  have ii := identity j.val (ω j)
  rw [Fin.sum_univ_two] at ii
  have ht : 0 < (length j.val : ℝ) := by exact_mod_cast length_pos j.val
  have hg : ε < gap j.val (ω j) := fail
  linarith only [ii, mul_lt_mul_of_pos_left hg ht,
    (div_le_iff₀ ht).mp (le 0), (div_le_iff₀ ht).mp (le 1)]

end
end AdaptiveFTRL.Epoch
