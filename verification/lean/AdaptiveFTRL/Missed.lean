import AdaptiveFTRL.Model

/-!
# A zero-outcome record for a hidden action

The null experiment never produces a success. In alternative `j`, the probability of
success on a pull of action `j` is `b`. After averaging over the seed and the null law, we
obtain one vector of pull counts and one recommendation to which the search and
random-hit arguments can both be applied.
-/

namespace AdaptiveFTRL.Learning

open Finset Real MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {k T : ℕ} {b d ε δ : ℝ} {Z S : Type} [Fintype Z]

def past (t : ℕ) (x : Fin T → Z) (j : Fin T) := if j.val < t then some (x j) else none

omit [Fintype Z] in
lemma past_eq (t : ℕ) (x : Fin T → Z) (j : Fin T) (h : j.val < t) : past t x j = some (x j) :=
  if_pos h

lemma normalized [Nonempty Z] (K : ℕ → (Fin T → Option Z) → Z → ℝ)
    (ps : ∀ t, t < T → ∀ σ, (∑ y, K t σ y) = 1) :
    ∑ ω : Fin T → Z, ∏ t : Fin T, K t.val (past t.val ω) (ω t) = 1 := by
  let _ : Inhabited Z := Classical.inhabited_of_nonempty inferInstance
  let Tape := Fin T → Z
  let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else default
  let wt := fun n (x : Tape) => ∏ t ∈ range n, K t (past t x) (draw t x)
  let C := (Fintype.card Z : ℝ)
  have cp : 0 < C := by unfold C; exact_mod_cast (Fintype.card_pos (α:=Z))
  let rep := fun (t : Fin T) (x : Tape) (y : Z) => Function.update x t y
  have old (t : Fin T) (x : Tape) (y) (r : ℕ) (le : r ≤ t.val) :
      past r (rep t x y) = past r x := by
    funext j
    by_cases h : j.val < r
    · have ne : j ≠ t := fun jt => by rw [jt] at h; omega
      simp only [past,rep,Function.update_apply,ne,if_false]
    · simp [past,h]
  have before (t : Fin T) (x : Tape) (y) (r : ℕ) (lt : r < t.val) :
      draw r (rep t x y) = draw r x := by
    have hr : r < T := lt.trans t.isLt
    have ne : (⟨r,hr⟩:Fin T) ≠ t := fun eq => by
      have e : r = t.val := congrArg Fin.val eq
      omega
    simp [draw,hr,rep,ne]
  have frozen (t : Fin T) (x : Tape) (y) :
      wt t.val (rep t x y) = wt t.val x := by
    apply prod_congr rfl
    intro r hr
    rw [old t x y r (mem_range.mp hr).le,before t x y r (mem_range.mp hr)]
  have now (t : Fin T) (x : Tape) (y) : draw t.val (rep t x y) = y := by
    simp [draw,t.isLt,rep]
  have exchange (t : Fin T) (f : Tape → ℝ) :
      C * ∑ x, f x = ∑ x, ∑ y : Z, f (rep t x y) := by
    let g := fun p : Tape × Z => (rep t p.1 p.2, p.1 t)
    have inv : Function.Involutive g := by
      rintro ⟨x,y⟩
      simp [g,rep]
    have eq := Fintype.sum_equiv (inv.toPerm g) (fun p => f (rep t p.1 p.2))
      (fun p => f p.1) (fun _ => rfl)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
    simpa only [C,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using eq.symm
  have one (t : Fin T) (f : Tape → ℝ) :
      C * ∑ x, wt (t.val+1) x * f x =
        ∑ x, wt t.val x * ∑ y, K t.val (past t.val x) y * f (rep t x y) := by
    rw [exchange t]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    have upd (u : Tape) : wt (t.val+1) u = wt t.val u * K t.val (past t.val u) (draw t.val u) :=
      prod_range_succ _ _
    rw [upd,frozen,old t x y _ le_rfl,now,mul_assoc]
  have projection (s : ℕ) (hs : s ≤ T) (f : Tape → ℝ)
      (hp : ∀ j : Fin T, s ≤ j.val → ∀ x y, f (rep j x y) = f x) :
      C^(T-s) * ∑ x, wt T x * f x = ∑ x, wt s x * f x := by
    have pastOnly (t : Fin T) (le : s ≤ t.val) :
        C * ∑ x, wt (t.val+1) x * f x = ∑ x, wt t.val x * f x := by
      rw [one t f]
      refine sum_congr rfl fun x _ => ?_
      simp only [hp t le,← sum_mul,ps _ t.isLt,one_mul]
    have aux (n) (hn : s ≤ n) (hu : n ≤ T) :
        C^(n-s) * ∑ x, wt n x * f x = ∑ x, wt s x * f x := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n le ih =>
        rw [show n+1-s=n-s+1 by omega, pow_succ,mul_assoc]
        exact (congrArg (C^(n-s)*·) (pastOnly ⟨n,hu⟩ le)).trans (ih (by omega))
    exact aux T hs le_rfl
  have full : (∑ x, wt T x) = 1 := by
    have id := projection 0 (Nat.zero_le T) (fun _ => 1) (fun _ _ _ _ => rfl)
    apply mul_left_cancel₀ (pow_pos cp T).ne'
    have raw (x) : wt 0 x = 1 := by simp [wt]
    simpa only [Nat.sub_zero,mul_one,raw,sum_const,card_univ,nsmul_eq_mul,Tape,
       Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,C] using id
  refine (sum_congr rfl ?_).trans full
  intro x _
  unfold wt
  rw [Finset.prod_range]
  exact prod_congr rfl fun t _ => by simp [draw,t.isLt]

def Missed (k T : ℕ) (b d ε δ : ℝ) :=
  ∃ (n : Fin k → ℕ) (v : Fin k → ℝ),
    (∑ j, n j) ≤ T ∧ (∀ j, 0 ≤ v j) ∧ (∑ j, v j) ≤ 1 ∧
    (∑ j, if ε < b * d * (1 - v j) then (1 - b)^(n j) else 0) ≤ k * δ

lemma null_record [Nonempty Z] [MeasurableSpace S]
    (hb' : b ≤ 1)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (arm : Z → Fin k)
    (P : Option (Fin k) → S → ℕ → (Fin T → Option Z) → Z → ℝ)
    (nn : ∀ j s t, t < T → ∀ σ y, 0 ≤ P j s t σ y)
    (norm : ∀ j s t, t < T → ∀ σ, ∑ y, P j s t σ y = 1)
    (factor : ∀ j s t, t < T → ∀ σ y, P none s t σ y * (if arm y = j then 1-b else 1) ≤
      P (some j) s t σ y)
    (out : S → (Fin T → Z) → Fin k → ℝ)
    (hn : ∀ s x j, 0 ≤ out s x j) (hs : ∀ s x, ∑ j, out s x j ≤ 1) :
    let wt := fun i s (x : Fin T → Z) ↦ ∏ t : Fin T, P i s t.val (past t.val x) (x t)
    let fail := fun j s ↦ ∑ x, if ε < b*d*(1 - out s x j) then wt (some j) s x else 0
    ∀ risk : Fin k → S → ℝ, (∀ j s, fail j s ≤ risk j s) →
    (∀ j, Integrable (risk j) μ) → (∀ j, (∫ s, risk j s ∂μ) ≤ δ) →
    Missed k T b d ε δ := by
  intro wt fail risk major hint accuracy
  have int : Integrable (fun s ↦ ∑ j, risk j s) μ :=
    integrable_finsetSum univ (fun j _ ↦ hint j)
  obtain ⟨s,hseed⟩ := exists_le_integral int
  have hacc : (∑ j, fail j s) ≤ k*δ := by
    refine le_trans (sum_le_sum (s := univ) (fun j _ ↦ major j s)) (le_trans hseed ?_)
    rw [integral_finsetSum univ (fun j _ ↦ hint j)]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      using sum_le_sum (s := univ) (fun j _ ↦ accuracy j)
  let Ω := Fin T → Z
  let w := wt none s
  have nw : ∑ x, w x = 1 := normalized _ (norm none s)
  have wp (x : Ω) : 0 ≤ w x := prod_nonneg fun t _ ↦ nn _ _ _ t.isLt _ _
  let n (x : Ω) (j : Fin k) := (univ.filter fun t ↦ arm (x t) = j).card
  have v (x : Ω) (j : Fin k) : w x * (1 - b)^(n x j) ≤ wt (some j) s x := by
    rw [show (1 - b)^(n x j) = ∏ t : Fin T, (if arm (x t) = j then 1-b else 1) by
      rw [← prod_filter, prod_const]]
    unfold w wt
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun t _ ↦ mul_nonneg (nn _ _ _ t.isLt _ _) (by
      split; exact sub_nonneg.mpr hb'; exact zero_le_one)) (fun t _ ↦ factor _ _ _ t.isLt _ _)
  let z (x : Ω) := ∑ j, if ε < b*d*(1-out s x j) then (1-b)^(n x j) else 0
  have small : ∑ x, w x * z x ≤ k*δ := by
    refine le_trans ?_ hacc
    unfold fail z
    rw [sum_comm (s := (univ : Finset (Fin k)))]
    apply sum_le_sum
    intro x _
    rw [mul_sum]
    exact sum_le_sum fun j _ ↦ by split; exact v x j; simp
  obtain ⟨x,_,hx⟩ := exists_lt_of_sum_lt
    (show ∑ x, (0 : ℝ) < ∑ x, w x by simp [nw])
  by_contra nope
  have large (x : Ω) : k*δ < z x := by
    by_contra! h
    apply nope
    refine ⟨n x, out s x, ?_, hn s x, hs s x, h⟩
    have eq := sum_card_fiberwise_eq_card_filter univ univ (fun t ↦ arm (x t))
    simpa [n] using eq.le
  have contra := sum_lt_sum (s := univ)
    (f := fun x ↦ w x * (k*δ)) (g := fun x ↦ w x * z x)
    (fun y _ ↦ mul_le_mul_of_nonneg_left (large y).le (wp y))
    ⟨x,mem_univ x,mul_lt_mul_of_pos_left (large x) hx⟩
  rw [← sum_mul,nw,one_mul] at contra
  exact (not_lt.mpr small) contra

end
end AdaptiveFTRL.Learning
