import AdaptiveFTRL.Entropy

/-!
# Directional derivatives and bisection

These statements concern a genuine line segment in the domain of a fixed objective.
Clipping or renormalization can leave that line. The first-order certificate is then
evaluated at the point actually returned.
-/

namespace AdaptiveFTRL.Solver

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {D : Type} [Fintype D] {m : Model D} {q d : D → ℝ} {a b : ℝ}

def along (q d : D → ℝ) (t : ℝ) := q + t • d
def slopeAt (m : Model D) (q d : D → ℝ) (t : ℝ) := m.derivative (along q d t) d

lemma slope_derivative (ht : along q d a ∈ m.domain) :
    HasDerivAt (fun b ↦ m.val (along q d b)) (slopeAt m q d a) a := by
  have h : HasDerivAt (along q d) d a := by
    change HasDerivAt (fun b : ℝ ↦ q + b • d) d a
    simpa using ((hasDerivAt_id' a).smul_const d).const_add q
  exact (Model.has_gradient ht).comp_hasDerivAt a h

lemma slope_continuous {s : Set ℝ} (hd : ∀ t ∈ s, along q d t ∈ m.domain) :
    ContinuousOn (slopeAt m q d) s := by
  intro t ht
  have h : ContinuousAt (along q d) t := by unfold along; fun_prop
  have p := (Model.has_hessian (hd t ht)).continuousAt.comp h
  apply ContinuousAt.continuousWithinAt
  unfold slopeAt
  simp only [Model.derivative_apply]
  have p' : Continuous (fun v : D → ℝ ↦ ∑ i, v i * d i) := by fun_prop
  exact p'.continuousAt.comp p

lemma slope_support (hw : ∀ e, 0 ≤ m.wt e) (ha : along q d a ∈ m.domain)
    (hb : along q d b ∈ m.domain) :
    m.val (along q d a) - m.val (along q d b) ≤ (a-b)*slopeAt m q d a := by
  refine (Model.tangent hw ha hb).trans_eq ?_
  rw [Model.dual,slopeAt,Model.derivative_apply,mul_sum]
  exact sum_congr rfl fun i _ ↦ by simp only [along,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

lemma slope_mono {s : Set ℝ} (hw : ∀ e, 0 ≤ m.wt e)
    (hd : ∀ t ∈ s, along q d t ∈ m.domain) :
    MonotoneOn (slopeAt m q d) s := by
  intro x hx y hy h
  rcases h.eq_or_lt with e|lt
  · rw [e]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [slope_support hw (hd _ hx) (hd _ hy),slope_support hw (hd _ hy) (hd _ hx)]

def bisect (s : ℝ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | n+1 =>
    let z := bisect s n
    let mid := (z.1 + z.2)/2
    if 0 < s mid then (z.1,mid) else (mid,z.2)

theorem bracket (s : ℝ → ℝ) (hs : s 0 ≤ 0) (he : 0 < s 1) (n : ℕ) :
    let z := bisect s n
    0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 1 ∧ s z.1 ≤ 0 ∧ 0 < s z.2 ∧
    z.2 - z.1 = 1 / 2^n := by
  induction n with
  | zero => simpa [bisect] using And.intro hs he
  | succ n ih =>
    obtain ⟨a,b,c,g,t,h⟩ := ih
    dsimp only [bisect]
    split
    · rename_i pos
      exact ⟨a,by linarith,by linarith,g,pos,by rw [pow_succ]; field_simp at h ⊢; linarith⟩
    · rename_i neg
      exact ⟨by linarith,by linarith,c,le_of_not_gt neg,t,
        by rw [pow_succ]; field_simp at h ⊢; linarith⟩

theorem line_search (hw : ∀ e, 0 ≤ m.wt e)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, along q d t ∈ m.domain)
    (hs : slopeAt m q d 0 ≤ 0) (he : 0 < slopeAt m q d 1) (n : ℕ) :
    let z := bisect (slopeAt m q d) n
    ∃ x ∈ Set.Icc z.1 z.2, slopeAt m q d x = 0 ∧
      IsMinOn (fun t ↦ m.val (along q d t)) (Set.Icc (0:ℝ) 1) x ∧
      x - z.1 ≤ 1 / 2^n := by
  intro z
  obtain ⟨a,b,c,h₁,h₂,eq⟩ := bracket _ hs he n
  have sub : Set.Icc z.1 z.2 ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc a c
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc b ((slope_continuous hd).mono sub)
    (show 0 ∈ Set.Icc _ _ from ⟨h₁,h₂.le⟩)
  refine ⟨x,hx,hzero,?_,(sub_le_sub_right hx.2 _).trans_eq eq⟩
  intro t ht
  have p := slope_support hw (hd x (sub hx)) (hd t ht)
  rw [hzero,mul_zero] at p
  exact sub_nonpos.mp p

end
end AdaptiveFTRL.Solver
