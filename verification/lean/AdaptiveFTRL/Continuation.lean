import AdaptiveFTRL.Comparator
import AdaptiveFTRL.Foundations.Separation

/-!
# Continuation probability on an actual run with padded exits

Freeze the conditional policy at the padded menu of the selected plan. A
change in any or all continuation probabilities is still a feasible plan.
This reduces the full objective to the one-dimensional Bellman recursion
while keeping the full reference value on the right side of the inequality.
-/

namespace AdaptiveFTRL.Chain
open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {n b T : ℕ} {L : End n b → ℝ} {β : ℕ → ℝ} {w : ℝ}

def exitCost (L : End n b → ℝ) (w : ℝ) (p : Policy n b) (h : ℕ) : ℝ :=
  if h = 0 then (∑ j, share p j * L (some (.inl j))) +
    w * ∑ j, share p j * log (Fintype.card (Pad b)*share p j)
  else if hl : h - 1 < n then L (some (.inr ⟨h-1,hl⟩)) else 0

def bellman (n : ℕ) (E β x : ℕ → ℝ) :=
  ∑ h ∈ range (n+1), (∏ i ∈ range h, x i) *
    ((1-x h)*E h + β h * (x h * log (2*x h) + (1-x h)*log (2*(1-x h))))

lemma decomposition (p : Policy n b) (hL : L none = 0) :
    objective L β w p = bellman n (exitCost L w p) β (prob p) := by
  have right :
      (∑ h ∈ range n, quit p (h+1) * exitCost L w p (h+1)) =
      ∑ l : Fin n, mass p (some (.inr l)) * L (some (.inr l)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun l _ ↦ ?_
    simp [exitCost, mass, l.isLt]
  have root : (∑ j, mass p (some (.inl j)) * L (some (.inl j))) =
      (1 - prob p 0) * ∑ j, share p j * L (some (.inl j)) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  unfold bellman
  have part (h : ℕ) (v : ℝ) :
      (∏ i ∈ range h, prob p i) * ((1 - prob p h)*exitCost L w p h + β h * v) =
      quit p h * exitCost L w p h + reached p h * β h * v := by
    unfold quit reached
    ring
  simp_rw [part]
  rw [sum_add_distrib]
  unfold objective
  rw [Fintype.sum_option, hL, Fintype.sum_sum_type, root, sum_range_succ'
    (fun h ↦ quit p h * exitCost L w p h), right]
  simp only [exitCost, if_true, quit, reached, range_zero, prod_empty]
  ring



lemma bellman_min {p : Policy n b} (hL : L none = 0)
    (h : ∀ q, objective L β w p ≤ objective L β w q)
    (x : ℕ → ℝ) (hx : ∀ i < n+1, x i ∈ Set.Icc (0 : ℝ) 1) :
    bellman n (exitCost L w p) β (prob p) ≤ bellman n (exitCost L w p) β x := by
  let q : Policy n b := (fun i ↦ ⟨x i.val, hx _ i.isLt⟩, p.2)
  have he (i : ℕ) (hi : i < n+1) : prob q i = x i := by simp [prob, hi, q]
  rw [← decomposition p hL]
  refine (h q).trans_eq ?_
  rw [decomposition q hL]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.mp hi
  rw [he i hi, prod_congr (s₂ := range i) (g := x) rfl
    (fun j hj ↦ he j ((mem_range.mp hj).trans hi))]
  rfl

def largest (n : ℕ) (β : ℕ → ℝ) :=
  ((range (n+1)).image β).max' (by exact ⟨β 0, mem_image_of_mem β (by simp)⟩)

lemma le_largest {h : ℕ} (hi : h < n+1) : β h ≤ largest n β :=
  le_max' _ _ (mem_image_of_mem β (mem_range.mpr hi))

lemma continuation {p : Policy n b} (q₀ : Policy n b) (hL : L none = 0)
    (hb : ∀ i < n+1, 0 < β i) (h : ∀ q, objective L β w p ≤ objective L β w q) :
    mass p none ≤
      exp (-(max (log 2 * (∑ i ∈ range (n+1), β i) - objective L β w q₀) 0) / largest n β) := by
  apply Foundations.Separation.result (n+1) (exitCost L w p) β (prob p)
    (largest n β) (objective L β w q₀)
    ((hb 0 (by omega)).trans_le (le_largest (by omega)))
    (fun i hi ↦ ⟨hb _ hi, le_largest hi⟩) (fun i _ ↦ prob_mem _ _)
    (bellman_min hL h)
  change bellman _ _ _ _ ≤ _
  rw [← decomposition p hL]
  exact h q₀

lemma Rule.loss_none (r : Rule n b) (x : Prefix T n b) (t : ℕ) :
    (r.simulate x t).loss none = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [simulate]
    split
    · split
      · exact ih
      · simp [Counts.update, ih]
    · exact ih

theorem Rule.continuation_bound (r : Rule n b) (x : Tape T n b) (t : ℕ) (q₀ : Policy n b) :
    let s := r.state x t
    let β := s.rate r.hn r.η
    let C := objective s.loss β (s.padRate r.η) q₀
    mass (r.play x t) none ≤
      exp (-(max (log 2 * (∑ i ∈ range (n+1), β i) - C) 0) / largest n β) := by
  intro s β C
  apply continuation q₀ (r.loss_none (take x t) t) _ (r.best _ _ _)
  have hs : s.Nonneg := r.valid _ _
  have hp : 0 ≤ s.pair r.hn := div_nonneg (add_nonneg (hs.1 _) (hs.1 _)) (by norm_num)
  intro i _
  exact div_pos (add_pos_of_pos_of_nonneg one_pos (hp.trans (le_max_right _ _))) r.he

end
end AdaptiveFTRL.Chain
