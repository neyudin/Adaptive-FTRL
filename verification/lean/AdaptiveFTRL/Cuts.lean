import AdaptiveFTRL.ProfileMinimax

/-!
# Games with the same number of actions and different difficulty

The player with a choice has k+1 arms at j and only forced moves elsewhere.
The other player has one move at every stage. With an independent private
signal the number of continuations can grow even when the labels stay fixed.
-/

namespace AdaptiveFTRL.Examples
open Learning Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : ℕ} (j : Fin H) (k : ℕ)

def cut : DepthProfile H := fun i h ↦ if i = false ∧ j ≤ h then k + 1 else 1

lemma cut_positive (i : Bool) (h : Fin H) : 1 ≤ cut j k i h := by
  unfold cut
  split <;> omega

lemma cut_inc (i : Bool) : Monotone (cut j k i) := by
  intro h g hle
  unfold cut
  split_ifs with a b
  · exact le_rfl
  · exact (b ⟨a.1, a.2.trans hle⟩).elim
  all_goals omega

lemma cut_size :
    (∑ h, cut j k false h) = H + k * remaining j ∧ (∑ h, cut j k true h) = H := by
  have eq (h : Fin H) : cut j k false h = 1 + if j ≤ h then k else 0 := by
    simp only [cut, true_and]
    split <;> omega
  constructor
  · simp_rw [eq]
    rw [sum_add_distrib, ← sum_filter, show univ.filter (fun h ↦ j ≤ h) = Ici j by ext; simp]
    simp [remaining, mul_comm]
  · simp [cut]

lemma cut_score : difficulty (cut j k) false = k * (remaining j)^2 := by
  change (cut j k).phi = _
  refine le_antisymm (Finset.sup_le ?_) ?_
  · rintro ⟨i,h⟩ _
    dsimp only [cut]
    split_ifs with a
    · rw [Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.sub_le_sub_left (Fin.le_def.mp a.2) _) _)
    · simp
  · simpa [cut] using (cut j k).phi_bound false j

lemma last_score : difficulty (cut j k) true = k := by
  have hh : 0 < H := Fin.pos j
  rw [(bounded (cut_positive j k) (cut_inc j k)).terminal_eq hh]
  have last : j ≤ (⟨H-1, by omega⟩ : Fin H) := by rw [Fin.le_def]; dsimp; omega
  simp [cut, last]

/-- The bounds hold for private learners, including the pooled variant. -/
theorem cut_budgets (terminal pool : Bool) {ε δ : ℝ} (hk : 0 < k)
    (he : 0 < ε) (he' : ε ≤ 1/16) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    let u := cut j k
    let n := minimax H terminal pool (fun w ↦ ∀ i h, w i h ≤ u i h) ε δ
    let score := if terminal then k else k * (remaining j)^2
    (score : ℝ) / (128*ε^2) * log (1/δ) ≤ (n : ℝ) ∧ n ≤ profileBudget u terminal ε δ := by
  intro u n score
  have h : difficulty u terminal = score := by
    cases terminal
    · exact cut_score j k
    · exact last_score j k
  have hp : 0 < difficulty u terminal := by
    have hr : 0 < remaining j := Nat.sub_pos_of_lt j.isLt
    rw [h]
    unfold score
    split <;> positivity
  have hmin := profile_minimax (bounded (cut_positive j k) (cut_inc j k))
    terminal pool (Fin.pos j) he hd hd'
  obtain ⟨p,_,_,hu,_,hl⟩ := hmin.2.2 hp
  have h₁ : (1 : ℝ) ≤ remaining p.2 := by exact_mod_cast Nat.sub_pos_of_lt p.2.isLt
  rw [← h]
  exact ⟨hl (by linarith), hu⟩



/-- Early binary choice and late (H+1)-way choice both use 2H actions.
The two stage-reward scores are H² and H, and the terminal scores are 1 and H. -/
theorem early_late (hh : 0 < H) :
    let early := cut (⟨0,hh⟩ : Fin H) 1
    let late := cut (⟨H-1, by omega⟩ : Fin H) H
    (∑ h, early false h) = 2*H ∧ (∑ h, late false h) = 2*H ∧
    difficulty early false = H^2 ∧ difficulty late false = H ∧
    difficulty early true = 1 ∧ difficulty late true = H := by
  intro early late
  have h : remaining (⟨H-1, by omega⟩ : Fin H) = 1 := by unfold remaining; dsimp; omega
  have h₀ : remaining (⟨0,hh⟩ : Fin H) = H := Nat.sub_zero _
  simp only [early, late, (cut_size _ _).1, cut_score, last_score, h, h₀, one_pow, mul_one,
    one_mul, two_mul, and_self]

/-- A private signal at a forced continuation changes the number of actions
from k to k*m but leaves k last-strategic labels. -/
theorem signal_count (m : ℕ) (hm : 0 < m) :
    Fintype.card (Fin k × Fin m) = k*m ∧
      (univ.image (Prod.fst : Fin k × Fin m → Fin k)).card = k := by
  have eq : (univ.image (Prod.fst : Fin k × Fin m → Fin k)) = univ := by
    ext i
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_image.mpr ⟨(i,⟨0,hm⟩), mem_univ _, rfl⟩⟩
  simp [eq]

/-- For the signal experiment the second arm incurs the entire excess loss. -/
theorem signal_gap (p : ℝ) :
    (1-p) * (3/8) + p*(5/8) - 3/8 = p/4 := by ring

end
end AdaptiveFTRL.Examples
