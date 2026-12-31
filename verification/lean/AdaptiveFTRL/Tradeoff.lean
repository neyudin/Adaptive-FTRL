import AdaptiveFTRL.Bias

/-!
# How the rates and the two error bounds change

The learning rate is decreasing in the reach estimate at fixed scale.
Discovering another label changes that scale. The signed change in the
regularization weight can then be negative, even if the count has not
decreased. The last result isolates the effect of the exploration parameter
on the two estimation bounds of Lemma 11.
-/

namespace AdaptiveFTRL

open Real
noncomputable section
set_option autoImplicit false

variable {r s n : ℝ}

theorem rate_decreases (hr : 0 < r) : StrictAntiOn (rate r) (Set.Ici 0) := by
  intro a ha b _ lt
  have hp : 0 ≤ a := ha
  unfold rate
  exact div_lt_div_of_pos_left hr (by positivity)
    (by gcongr)

theorem scaled_weight_change (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    weight s n - weight r n = (s-r) * (n-1/(r*s)) := by
  simp only [weight, if_pos hn, inverseRate]
  field_simp
  ring

theorem weight_decrease_iff (hr : 0 < r) (hs : r < s) (hn : 0 < n) :
    weight s n < weight r n ↔ n < 1/(r*s) := by
  rw [← sub_neg, scaled_weight_change hr (hr.trans hs) hn]
  have hp : 0 < s-r := sub_pos.mpr hs
  constructor
  · intro h
    exact lt_of_not_ge (fun he ↦ h.not_ge (mul_nonneg hp.le (sub_nonneg.mpr he)))
  · exact fun h ↦ mul_neg_of_pos_of_neg hp (sub_neg.mpr h)

theorem offset_increases (I : ℝ) (hr : 0 < r) (hn : 0 ≤ n) :
    StrictMono (fun κ ↦ offset I κ r n) := by
  intro a b lt
  exact div_lt_div_of_pos_right (add_lt_add_left lt _) (inverseRate_pos hr hn)

theorem exploration_tradeoff {T v : ℕ} {I : ℝ} (ht : 0 < T) (hv : 0 < v) (hi : 0 < I) :
    StrictMono (fun κ ↦ removedBound T I κ v) ∧
    StrictAntiOn (fun κ ↦ comparatorBound T I κ v) (Set.Ioi 0) := by
  have hl : 0 < logCount v := by
    apply log_pos
    linarith only [Nat.cast_nonneg (α := ℝ) v]
  constructor
  · intro a b lt
    dsimp only [removedBound]
    gcongr
  · intro a ha b hb lt
    change 0 < a at ha
    change 0 < b at hb
    dsimp only [comparatorBound]
    have sq : a^2 < b^2 := by gcongr
    apply add_lt_add
    · exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (by positivity) ha lt)
        (by positivity)
    · exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (by positivity) (by positivity) sq)
        (by positivity)

end
end AdaptiveFTRL
