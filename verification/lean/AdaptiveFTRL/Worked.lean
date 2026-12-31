import AdaptiveFTRL.ExampleBounds
import AdaptiveFTRL.Trajectory

/-!
# The first two plans in the chance and continue-or-exit games

Indices in a Stage start at zero. After observing one action at each stage the
only nonconstant terms in the examples are the ones in 'charge' and 'combCost'.
-/

namespace AdaptiveFTRL.Examples
open Real Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {E : Type} {s : Stage E} {H : ℕ} {v : ℝ}

/-- The rate and count on the first observation agree with the trajectory recursion. -/
lemma after_first (hs : s.Valid 10000 (I H) 1) (hq : s.q 0 (s.pick 0) = v)
    (hp : 0 < reach H v) :
    s.g 10000 (I H) 1 0 (s.pick 0) = first H ∧
    s.n 1 (s.pick 0) = reach H v ∧
    s.wt 10000 1 (s.pick 0) = w H v ∧
    s.est 10000 (I H) 1 0 (s.pick 0) = s.z 0 * reach H v ∧
    ∀ e ≠ s.pick 0, s.wt 10000 1 e = 0 ∧ s.est 10000 (I H) 1 0 e = 0 := by
  have g : s.g 10000 (I H) 1 0 (s.pick 0) = first H := by
    simp [Stage.g, Stage.r, Stage.count, Stage.seen, first, hs.init]
  have d : s.d 10000 (I H) 1 0 (s.pick 0) = reach H v := by
    simp [Stage.d, g, hq, reach]
  have n := hs.step 0 (by decide) (s.pick 0)
  rw [hs.init, d] at n
  norm_num at n
  refine ⟨g, n, ?_, by rw [Stage.est, d], ?_⟩
  · simp [Stage.wt, n, weight, hp, Stage.r, Stage.count, Stage.seen, w]
  · intro e he
    have hz := hs.step 0 (by decide) e
    simp [hs.init, Stage.d, Ne.symm he] at hz
    simp [Stage.wt, Stage.est, Stage.d, Ne.symm he, hz, weight]

private lemma divergence_strict {x y c : ℝ} (hx : 0 < x+c) (hy : 0 < y+c) (ne : x ≠ y) :
    0 < divergence c x y := by
  have r : (y+c)/(x+c) ≠ 1 := by
    rw [Ne, div_eq_iff hx.ne']
    intro h
    exact ne (by linarith)
  have h := log_lt_sub_one_of_pos (div_pos hy hx) r
  rw [log_div hy.ne' hx.ne'] at h
  have hh := mul_lt_mul_of_pos_left h hx
  rw [mul_sub _ (_ / _) 1, mul_div_cancel₀ _ hx.ne'] at hh
  unfold divergence
  linarith

def charge (H : ℕ) (v loss y : ℝ) :=
  loss * reach H v * y + 2 * w H v * divergence (c H) y v

lemma optimal {loss : ℝ} (hc : 0 < c H) (hv : 0 ≤ v) (hw : 0 < w H v)
    {y : ℝ} (hy : 0 ≤ y) (ne : y ≠ mass H v loss) :
    charge H v loss (mass H v loss) < charge H v loss y := by
  let m := mass H v loss
  have eq : m + c H = (v + c H) * exp (-tiltSize H v loss) := sub_add_cancel _ _
  have hp : 0 < m + c H := eq.symm ▸ mul_pos (by positivity) (exp_pos _)
  have hl : log (m + c H) = log (v + c H) - loss * reach H v / (2 * w H v) := by
    rw [eq, log_mul (by positivity) (exp_pos _).ne', log_exp, sub_eq_add_neg, tiltSize]
  have hd := divergence_strict (x := y) (by positivity) hp ne
  have id : charge H v loss y - charge H v loss m = 2 * w H v * divergence (c H) y m := by
    unfold charge divergence
    rw [hl]
    field_simp
    ring
  exact sub_pos.mp (id.symm ▸ mul_pos (by positivity) hd)



lemma c_pos (h : 0 < H) : 0 < c H := by
  have hp : 3 < I H := (confidence_lower h (by decide) (by norm_num) (by norm_num)).1
  have hi : 0 < I H := by linarith
  unfold c shift
  positivity

theorem coin_plan :
    mass 2 0.5 1 ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ mass 2 0.5 1 →
      charge 2 0.5 1 (mass 2 0.5 1) < charge 2 0.5 1 y := by
  have hm := mass_two
  have hw := weight_two
  unfold Encloses at hm hw
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  intro y hy
  exact optimal (c_pos (by decide)) (by norm_num) (by linarith) hy.1

def combCost (p : ℝ × ℝ) :=
  w 3 0.5 * divergence (c 3) p.1 0.5 + charge 3 0.25 0.5 p.2

/-- The unsampled continuation can absorb the whole decrease in exit mass.
The first coordinate records the entering mass, the second the exit mass. -/
theorem comb_plan :
    let p := ((0.5 : ℝ), mass 3 0.25 0.5)
    0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 ∧
    0.253339 ≤ p.1-p.2 ∧ p.1-p.2 ≤ 0.253341 ∧
    ∀ x y, 0 ≤ y → y ≤ x → x ≤ 1 → (x,y) ≠ p → combCost p < combCost (x,y) := by
  intro p
  have hm := mass_three
  have hw := weight_three
  have hw' := scale₁.wt entering (by norm_num) (by norm_num)
  have hp : 0 < w 3 0.5 := lt_of_lt_of_le (by norm_num) hw'.1
  have hc : 0 < c 3 := c_pos (by decide)
  unfold Encloses at hm hw
  dsimp only [p]
  refine ⟨by linarith, by linarith, by norm_num, by linarith, by linarith, ?_⟩
  intro x y hy hyx _ ne
  simp only [combCost, divergence_self, mul_zero, zero_add]
  have hx := hy.trans hyx
  by_cases h : y = mass 3 0.25 0.5
  · subst y
    have neq : x ≠ 0.5 := fun h ↦ ne (by rw [h])
    exact lt_add_of_pos_left _ (mul_pos hp (divergence_strict (by positivity)
      (by positivity) neq))
  · exact lt_add_of_nonneg_of_lt (mul_nonneg hp.le (divergence_nn (by positivity)
      (by positivity))) (optimal hc (by norm_num) (by linarith) hy h)

/-- In this example two different second-stage signals either do or do not
share a label. In the first case we visit the same label twice. -/
def secondOffset := offset (I 2) 1 (scale 10000 1) (reach 2 0.5)
def secondCount := reach 2 0.5 + 1 / (mass 2 0.5 1 + secondOffset)

lemma second_offset : Encloses secondOffset 0.021006 0.021007 := by
  have hi : Encloses (I 2) 17.18115 17.18116 := confidence_two
  have u := ((Encloses.point 2).times hi (by norm_num) (by norm_num)).times scale₁
    (by norm_num) (by norm_num)
  exact (((Encloses.point 1).add u).divide weight_two (by norm_num) (by norm_num)).widen
    (by norm_num) (by norm_num)

lemma second_reach : Encloses (1 / (mass 2 0.5 1 + secondOffset)) 1.94491 1.94493 :=
  ((mass_two.add second_offset).inv (by norm_num)).widen (by norm_num) (by norm_num)

theorem pooled_count : Encloses secondCount 3.89257 3.89260 :=
  (reach_two.add second_reach).widen (by norm_num) (by norm_num)

theorem two_signals (hs : s.Valid 10000 (I 2) 1) (hu : s.q 0 (s.pick 0) = 0.5)
    (hq : s.q 1 (s.pick 1) = mass 2 0.5 1) :
    (s.pick 1 = s.pick 0 → s.count 2 = 1 ∧ s.n 2 (s.pick 0) = secondCount) ∧
    (s.pick 1 ≠ s.pick 0 → s.count 2 = 2 ∧
      Encloses (s.wt 10000 2 (s.pick 0)) 57.768 57.769 ∧
      s.wt 10000 2 (s.pick 0) < s.wt 10000 1 (s.pick 0)) := by
  have hpos : 0 < reach 2 0.5 := lt_of_lt_of_le (by norm_num) reach_two.1
  obtain ⟨_, h₁, hw, _, _⟩ := after_first hs hu hpos
  have h₂ := hs.step 1 (by decide) (s.pick 0)
  rw [h₁] at h₂
  have n : s.seen 2 = {s.pick 1, s.pick 0} := by
    rw [Stage.seen, show range 2 = {1, 0} by decide]
    simp
  constructor
  · intro he
    rw [he] at hq
    refine ⟨by rw [Stage.count, n, he]; simp, ?_⟩
    simp [Stage.d, he, hq, Stage.g, h₁, Stage.r, Stage.count, Stage.seen] at h₂
    simpa only [secondCount, secondOffset, one_div] using h₂
  · intro he
    have hc : s.count 2 = 2 := by rw [Stage.count, n, Finset.card_pair he]
    simp [Stage.d, he] at h₂
    have eq : s.wt 10000 2 (s.pick 0) = inverseRate (scale 10000 2) (reach 2 0.5) := by
      simp [Stage.wt, Stage.r, hc, h₂, weight, hpos]
    have hr : Encloses (s.wt 10000 2 (s.pick 0)) 57.768 57.769 := by
      rw [eq]
      exact (scale₂.wt reach_two (by norm_num) (by norm_num)).widen (by norm_num) (by norm_num)
    exact ⟨hc, hr, by rw [hw]; linarith [hr.2, weight_two.1]⟩

end
end AdaptiveFTRL.Examples
