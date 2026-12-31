import AdaptiveFTRL.TotalUpper

/-!
# Trees with a choice at every menu

The normalized chance kernel makes every legal move available. Perfect recall assigns its
successors to disjoint sets. A geometric sum with ratio at most `1 / √2` accounts for all
stages and gives the constant `√2 / (√2 - 1) = 2 + √2`.
-/

namespace AdaptiveFTRL

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {H T : ℕ}

/-- The constant of the geometric series: `√2 / (√2 - 1) = 2 + √2`. -/
lemma geometric_constant : √2 / (√2 - 1) = 2 + √2 := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_eq_iff (by linarith)]
  linear_combination -h2

/-- `2 (2 + √2)² = 12 + 8√2 < 24` and `2000 · 2 (2 + √2)² = 24000 + 16000√2 < 47000`. -/
lemma branching_constants : 2 * (2 + √2) ^ 2 ≤ 24 ∧ 2000 * (2 * (2 + √2) ^ 2) ≤ 47000 := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have e : (2 + √2) ^ 2 = 6 + 4 * √2 := by linear_combination h2
  have a : √2 < (3 : ℝ) / 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have b : √2 ≤ (23 : ℝ) / 16 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [e]
  constructor <;> linarith

lemma doubling_series (w : ℕ → ℕ) (hd : ∀ j, j+1 < H → 2 * w j ≤ w (j+1))
    (n : ℕ) (hn : n < H) :
    ∑ j ∈ range (n+1), √(w j : ℝ) ≤ (2 + √2) * √(w n : ℝ) := by
  have s0 : 0 ≤ √2 := sqrt_nonneg 2
  induction n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton]
    nlinarith [sqrt_nonneg (w 0 : ℝ)]
  | succ n ih =>
    have h : (2 + √2) * √(w n : ℝ) ≤ (1 + √2) * √(w (n+1) : ℝ) := by
      have hw : 2 * (w n : ℝ) ≤ w (n+1) := by exact_mod_cast hd n hn
      have h2 : √2 * √(w n : ℝ) ≤ √(w (n+1) : ℝ) := by
        rw [← sqrt_mul (by norm_num)]
        exact sqrt_le_sqrt hw
      have e : (2 + √2) * √(w n : ℝ) = (1 + √2) * (√2 * √(w n : ℝ)) := by
        have : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
        linear_combination (-√(w n : ℝ)) * this
      rw [e]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [sum_range_succ]
    linarith only [h, ih (by omega)]

namespace GameTree

variable {N A : Type} {X D : Bool → Type} [∀ i, Fintype (D i)]
variable (g : GameTree N X D H)

def Branching := ∀ i t, t < H → ∀ z ∈ g.nodes t, 2 ≤ (g.menu i (g.obs i z)).card

lemma enabled (t) (ht : t < H) (y) (hy : y ∈ g.nodes t) (a b)
    (ha : g.own false a = g.obs false y) (hb : g.own true b = g.obs true y) :
    ∃ z ∈ g.nodes (t+1), g.up z = y ∧ g.act false z = a ∧ g.act true z = b := by
  have hk := g.kernel t ht y hy a b ha hb
  obtain ⟨z,hz,_⟩ := exists_ne_zero_of_sum_ne_zero (hk.trans_ne one_ne_zero)
  exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

lemma can_move (t) (ht : t < H) (y) (hy : y ∈ g.nodes t) (i) (e)
    (he : g.own i e = g.obs i y) : ∃ z ∈ g.nodes (t+1), g.up z = y ∧ g.act i z = e := by
  cases i
  · obtain ⟨b,hb⟩ := g.hmenu true (g.obs true y)
    obtain ⟨z,hz,eq,ha,_⟩ := g.enabled t ht y hy e b he hb
    exact ⟨z,hz,eq,ha⟩
  · obtain ⟨a,ha⟩ := g.hmenu false (g.obs false y)
    obtain ⟨z,hz,eq,_,hb⟩ := g.enabled t ht y hy a e ha he
    exact ⟨z,hz,eq,hb⟩

lemma doubles (b : g.Branching) (i j) (hj : j+1 < H) :
    2 * (g.actions i j).card ≤ (g.actions i (j+1)).card := by
  let P := (g.actions i j).image (@some (D i))
  let parent (a) := g.par i (g.own i a)
  let R := g.actions i (j+1)
  have two (e) (he : e ∈ P) : 2 ≤ (R.filter (fun a ↦ parent a = e)).card := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    refine le_trans (b i _ hj z hz) (card_le_card ?_)
    intro a ha
    have m := (mem_filter.mp ha).2
    obtain ⟨x,hx,_,eq⟩ := g.can_move _ hj z hz i a m
    refine mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,eq⟩,?_⟩
    unfold parent
    rw [m, g.perfect _ hj _ hz, if_neg (by omega)]
  have pc : P.card = (g.actions i j).card :=
    card_image_of_injective _ (fun _ _ h ↦ Option.some.inj h)
  calc
    _ = ∑ _e ∈ P, (2 : ℕ) := by rw [sum_const, smul_eq_mul, pc, mul_comm]
    _ ≤ ∑ e ∈ P, (R.filter fun a ↦ parent a = e).card := sum_le_sum two
    _ = (R.filter fun a ↦ parent a ∈ P).card := sum_card_fiberwise_eq_card_filter R P parent
    _ ≤ _ := card_le_card (filter_subset _ R)

variable {g} {l : g.Labels} {pool : Bool} {name : ∀ i, D i → A} {δ ε C : ℝ}

lemma sum_actions (b : g.Branching) (i : Bool) :
    (∑ j : Fin H, √((g.actions i j.val).card : ℝ))^2 ≤
      (2 + √2)^2 * ∑ j : Fin H, ((g.actions i j.val).card : ℝ) := by
  let last : Fin H := ⟨H-1, Nat.sub_lt g.hh one_pos⟩
  have hs := doubling_series (fun j ↦ (g.actions i j).card) (g.doubles b i) last.val last.isLt
  rw [show last.val + 1 = H by unfold last; have := g.hh; simp; omega,
    ← Fin.sum_univ_eq_sum_range] at hs
  refine (pow_le_pow_left₀ (by positivity) hs 2).trans ?_
  rw [mul_pow, sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j : Fin H ↦
    ((g.actions i j.val).card : ℝ)) (fun _ _ ↦ by positivity) (mem_univ last)) (sq_nonneg _)

def actionTotal (g : GameTree N X D H) :=
  ∑ i : Fin 2, ∑ j : Fin H, ((g.actions (i == 1) j.val).card : ℝ)

namespace Selection.Run
variable (a : g.allStages.Run l pool name T H δ 1)

lemma all_roots (b : g.Branching) (ω : a.Ω) :
    (a.counts ω).roots^2 ≤ 2 * (2 + √2)^2 * g.actionTotal := by
  let z (i : Fin 2) := ∑ j, √(a.counts ω i j : ℝ)
  have one (i : Fin 2) : (z i)^2 ≤ (2 + √2)^2 *
      ∑ j : Fin H, ((g.actions (i == 1) j.val).card : ℝ) := by
    refine le_trans ?_ (sum_actions b (i == 1))
    apply pow_le_pow_left₀ (by unfold z; positivity)
    exact sum_le_sum fun j _ ↦ sqrt_le_sqrt (by
      exact_mod_cast (a.count_bound ω i j).trans (l.width_le pool (i == 1) j.val))
  rw [Widths.roots, Fin.sum_univ_two, actionTotal, Fin.sum_univ_two]
  change (z 0 + z 1)^2 ≤ _
  set K := (2 + √2)^2
  nlinarith only [one 0, one 1, sq_nonneg (z 0 - z 1)]

theorem branching (b : g.Branching) (he : 0 < ε) (hc : g.actionTotal ≤ C)
    (hb : 24 * (gamma (confidence H T δ))^2 * C / ε^2 ≤ T ∨
      (ε ≤ 30 ∧ 47000 * (confidence H T δ)^2 * C / ε^2 ≤ T)) :
    a.accurate ε := by
  have hc' : 0 ≤ C := (show 0 ≤ g.actionTotal by unfold actionTotal; positivity).trans hc
  apply a.lift_accuracy
  apply a.trained.profile_budget he (fun ω ↦ (a.all_roots b ω).trans
    (mul_le_mul_of_nonneg_left hc (by positivity)))
  obtain ⟨k1, k2⟩ := branching_constants
  rcases hb with h|⟨h,hb⟩
  · left
    refine le_trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) h
    nlinarith only [mul_nonneg (sq_nonneg (gamma (confidence H T δ))) hc', k1]
  · refine Or.inr ⟨h, le_trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) hb⟩
    nlinarith only [mul_nonneg (sq_nonneg (confidence H T δ)) hc', k2]

end Selection.Run
end GameTree
end
end AdaptiveFTRL
