import Mathlib

namespace AdaptiveFTRL.Foundations.Concentration
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

/-!
First-visit concentration with an arbitrary virtual count μ > 0 on finite probability spaces. Index episodes starting from
zero. Ω consists of possible complete plays (omit zero-weight trajectories).
hist t identifies the history available before draw t. pick d t records the
coordinate at depth d, and loss d t the loss observed there. The index true
stands for a visit and false for the sampled loss. The data assumption
hcell states that each history cell has the prescribed probability mass
and first loss moment, as in Appendix B.1. No independence
across depths or episodes is assumed. The proof derives the predictable
test-function identity, including when a coordinate is selected at random.

The numerator b uses the number of distinct sampled coordinates at depth d.
n and P are the estimated count and cumulative reach before t. The event
tests both inequalities at all positive prefixes, all depths and all
coordinates, including unseen ones. The dyadic grid starts at 4*I*2^T/μ.
-/
open Finset Real
open scoped Classical in
theorem result {Ω S E : Type*} [Fintype Ω] [Fintype S] [Fintype E] (w : Ω → ℝ)
    (hwpos : ∀ ω, 0 < w ω) (hnorm : ∑ ω, w ω = 1)
    (H T : ℕ) (I κ μ : ℝ) (hμ : 0 < μ) (hI : 1 ≤ I) (hκ : 0 ≤ κ) (hκI : κ ≤ I)
    (hist : ℕ → Ω → S) (pick : Fin H → ℕ → Ω → E)
    (loss : Fin H → ℕ → Ω → ℝ)
    (z v : Bool → Fin H → E → ℕ → Ω → ℝ)
    (q g n : Fin H → E → ℕ → Ω → ℝ) (b : Fin H → ℕ → Ω → ℝ)
    (hloss : ∀ d t, t < T → ∀ ω, loss d t ω ∈ Set.Icc (0:ℝ) 1)
    (hobs : ∀ k d e t, t < T → ∀ ω, z k d e t ω =
      if pick d t ω = e then (if k then 1 else loss d t ω) else 0)
    (hq : ∀ d e t, t < T → ∀ ω, 0 ≤ q d e t ω)
    (hv : ∀ k d e t, t < T → ∀ ω, 0 ≤ v k d e t ω)
    (hscale : ∀ d t, t < T → ∀ ω, b d t ω = 4*I +
      κ / √((1 + (((range t).image fun r => pick d r ω).card:ℝ)) / T))
    (hg : ∀ d e t, t < T → ∀ ω, g d e t ω = b d t ω / (μ + n d e t ω))
    (hn : ∀ d e t, t ≤ T → ∀ ω, n d e t ω =
      ∑ r ∈ range t, z true d e r ω / (q d e r ω + g d e r ω))
    (hrecord : ∀ t < T, ∀ ω η, hist t ω = hist t η →
      ∀ r < t, hist r ω = hist r η ∧
        ∀ d, pick d r ω = pick d r η ∧ loss d r ω = loss d r η)
    (hpred : ∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ k d e,
      q d e t ω = q d e t η ∧ v k d e t ω = v k d e t η)
    (hcell : ∀ k d e t, t < T → ∀ σ,
      ∑ ω with hist t ω = σ, w ω * z k d e t ω =
        ∑ ω with hist t ω = σ, w ω * (q d e t ω * v k d e t ω)) :
    let P := fun (d : Fin H) (e : E) (s : ℕ) (ω : Ω) => ∑ r ∈ range s, v true d e r ω
    let ok := fun ω => ∀ d e s, s < T →
      n d e (s+1) ω ≤ 2*μ + 2 * P d e (s+1) ω ∧
      (∑ r ∈ range (s+1),
        (z false d e r ω / (q d e r ω + g d e r ω) - v false d e r ω)) ≤
          7*I / b d s ω * (μ + P d e (s+1) ω)
    1 - 2*H*T*((2:ℝ)*T+1)*exp (-I) ≤ ∑ ω, if ok ω then w ω else 0 := by
  classical
  intro P ok
  have iPos : 0 < I := by linarith
  have hw (ω : Ω) : 0 ≤ w ω := (hwpos ω).le
  have hz (k d e t) (ht : t < T) (ω) : 0 ≤ z k d e t ω ∧ z k d e t ω ≤ 1 := by
    rw [hobs k d e t ht ω]
    have := hloss d t ht ω
    split_ifs <;> first | exact this | norm_num
  have hmiss (k d e t) (ht : t < T) (ω) (h : pick d t ω ≠ e) : z k d e t ω = 0 := by
    rw [hobs k d e t ht ω, if_neg h]
  have hzero (k d e t) (ht : t < T) (ω) (h : q d e t ω = 0) : z k d e t ω = 0 := by
    have hc := hcell k d e t ht (hist t ω)
    have hu : ∑ x ∈ univ.filter (fun x => hist t x = hist t ω), w x * z k d e t x = 0 := by
      rw [hc]
      apply sum_eq_zero
      intro x hx
      rw [(hpred t ht x ω (mem_filter.mp hx).2 k d e).1,h,zero_mul,mul_zero]
    have az := (sum_eq_zero_iff_of_nonneg
      (fun x _ => mul_nonneg (hw x) (hz k d e t ht x).1)).mp hu
    exact (mul_eq_zero.mp (az ω (by simp))).resolve_left (hwpos ω).ne'
  have hmean (k d e t) (ht : t < T) (f : Ω → ℝ)
      (hf : ∀ ω η, hist t ω = hist t η → f ω = f η) :
      ∑ ω, w ω * (f ω * (z k d e t ω - q d e t ω * v k d e t ω)) = 0 := by
    rw [← sum_fiberwise univ (hist t)]
    apply sum_eq_zero
    intro σ _
    by_cases occ : ∃ η, hist t η = σ
    · obtain ⟨η,rfl⟩ := occ
      calc
        _ = f η * ((∑ ω with hist t ω = hist t η, w ω * z k d e t ω) -
            ∑ ω with hist t ω = hist t η, w ω * (q d e t ω * v k d e t ω)) := by
              rw [← sum_sub_distrib,mul_sum]
              apply sum_congr rfl
              intro ω hω
              rw [hf ω η (mem_filter.mp hω).2]
              ring
        _ = 0 := by rw [hcell k d e t ht (hist t η), sub_self, mul_zero]
    · apply sum_eq_zero
      exact fun ω hω => (occ ⟨ω,(mem_filter.mp hω).2⟩).elim
  have hb (d t) (ht : t < T) (ω) : 4*I ≤ b d t ω ∧ b d t ω ≤ 4*I*2^T := by
    rw [hscale d t ht ω]
    have ht1 : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
    have ht2 : (T:ℝ) + 1 ≤ 2^T := by
      exact_mod_cast (show T+1 ≤ 2^T from Nat.lt_two_pow_self)
    have ht3 : √(T:ℝ) ≤ T := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · rw [sqrt_div (by positivity)]
      let m : ℝ := ((range t).image fun r => pick d r ω).card
      have hm : 0 ≤ m := by unfold m; positivity
      have hmd : 1 ≤ √(1+m) := by
        simpa using sqrt_le_sqrt (show (1:ℝ) ≤ 1+m by linarith only [hm])
      rw [div_div_eq_mul_div]
      have hκt : κ*√(T:ℝ) / √(1+m) ≤ I*T :=
        (div_le_self (by positivity) hmd).trans
          (mul_le_mul hκI ht3 (sqrt_nonneg _) iPos.le)
      change 4*I + κ*√(T:ℝ) / √(1+m) ≤ _
      linarith only [hκt, mul_le_mul_of_nonneg_left ht2 iPos.le,
        mul_nonneg iPos.le (Nat.cast_nonneg (α := ℝ) T)]
  have hdec (d r t) (hrt : r ≤ t) (ht : t < T) (ω) : b d t ω ≤ b d r ω := by
    rw [hscale d t ht ω,hscale d r (hrt.trans_lt ht) ω]
    have t0 : 0 < T := by omega
    have sub := card_le_card (image_mono (fun s => pick d s ω) (range_mono hrt))
    apply add_le_add_right
    apply div_le_div_of_nonneg_left hκ (by positivity)
    exact sqrt_le_sqrt (div_le_div_of_nonneg_right
      (add_le_add_right (by exact_mod_cast sub) _) (by positivity))
  have hinfo (t : ℕ) (ht : t < T) (ω η : Ω) (h : hist t ω = hist t η)
      (k d e) :
      (∀ r ≤ t, q d e r ω = q d e r η ∧ g d e r ω = g d e r η ∧
        v k d e r ω = v k d e r η) ∧
      (∀ r < t, pick d r ω = pick d r η ∧ z k d e r ω = z k d e r η) := by
    have same (r : ℕ) (hr : r ≤ t) : hist r ω = hist r η := by
      rcases hr.eq_or_lt with rfl|lr
      · exact h
      · exact (hrecord t ht ω η h r lr).1
    have past (j : Bool) (r : ℕ) (hr : r < t) :
        pick d r ω = pick d r η ∧ z j d e r ω = z j d e r η := by
      obtain ⟨first,second⟩ := (hrecord t ht ω η h r hr).2 d
      exact ⟨first,by rw [hobs _ _ _ r (hr.trans ht) ω, hobs _ _ _ r (hr.trans ht) η, first,second]⟩
    refine ⟨?_,past k⟩
    intro r hr
    obtain ⟨he,hv'⟩ := hpred r (hr.trans_lt ht) ω η (same r hr) k d e
    refine ⟨he,?_,hv'⟩
    have eq (s : ℕ) (hs : s ≤ t) : g d e s ω = g d e s η := by
      induction s using Nat.strong_induction_on with
      | h s ih =>
        have hbEq : b d s ω = b d s η := by
          rw [hscale _ s (hs.trans_lt ht) ω, hscale _ s (hs.trans_lt ht) η]
          have records : (range s).image (fun i => pick d i ω) =
              (range s).image (fun i => pick d i η) :=
            image_congr (fun i hi => (past k i ((mem_range.mp hi).trans_le hs)).1)
          rw [records]
        have hnEq : n d e s ω = n d e s η := by
          rw [hn _ _ s (hs.trans ht.le) ω,hn _ _ s (hs.trans ht.le) η]
          apply sum_congr rfl
          intro i hi
          have li := mem_range.mp hi
          have earlier := li.trans_le hs
          rw [(past true i earlier).2, ih i li earlier.le,
            (hpred i (earlier.trans ht) ω η (same i earlier.le) k d e).1]
        rw [hg _ _ s (hs.trans_lt ht) ω,hg _ _ s (hs.trans_lt ht) η,hbEq,hnEq]
    exact eq r hr
  have fixed (H : ℕ → Ω → S) (z q g v : ℕ → Ω → ℝ)
      (hz : ∀ t < T, ∀ ω, 0 ≤ z t ω ∧ z t ω ≤ 1)
      (hq : ∀ t < T, ∀ ω, 0 ≤ q t ω)
      (hzero : ∀ t < T, ∀ ω, q t ω = 0 → z t ω = 0)
      (hv : ∀ t < T, ∀ ω, 0 ≤ v t ω)
      (hinfo : ∀ t < T, ∀ ω η, H t ω = H t η →
        (∀ r ≤ t, q r ω = q r η ∧ g r ω = g r η ∧ v r ω = v r η) ∧
        (∀ r < t, z r ω = z r η))
      (hmean : ∀ t < T, ∀ f : Ω → ℝ, (∀ ω η, H t ω = H t η → f ω = f η) →
        ∑ ω, w ω * (f ω * (z t ω - q t ω * v t ω)) = 0)
      (a I : ℝ) (ha : 0 < a) (hI : 0 < I) :
      let E := fun (t : ℕ) (ω : Ω) =>
        a * ∑ r ∈ range t, (z r ω / (q r ω + g r ω) - v r ω)
      let good := fun (t : ℕ) (ω : Ω) => ∀ r < t, a ≤ g r ω
      let hit := fun (t : ℕ) (ω : Ω) => ∃ s ≤ t, good s ω ∧ I ≤ E s ω
      (∑ ω, if hit T ω then w ω else 0) ≤ exp (-I) := by
    intro E good hit
    have step (x p b y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hp : 0 ≤ p)
        (hp0 : p = 0 → x = 0) (hy : 0 ≤ y) (hb : a ≤ b) :
        exp (a * (x / (p + b) - y)) ≤
          1 + (a * exp (-(a * y)) / p) * (x - p * y) := by
      rcases hp.eq_or_lt with he|hp'
      · have h := hp0 he.symm
        rw [h, ← he]
        simp only [zero_div, zero_sub, mul_neg, div_zero, zero_mul, neg_zero, add_zero]
        exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hy))
      have hb' : 0 < p + b := by linarith
      have hu : exp (a * (x / (p + b))) ≤ 1 + a * x / p := by
        let u := a * (x / (p + b))
        have hu0 : 0 ≤ u := mul_nonneg ha.le (div_nonneg hx hb'.le)
        have hxb : a * x ≤ b := (mul_le_of_le_one_right ha.le hx').trans hb
        have hub : u * (p + a*x) ≤ a*x := by
          calc
            _ ≤ u * (p + b) := mul_le_mul_of_nonneg_left (by linarith) hu0
            _ = a*x := by unfold u; field_simp
        have hr : 1 ≤ (1 + a*x/p) * (1-u) := by
          apply le_of_mul_le_mul_right _ hp'
          field_simp
          nlinarith
        change exp u ≤ _
        apply (mul_le_mul_iff_left₀ (exp_pos (-u))).mp
        rw [← exp_add, add_neg_cancel, exp_zero]
        exact hr.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-u)])
          (by positivity))
      rw [mul_sub, sub_eq_add_neg, exp_add]
      refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_
      have h1 : (1 + a*y) * exp (-(a*y)) ≤ 1 := by
        calc
          _ ≤ exp (a*y) * exp (-(a*y)) := mul_le_mul_of_nonneg_right
            (by linarith [add_one_le_exp (a*y)]) (exp_pos _).le
          _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      calc
        _ = (1+a*y) * exp (-(a*y)) + a * exp (-(a*y)) / p * (x-p*y) := by
          field_simp
          ring
        _ ≤ _ := add_le_add_left h1 _
    let M := fun (t : ℕ) (ω : Ω) =>
      if hit t ω then exp I else if good t ω then exp (E t ω) else 0
    let f := fun (t : ℕ) (ω : Ω) =>
      if ¬hit t ω ∧ good (t+1) ω then
        exp (E t ω) * (a * exp (-(a * v t ω)) / q t ω)
      else 0
    have predictable (t : ℕ) (ht : t < T) (ω η : Ω) (h : H t ω = H t η) :
        f t ω = f t η := by
      obtain ⟨pred, past⟩ := hinfo t ht ω η h
      have agree (s : ℕ) (hs : s ≤ t) : E s ω = E s η := by
        unfold E
        congr 1
        apply sum_congr rfl
        intro r hr
        have hrt := (mem_range.mp hr).trans_le hs
        obtain ⟨a1,a2,a3⟩ := pred r hrt.le
        rw [a1, a2, a3, past r hrt]
      have valid (s : ℕ) (hs : s ≤ t+1) : good s ω ↔ good s η := by
        unfold good
        apply forall_congr'
        intro r
        apply forall_congr'
        intro hr
        rw [(pred r (by omega)).2.1]
      have hitEq : hit t ω ↔ hit t η := by
        unfold hit
        apply exists_congr
        intro s
        by_cases hs : s ≤ t
        · rw [agree s hs, valid s (by omega)]
        · simp only [hs, false_and]
      unfold f
      simp only [hitEq, valid (t+1) le_rfl, agree t le_rfl, (pred t le_rfl).1,
        (pred t le_rfl).2.2]
    have drift (t : ℕ) (ht : t < T) (ω : Ω) :
        M (t+1) ω ≤ M t ω + f t ω * (z t ω - q t ω * v t ω) := by
      by_cases crossed : hit t ω
      · have next : hit (t+1) ω := by
          obtain ⟨s,hs,d⟩ := crossed
          exact ⟨s, by omega, d⟩
        simp [M, f, crossed, next]
      have fresh (hn : hit (t+1) ω) : good (t+1) ω ∧ I ≤ E (t+1) ω := by
        obtain ⟨s,hs,d⟩ := hn
        rcases Nat.eq_or_lt_of_le hs with rfl|hs'
        · exact d
        · exact (crossed ⟨s, by omega, d⟩).elim
      by_cases active : good (t+1) ω
      · have curr : good t ω := fun r hr => active r (by omega)
        have bound : M (t+1) ω ≤ exp (E (t+1) ω) := by
          by_cases h : hit (t+1) ω
          · simpa only [M, if_pos h] using exp_le_exp.mpr (fresh h).2
          · simp [M, h, active]
        refine bound.trans ?_
        have inc : E (t+1) ω = E t ω + a * (z t ω / (q t ω + g t ω) - v t ω) := by
          simp only [E, sum_range_succ, mul_add]
        rw [inc, exp_add]
        refine (mul_le_mul_of_nonneg_left
          (step _ _ _ _ (hz t ht ω).1 (hz t ht ω).2 (hq t ht ω)
            (hzero t ht ω) (hv t ht ω) (active t (by omega))) (exp_pos _).le).trans ?_
        simp only [M, f, if_neg crossed, if_pos curr, if_pos (And.intro crossed active),
          mul_add, mul_one, mul_assoc, le_refl]
      · have nothit : ¬hit (t+1) ω := fun h => active (fresh h).1
        simp only [M, f, if_neg nothit, if_neg crossed, if_neg active,
          if_neg (show ¬(¬hit t ω ∧ good (t+1) ω) from fun e => active e.2),
          zero_mul, add_zero]
        split <;> positivity
    have budget (s : ℕ) (hs : s ≤ T) : ∑ ω, w ω * M s ω ≤ 1 := by
      induction s with
      | zero =>
        have m (ω : Ω) : M 0 ω = 1 := by
          have ne : ¬hit 0 ω := by simp [hit, E, hI.not_ge]
          simp [M, ne, good, E]
        simp [m, hnorm]
      | succ t ih =>
        have ht : t < T := by omega
        refine (sum_le_sum (s := univ) (fun ω _ =>
          mul_le_mul_of_nonneg_left (drift t ht ω) (hw ω))).trans ?_
        simp only [mul_add, sum_add_distrib, hmean t ht (f t) (predictable t ht), add_zero]
        exact ih ht.le
    apply (mul_le_mul_iff_left₀ (exp_pos I)).mp
    rw [← exp_add, neg_add_cancel, exp_zero, sum_mul]
    refine le_trans (sum_le_sum ?_) (budget T le_rfl)
    intro ω _
    by_cases h : hit T ω
    · simp [M, h]
    · have := hw ω
      simp only [if_neg h, zero_mul, M]
      split <;> positivity


  -- Turn each first-visit candidate into a predictable process by
  -- masking all episodes up to and including the candidate episode.
  let U := 4*I*2^T/μ
  let J := Bool × Fin H × Fin T × Fin (2*T+1)
  let a := fun j : J => U / (2:ℝ)^j.2.2.2.val
  let eJ := fun (j : J) (ω : Ω) => pick j.2.1 j.2.2.1.val ω
  let Z := fun (j : J) (r : ℕ) (ω : Ω) => if j.2.2.1.val < r then
    z j.1 j.2.1 (eJ j ω) r ω else 0
  let Q := fun (j : J) (r : ℕ) (ω : Ω) => if j.2.2.1.val < r then
    q j.2.1 (eJ j ω) r ω else 0
  let G := fun (j : J) (r : ℕ) (ω : Ω) => if j.2.2.1.val < r then
    g j.2.1 (eJ j ω) r ω else U
  let V := fun (j : J) (r : ℕ) (ω : Ω) => if j.2.2.1.val < r then
    v j.1 j.2.1 (eJ j ω) r ω else 0
  let bad := fun (j : J) (ω : Ω) => ∃ s ≤ T, (∀ r < s, a j ≤ G j r ω) ∧
    I ≤ a j * ∑ r ∈ range s, (Z j r ω / (Q j r ω + G j r ω) - V j r ω)
  have ja (j : J) : 0 < a j := by unfold a U; positivity
  have be (j : J) : (∑ ω, if bad j ω then w ω else 0) ≤ exp (-I) := by
    have ep (t : ℕ) (ht : t < T) (ω η : Ω) (h : hist t ω = hist t η)
        (hp : j.2.2.1.val < t) : eJ j ω = eJ j η :=
      ((hinfo t ht ω η h j.1 j.2.1 (eJ j ω)).2 _ hp).1
    refine fixed hist (Z j) (Q j) (G j) (V j) ?_ ?_ ?_ ?_ ?_ ?_ (a j) I (ja j) iPos
    · intro t ht ω
      unfold Z
      split
      · exact hz _ _ _ _ ht ω
      · norm_num
    · intro t ht ω
      unfold Q
      split
      · exact hq _ _ _ ht ω
      · exact le_rfl
    · intro t ht ω
      unfold Q Z
      split
      · exact hzero _ _ _ _ ht ω
      · simp
    · intro t ht ω
      unfold V
      split
      · exact hv _ _ _ _ ht ω
      · exact le_rfl
    · intro t ht ω η h
      obtain ⟨pred,past⟩ := hinfo t ht ω η h j.1 j.2.1 (eJ j ω)
      constructor
      · intro r hr
        by_cases use : j.2.2.1.val < r
        · simp only [Q, G, V, if_pos use, ← ep t ht ω η h (use.trans_le hr)]
          exact pred _ hr
        · simp [Q, G, V, use]
      · intro r hr
        by_cases use : j.2.2.1.val < r
        · simp only [Z, if_pos use, ← ep t ht ω η h (use.trans hr)]
          exact (past _ hr).2
        · simp [Z, use]
    · intro t ht f hf
      by_cases use : j.2.2.1.val < t
      · simp only [Q, V, Z, if_pos use]
        calc
          _ = ∑ ω, ∑ e, w ω * ((if eJ j ω = e then f ω else 0) *
              (z j.1 j.2.1 e t ω - q j.2.1 e t ω * v j.1 j.2.1 e t ω)) := by
              apply sum_congr rfl
              intro ω _
              simp [ite_mul, mul_ite]
          _ = 0 := by
            rw [sum_comm]
            apply sum_eq_zero
            intro e _
            exact hmean _ _ _ _ ht (fun ω => if eJ j ω = e then f ω else 0)
              (fun ω η h => by rw [hf ω η h, ep t ht ω η h use])
      · simp [Q, V, Z, use]
  have grid (x : ℝ) (low : 4*I / (μ*2^T) ≤ x) (hi : x ≤ U) :
      ∃ i : Fin (2*T+1), U / 2^i.val ≤ x ∧ x ≤ 2*(U / 2^i.val) := by
    have nonempty : ∃ j : ℕ, U / 2^j ≤ x := by
      refine ⟨2*T, ?_⟩
      convert low using 1
      unfold U
      rw [two_mul T, pow_add]
      field_simp
    let j := Nat.find nonempty
    have hj : j ≤ 2*T := by
      apply Nat.find_min'
      convert low using 1
      unfold U
      rw [two_mul T, pow_add]
      field_simp
    refine ⟨⟨j, by omega⟩, Nat.find_spec nonempty, ?_⟩
    change x ≤ 2*(U/2^j)
    by_cases hj0 : j = 0
    · simp only [hj0, pow_zero, div_one]
      have hU : 0 < U := by unfold U; positivity
      linarith
    have prev : x < U / 2^(j-1) := lt_of_not_ge (Nat.find_min nonempty
      (show j-1 < j by omega))
    have aux : (2:ℝ)^j = 2^(j-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc
      _ ≤ U / 2^(j-1) := prev.le
      _ = _ := by rw [aux]; field_simp
  have safe (ω : Ω) (all : ∀ j, ¬bad j ω) : ok ω := by
    intro d e s hs
    let N := fun t => n d e t ω
    let B := fun t => b d t ω
    let R := fun t => g d e t ω
    let D := fun (k : Bool) (t : ℕ) => z k d e t ω / (q d e t ω + R t)
    have nb (t : ℕ) (ht : t < T) : 4*I ≤ B t := (hb d t ht ω).1
    have stepN (t : ℕ) (ht : t < T) : N (t+1) = N t + D true t := by
      unfold N D R
      rw [hn d e _ ht ω, hn d e t ht.le ω, sum_range_succ]
    have estimate (k : Bool) (t : ℕ) (ht : t < T) (hN : 0 ≤ N t) :
        0 ≤ D k t ∧ D k t ≤ (μ+N t)/B t := by
      have hB : 0 < B t := by linarith only [nb t ht, iPos]
      have id : R t = B t / (μ + N t) := hg _ _ _ ht ω
      have rt : 0 < R t := by rw [id]; positivity
      have hqt := hq d e t ht ω
      obtain ⟨h0,h1⟩ := hz k d e t ht ω
      unfold D
      refine ⟨by positivity, ?_⟩
      calc
        _ ≤ 1 / R t := div_le_div₀ (by norm_num) h1 rt (by linarith only [hqt])
        _ = _ := by rw [id]; field_simp
    have hull (t : ℕ) (ht : t ≤ T) : 0 ≤ N t ∧ μ + N t ≤ μ*2^t := by
      induction t with
      | zero => simp [N, hn _ _ 0 (Nat.zero_le T)]
      | succ t ih =>
        have ht' : t < T := ht
        obtain ⟨nn, up⟩ := ih ht'.le
        obtain ⟨de, dw⟩ := estimate true t ht' nn
        have hB : 1 ≤ B t := by linarith only [nb t ht', hI]
        have aux : D true t ≤ μ + N t := dw.trans (div_le_self (by positivity) hB)
        rw [stepN t ht', pow_succ]
        exact ⟨add_nonneg nn de, by linarith only [aux, up]⟩
    have mono (r t : ℕ) (hr : r ≤ t) (ht : t ≤ T) : N r ≤ N t := by
      induction t with
      | zero => exact le_of_eq (congrArg N (Nat.eq_zero_of_le_zero hr))
      | succ t ih =>
        rcases Nat.eq_or_lt_of_le hr with h|h
        · rw [h]
        have ht' : t < T := ht
        rw [stepN t ht']
        exact le_add_of_le_of_nonneg (ih (Nat.le_of_lt_succ h) ht'.le)
          (estimate true t ht' (hull t ht'.le).1).1
    have Bs := nb s hs
    have Bs0 : 0 < B s := by linarith only [Bs,iPos]
    have nn := (hull s hs.le).1
    have Rs : R s = B s / (μ+N s) := hg d e s hs ω
    have Rp : 0 < R s := by rw [Rs]; positivity
    have low : 4*I / (μ*2^T) ≤ R s := by
      rw [Rs]
      exact div_le_div₀ Bs0.le Bs (by positivity)
        ((hull s hs.le).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hs.le) hμ.le))
    have high : R s ≤ U := by
      rw [Rs]
      exact div_le_div₀ ((Bs0.le).trans (hb d s hs ω).2) (hb d s hs ω).2 hμ (by linarith only [nn])
    have rdec (t : ℕ) (ht : t ≤ s) : R s ≤ R t := by
      rw [Rs,show R t = B t / (μ+N t) from hg d e t (ht.trans_lt hs) ω]
      have nt := (hull t (ht.trans hs.le)).1
      exact div_le_div₀ (by linarith only [nb t (ht.trans_lt hs), iPos]) (hdec d t s ht hs ω)
        (by positivity) (by linarith only [mono t s ht hs.le])
    -- Bind the random coordinate to its earliest occurrence. The
    -- first sample itself cannot enter a predictable process.
    have unweighted (k : Bool) :
        (∑ r ∈ range (s+1), (D k r - v k d e r ω)) ≤ (μ+2*I*(μ+N s))/B s := by
      by_cases existsτ : ∃ t, t ≤ s ∧ pick d t ω = e
      · let τ := Nat.find existsτ
        obtain ⟨le, picked⟩ : τ ≤ s ∧ pick d τ ω = e := Nat.find_spec existsτ
        have hτ : τ < T := le.trans_lt hs
        have unseen (l : Bool) (r : ℕ) (hr : r < τ) : z l d e r ω = 0 :=
          hmiss _ _ _ _ (hr.trans hτ) ω
            (fun he => Nat.find_min existsτ hr ⟨hr.le.trans le, he⟩)
        have nτ : N τ = 0 := by
          unfold N
          rw [hn _ _ τ hτ.le ω]
          exact sum_eq_zero fun r hr => by rw [unseen _ r (mem_range.mp hr), zero_div]
        have init : D k τ ≤ μ / B s := by
          refine (estimate k τ hτ nτ.ge).2.trans ?_
          rw [nτ, add_zero]
          exact div_le_div_of_nonneg_left hμ.le Bs0 (hdec d τ s le hs ω)
        obtain ⟨i, il, iu⟩ := grid (R s) low high
        let j : J := (k,d,⟨τ,hτ⟩,i)
        let X := fun r => Z j r ω / (Q j r ω + G j r ω) - V j r ω
        have compliant (r : ℕ) (hr : r < s+1) : a j ≤ G j r ω := by
          unfold G
          by_cases h : τ < r
          · rw [if_pos (show j.2.2.1.val < r from h)]
            change U / 2^i.val ≤ g d (pick d τ ω) r ω
            rw [picked]
            exact il.trans (rdec r (Nat.le_of_lt_succ hr))
          · rw [if_neg (show ¬j.2.2.1.val < r from h)]
            exact il.trans high
        have tail : a j * (∑ r ∈ range (s+1), X r) < I :=
          lt_of_not_ge (fun big => all j ⟨s+1,hs,compliant,big⟩)
        have bound : (∑ r ∈ range (s+1), X r) ≤ 2*I*(μ+N s)/B s := by
          have ha : R s ≤ 2*a j := iu
          calc
            _ ≤ I / a j := ((le_div_iff₀ (ja j)).mpr (by rw [mul_comm]; exact tail.le))
            _ ≤ (2*I) / R s := (div_le_div_iff₀ (ja j) Rp).mpr
              (by nlinarith only [mul_le_mul_of_nonneg_left ha iPos.le])
            _ = _ := by rw [Rs]; field_simp
        have each (r : ℕ) (hr : r ∈ range (s+1)) :
            D k r - v k d e r ω ≤ X r + (if r = τ then D k τ else 0) := by
          have vp := hv k d e r ((Nat.le_of_lt_succ (mem_range.mp hr)).trans_lt hs) ω
          change D k r - v k d e r ω ≤
            (if τ < r then z k d (pick d τ ω) r ω else 0) /
            ((if τ < r then q d (pick d τ ω) r ω else 0) +
              (if τ < r then g d (pick d τ ω) r ω else U)) -
              (if τ < r then v k d (pick d τ ω) r ω else 0) + _
          rw [picked]
          rcases lt_trichotomy r τ with lt|eq|gt
          · simp [lt.not_gt,lt.ne,D,unseen k r lt,vp]
          · subst r
            simp only [lt_self_iff_false, if_false, zero_div, sub_zero, if_true, zero_add]
            exact sub_le_self _ vp
          · simp [gt,gt.ne',D,R]
        refine (sum_le_sum each).trans ?_
        rw [sum_add_distrib, sum_ite_eq' (range (s+1)) τ,
          if_pos (mem_range.mpr (Nat.lt_succ_of_le le))]
        convert add_le_add bound init using 1
        ring
      · have rhs : 0 ≤ (μ+2*I*(μ+N s))/B s := by positivity
        refine le_trans (sum_nonpos ?_) rhs
        intro r hr
        have h := Nat.le_of_lt_succ (mem_range.mp hr)
        have notpicked : pick d r ω ≠ e := fun a => existsτ ⟨r,h,a⟩
        unfold D
        rw [hmiss _ _ _ _ (h.trans_lt hs) ω notpicked, zero_div, zero_sub]
        exact neg_nonpos.mpr (hv _ _ _ _ (h.trans_lt hs) ω)
    have ps : 0 ≤ P d e (s+1) ω :=
      sum_nonneg fun r hr => hv _ _ _ r ((Nat.le_of_lt_succ (mem_range.mp hr)).trans_lt hs) ω
    have counts : N (s+1) ≤ 2*μ+2*P d e (s+1) ω := by
      have reach := unweighted true
      rw [sum_sub_distrib] at reach
      change (∑ r ∈ range (s+1), D true r) - P d e (s+1) ω ≤ _ at reach
      have nh : N (s+1) = ∑ r ∈ range (s+1), D true r := hn d e _ hs ω
      rw [← nh] at reach
      have ub : (μ + 2 * I * (μ + N s)) / B s ≤ μ + N s / 2 := by
        apply (div_le_iff₀ Bs0).mpr
        have monoB := mul_le_mul_of_nonneg_left Bs (show 0 ≤ μ + N s/2 by positivity)
        linarith only [monoB, mul_le_mul_of_nonneg_left hI hμ.le, hμ]
      linarith only [reach,ub,mono s (s+1) (by omega) hs]
    refine ⟨counts,(unweighted false).trans ?_⟩
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ Bs0.le
    have x := mul_le_mul_of_nonneg_left
      ((mono s (s+1) (by omega) hs).trans counts) iPos.le
    linarith only [x,mul_le_mul_of_nonneg_left hI hμ.le,mul_nonneg iPos.le ps]
  -- The grid and the two estimators are the only multiplicity costs
  -- besides the H*T possible discovery opportunities.
  have cover (ω : Ω) :
      w ω ≤ (if ok ω then w ω else 0) + ∑ j : J, if bad j ω then w ω else 0 := by
    have pos (j : J) (_ : j ∈ (univ : Finset J)) :
        0 ≤ (if bad j ω then w ω else 0) := by split <;> first | exact hw ω | exact le_rfl
    by_cases h : ok ω
    · rw [if_pos h]
      exact le_add_of_nonneg_right (sum_nonneg pos)
    · rw [if_neg h, zero_add]
      obtain ⟨j,hj⟩ : ∃ j, bad j ω := by
        by_contra! contra
        exact h (safe ω contra)
      simpa only [if_pos hj] using
        (single_le_sum (f := fun j : J => if bad j ω then w ω else 0) pos (mem_univ j))
  have p := sum_le_sum (s := univ) (fun ω _ => cover ω)
  rw [hnorm,sum_add_distrib,sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset J))] at p
  have bound := sum_le_sum (s := (univ : Finset J)) (fun j _ => be j)
  simp only [sum_const,card_univ,J,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at bound
  linarith only [p,bound]

end AdaptiveFTRL.Foundations.Concentration
