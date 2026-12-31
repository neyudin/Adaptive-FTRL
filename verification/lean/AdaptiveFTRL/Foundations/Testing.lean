import Mathlib

namespace AdaptiveFTRL.Foundations.Testing
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Finset Real

open scoped Classical
/- Theorem 15, adaptive k-arm experiment for the lower bound. The same
   experiment with d = 1 gives the last-stage case of Corollary 4.

   Ω is a finite space of observation tapes under fair coins. Flipping
   the t-th coin preserves its null law w, the earlier coins, and every arm
   choice through t. Later choices and the recommendation may depend on
   that coin. On uniform Boolean tapes these are the coordinate flips.

   Seed, the space of the learner's independent randomization, can be
   arbitrary. For fixed T the decision tables and failure flags used in the
   proof have only finitely many possible values. The code of a seed is
   this pair of tables. Pr is used only on the finite partition by codes.
   We require nonnegative probabilities summing to one on that partition
   and zero probability on the empty set. These are precisely the inputs
   needed from the seed law. No particular seed is assumed accurate.

   When arm j is better, the null weight of each tape is multiplied by
   the product of the one-coin ratios below. Normalization of these laws
   and their summed log likelihoods are proved by coin flips. Repeating
   one observation d times gives gap d · (4ε/d) · (1 - ρⱼ). The hypothesis
   bounds the probability that this exceeds ε in each alternative.
   No KL, testing or concentration bound is assumed. The conclusion uses
   (k-1)d², equal to Φ at a maximizing depth. The encoding of game trees
   as tapes is outside this statement. -/
theorem result {Ω Seed : Type*} [Fintype Ω] (k T : ℕ) (hk : 2 ≤ k)
    (ε d δ : ℝ) (he : 0 < ε) (hd : 0 < d) (he' : ε ≤ d / 16)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
    (A : Seed → ℕ → Ω → Fin k) (bit : ℕ → Ω → Bool)
    (flip : ℕ → Ω ≃ Ω)
    (law : ∀ t < T, ∀ ω, w (flip t ω) = w ω)
    (coin : ∀ t < T, ∀ ω, bit t (flip t ω) = !(bit t ω))
    (past : ∀ t < T, ∀ s < t, ∀ ω, bit s (flip t ω) = bit s ω)
    (causal : ∀ a t, t < T → ∀ s ≤ t, ∀ ω, A a s (flip t ω) = A a s ω)
    (recmd : Seed → Ω → Fin k → ℝ) (nonneg : ∀ a ω j, 0 ≤ recmd a ω j)
    (valid : ∀ a ω, ∑ j, recmd a ω j = 1)
    (Pr : Set Seed → ℝ) (empty : Pr ∅ = 0) :
    let z := 8 * ε / d
    let code := fun a : Seed =>
      ((fun (t : Fin T) => A a t.val),
       (fun ω j => decide (ε < d*(4*ε/d)*(1 - recmd a ω j))))
    let mass := fun f => Pr {a | code a = f}
    let risk := fun (f : (Fin T → Ω → Fin k) × (Ω → Fin k → Bool)) (j : Fin k) =>
      ∑ ω, if f.2 ω j then w ω * ∏ t ∈ range T,
         (if h : t < T then
            if f.1 ⟨t,h⟩ ω = j then (if bit t ω then 1+z else 1-z) else 1
          else 1) else 0
    (∀ f, 0 ≤ mass f) → (∑ f, mass f = 1) →
    (∀ j, (∑ f, mass f * risk f j) ≤ δ) →
    ((k:ℝ)-1)*d^2 / (128*ε^2) * log (1/δ) ≤ (T:ℝ) := by
  classical
  intro z code mass risk hmass total accuracy
  have aggregate : ∑ f, mass f * (∑ j, risk f j) ≤ k*δ := by
    simp only [mul_sum]
    rw [sum_comm]
    exact (sum_le_sum (s := univ) (fun j _ => accuracy j)).trans
      (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
  have choose : ∃ a : Seed, (∑ j, risk (code a) j) ≤ k*δ := by
    by_contra! h
    obtain ⟨f₀,hf₀⟩ : ∃ f, 0 < mass f := by
      by_contra! h'
      have p := sum_nonpos (s := univ) (fun f _ => h' f)
      linarith
    have lt f (hf : 0 < mass f) : mass f * (k*δ) < mass f * ∑ j, risk f j := by
      have ex : ∃ a, code a = f := by
        by_contra! n
        have h0 : {a | code a = f} = (∅ : Set Seed) := by
          ext x; simp [n x]
        simp [mass,h0,empty] at hf
      obtain ⟨a,rfl⟩ := ex
      exact mul_lt_mul_of_pos_left (h a) hf
    have s : ∑ f, mass f * (k*δ) < ∑ f, mass f * ∑ j, risk f j := by
      refine sum_lt_sum ?_ ⟨f₀, mem_univ _, lt f₀ hf₀⟩
      intro f _
      rcases (hmass f).eq_or_lt with h0 | hp
      · simp [← h0]
      · exact (lt f hp).le
    rw [← sum_mul, total, one_mul] at s
    exact (not_lt.mpr aggregate) s
  obtain ⟨a₀,havg⟩ := choose
  let arm := A a₀
  let ρ := recmd a₀
  have adapt := causal a₀
  have hn := nonneg a₀
  have hs := valid a₀
  change ∀ t < T, ∀ s ≤ t, ∀ ω, arm s (flip t ω) = arm s ω at adapt
  change ∀ ω j, 0 ≤ ρ ω j at hn
  change ∀ ω, ∑ j, ρ ω j = 1 at hs
  let r := fun j t ω => if arm t ω = j then
      (if bit t ω then 1 + z else 1 - z) else 1
  let L := fun j n ω => ∏ t ∈ range n, r j t ω
  let fail := fun j => ∑ ω, if ε < d*(4*ε/d)*(1 - ρ ω j) then w ω * L j T ω else 0
  have hacc : ∑ j, fail j ≤ k*δ := by
    refine le_trans (le_of_eq ?_) havg
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro ω _
    simp only [code,decide_eq_true_eq,← show recmd a₀ = ρ by rfl]
    split
    · congr 1
      apply prod_congr rfl
      intro t ht
      rw [dif_pos (mem_range.mp ht)]
    · rfl
  have zp : 0 < z := by dsimp [z]; positivity
  have zsmall : z ≤ 1 / 2 := (div_le_iff₀ hd).mpr (by linarith)
  have rp (j : Fin k) (t : ℕ) (ω : Ω) : 0 < r j t ω := by
    unfold r
    split_ifs <;> linarith
  have lp (j : Fin k) (ω : Ω) : 0 < L j T ω :=
    Finset.prod_pos fun i _ => rp j i ω
  have norm (j : Fin k) (n : ℕ) (hnT : n ≤ T) : ∑ ω, w ω * L j n ω = 1 := by
    induction n with
    | zero => simpa [L] using hnorm
    | succ t ih =>
      have ht : t < T := hnT
      have pre (ω : Ω) : L j t (flip t ω) = L j t ω := by
        apply prod_congr rfl
        intro s hs'
        have hst := mem_range.mp hs'
        simp only [r, adapt t ht s hst.le ω, past t ht s hst ω]
      have pair (ω : Ω) : r j t (flip t ω) + r j t ω = 2 := by
        simp only [r, adapt t ht t le_rfl ω, coin t ht ω]
        cases bit t ω <;> by_cases hj : arm t ω = j <;> simp [hj] <;> ring
      have add (ω : Ω) :
          w (flip t ω) * L j (t+1) (flip t ω) + w ω * L j (t+1) ω =
          2 * (w ω * L j t ω) := by
        have step (a : Ω) : L j (t+1) a = L j t a * r j t a := prod_range_succ _ _
        rw [law t ht, step, step, pre, ← mul_add, ← mul_add, pair]
        ring
      have a := sum_congr (s₁ := univ) rfl (fun ω _ => add ω)
      rw [sum_add_distrib, ← mul_sum, ih ht.le,
        Equiv.sum_comp (flip t) (fun ω => w ω * L j (t+1) ω)] at a
      linarith
  -- Sum the log likelihoods over alternatives before averaging over tapes.
  let R := fun t ω => if bit t ω then 1+z else 1-z
  have one (t : ℕ) (ω : Ω) : ∑ j : Fin k, log (r j t ω) = log (R t ω) := by
    have e (j : Fin k) : log (r j t ω) = if arm t ω = j then log (R t ω) else 0 := by
      by_cases hj : arm t ω = j <;> simp [r,R,hj]
    simp only [e, sum_ite_eq, mem_univ, if_true]
  have ltape (ω : Ω) : ∑ j : Fin k, log (L j T ω) = ∑ t ∈ range T, log (R t ω) := by
    have e (j : Fin k) : log (L j T ω) = ∑ t ∈ range T, log (r j t ω) :=
      Real.log_prod fun t _ => (rp j t ω).ne'
    simp only [e]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => one t ω
  have p1 : 0 < 1-z := by linarith
  have p2 : 0 < 1+z := by positivity
  have flog (t : ℕ) (ht : t < T) :
      ∑ ω, w ω * log (R t ω) = log (1-z^2)/2 := by
    have pair (ω : Ω) :
        w (flip t ω) * log (R t (flip t ω)) + w ω * log (R t ω) =
        w ω * log (1-z^2) := by
      rw [law t ht, ← mul_add, show 1-z^2=(1-z)*(1+z) by ring,
        Real.log_mul p1.ne' p2.ne']
      simp only [R, coin t ht ω]
      cases bit t ω <;> simp [add_comm]
    have a := sum_congr (s₁ := univ) rfl (fun ω _ => pair ω)
    rw [sum_add_distrib, ← sum_mul, hnorm,
      Equiv.sum_comp (flip t) (fun ω => w ω * log (R t ω))] at a
    linarith
  let D := fun j => ∑ ω, w ω * log (L j T ω)
  have agg : ∑ j, D j = T * (log (1-z^2)/2) := by
    unfold D
    rw [sum_comm]
    simp only [← mul_sum, ltape]
    simp only [mul_sum]
    rw [sum_comm]
    exact (sum_congr rfl (fun t ht => flog t (mem_range.mp ht))).trans
      (by rw [sum_const,card_range,nsmul_eq_mul])
  -- Variational testing argument, applied to each alternative.
  let M := log (1/δ)
  have plus : 0 < 1 / δ := by positivity
  have high : 8 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hm : 0 ≤ M := Real.log_nonneg (by linarith)
  have h2 : 3 * log 2 ≤ M := by
    have a := Real.log_le_log (x := (2:ℝ)^3) (by norm_num)
      (show (2:ℝ)^3 ≤ 1/δ by rw [show (2:ℝ)^3 = 8 by norm_num]; exact high)
    rw [Real.log_pow] at a
    rw [show ((3:ℕ):ℝ) = 3 by norm_num] at a
    exact a
  let bad := fun j ω => ε < d*(4*ε/d)*(1 - ρ ω j)
  let score := fun j ω => if bad j ω then M else 0
  let B := fun j => ∑ ω, w ω * score j ω
  have test (j : Fin k) : D j + B j ≤ log 2 - 1/2 + fail j / (2*δ) := by
    have point (ω : Ω) :
        w ω * log (L j T ω) + w ω * score j ω ≤
        w ω * log 2 + w ω * L j T ω / 2 +
          (if bad j ω then w ω * L j T ω else 0) / (2*δ) - w ω := by
      have l := lp j ω
      have h := hw ω
      by_cases fail : bad j ω
      · have a := Real.log_le_sub_one_of_pos
          (show 0 < L j T ω*(1/δ)/2 by positivity)
        rw [Real.log_div (by positivity) (by norm_num),Real.log_mul l.ne' plus.ne'] at a
        have aa := mul_le_mul_of_nonneg_left a h
        have b : w ω * (L j T ω*(1/δ)/2 - 1) = w ω * L j T ω / (2*δ) - w ω := by ring
        rw [b] at aa
        simp only [score,fail,if_true,M]
        linarith [mul_nonneg h l.le]
      · have a := Real.log_le_sub_one_of_pos (show 0 < L j T ω/2 by positivity)
        rw [Real.log_div l.ne' (by norm_num)] at a
        simp only [score,fail,if_false,mul_zero,zero_div]
        linarith [mul_le_mul_of_nonneg_left a h]
    have a := sum_le_sum (s := univ) (fun ω _ => point ω)
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul,
      hnorm,norm j T le_rfl] at a
    unfold D B fail
    unfold bad at a
    linarith only [a]
  -- At most one coordinate of the recommendation can carry mass ≥ 3/4.
  have count (ω : Ω) : ((k:ℝ)-1) * M ≤ ∑ j, score j ω := by
    have low (j : Fin k) (h : ¬bad j ω) : 3/4 ≤ ρ ω j := by
      unfold bad at h
      rw [mul_div_cancel₀ _ hd.ne'] at h
      apply le_of_mul_le_mul_left _ he
      linarith
    by_cases heavy : ∃ j, ¬bad j ω
    · obtain ⟨i,hi⟩ := heavy
      have eval' (j : Fin k) : score j ω = M - (if i = j then M else 0) := by
        by_cases ij : i = j
        · subst j; simp [score,hi]
        have hj : bad j ω := by
          by_contra n
          have a : ∑ l ∈ ({i,j} : Finset (Fin k)), ρ ω l ≤ ∑ l, ρ ω l :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => hn ω l)
          rw [sum_pair ij, hs] at a
          linarith [low i hi,low j n]
        simp [score,ij,hj]
      simp only [eval',sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        sum_ite_eq,mem_univ,if_true]
      exact le_of_eq (by ring)
    · have a : ∀ j, bad j ω := by simpa using heavy
      simp only [score,a,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith
  have count' : ((k:ℝ)-1) * M ≤ ∑ j, B j := by
    have a := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (count ω) (hw ω))
    unfold B
    rw [sum_comm]
    simpa only [← sum_mul, hnorm, one_mul, ← mul_sum] using a
  have sumtest := sum_le_sum (s := univ) (fun j _ => test j)
  rw [sum_add_distrib, agg, sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sumtest
  have failB : (∑ j, fail j) / (2*δ) ≤ (k:ℝ)/2 :=
    (div_le_iff₀ (by positivity)).mpr (by rw [show (k:ℝ)/2*(2*δ) = k*δ by ring]; exact hacc)
  -- Exact numerical constants.
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have info : ((k:ℝ)-1) * M ≤ 3 * T * (-log (1-z^2)/2) := by
    linarith only [sumtest, failB, count', mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg (sub_nonneg.mpr hk') hm]
  have zsq : z^2 ≤ 1 / 4 := by nlinarith
  have pos : 0 < 1-z^2 := by linarith
  have dkl : -log (1-z^2)/2 ≤ (2/3)*z^2 := by
    have q := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [Real.log_inv] at q
    have a : (1-z^2)⁻¹ ≤ 1+(4/3)*z^2 := by
      rw [← one_div,div_le_iff₀ pos]
      linarith [mul_nonneg (sub_nonneg.mpr zsq) (sq_nonneg z)]
    linarith
  have tot := info.trans (mul_le_mul_of_nonneg_left dkl (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have t := mul_le_mul_of_nonneg_right tot (sq_nonneg d)
  have e : 3 * T * (2/3*z^2) * d^2 = T * (128*ε^2) := by
    unfold z
    field_simp
    ring
  rw [e] at t
  change ((k:ℝ)-1)*d^2 * M ≤ (T:ℝ) * (128*ε^2)
  linarith only [t]

end AdaptiveFTRL.Foundations.Testing
