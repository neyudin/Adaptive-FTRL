import Mathlib

namespace AdaptiveFTRL.Foundations.Clock
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
open Finset Real
open scoped Classical

/- Proposition 23. Z contains the joint public and private random seed and
need not be finite. For any deterministic cutoff T, partition Z by the
actions, tests and failure flags at all binary reward prefixes of length
less than T. The masses Pr of these finitely many cells are the sole
inputs from the seed law. The proof checks that the representative of
each cell gives the same tables as every original seed in that cell.
The real-valued recommendations need not themselves have finite range.

In both fair games the tape is uniform and independent of the seed.
Column sees the same reward prefix and no information on the row menu.
The row can reconstruct its past moves from its seed and reward prefix.
The clocks are capped at T. Only failures strictly before T are counted.
E is any finite upper bound on the one-arm truncated mean, including the
original expectation. No bound on the original stopping time is assumed.
The product L defines the stopped alternative laws relative to fair tapes.
Agreement on fair games implies the common clock across games. The proof
derives normalization, the information bound and control of the cutoff. -/
theorem result {Z P X Y : Type} (k T : ℕ) (hk : 4 ≤ k)
    (ε δ E : ℝ) (he : 0 < ε) (he' : ε ≤ 1 / 16)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (htime : 0 < T) (hcut : 12*E ≤ T)
    (Pr : Set Z → ℝ)
    (shared : Z → P) (privateX : Z → X) (privateY : Z → Y)
    (request : P → X → List Bool → Fin k)
    (testX : ℕ → P → X → List Bool → Bool)
    (testY : P → Y → List Bool → Bool)
    (out : P → X → List Bool → Fin k → ℝ)
    (nonneg : ∀ p x v j, 0 ≤ out p x v j) (valid : ∀ p x v, ∑ j, out p x v j = 1) :
    let entry := fun (a : Z) (v : List Bool) =>
      (request (shared a) (privateX a) v,
       testX 1 (shared a) (privateX a) v,
       testX k (shared a) (privateX a) v,
       testY (shared a) (privateY a) v,
       fun j => decide (ε < 4*ε*(1-out (shared a) (privateX a) v j)))
    let code := fun a (t : Fin T) (b : Fin t.val → Bool) => entry a (List.ofFn b)
    let Seed := ↥(Set.range code)
    let rep := fun c : Seed => c.property.choose
    let pub := fun c => shared (rep c)
    let row := fun c => privateX (rep c)
    let col := fun c => privateY (rep c)
    let μ := fun c : Seed => Pr {a | code a = c.val}
    (∀ a (v : List Bool), v.length < T → entry (rep ⟨code a,a,rfl⟩) v = entry a v) ∧
    ((∀ c, 0 ≤ μ c) → (∑ c, μ c = 1) →
    let Ω := Seed × (Fin T → Bool)
    let w := fun ω : Ω => μ ω.1 / Fintype.card (Fin T → Bool)
    let bit := fun t (ω : Ω) => if h : t < T then ω.2 ⟨t,h⟩ else false
    let history := fun (t : ℕ) (ω : Ω) => List.ofFn (fun i : Fin t => bit i.val ω)
    let arm := fun t (ω : Ω) => request (pub ω.1) (row ω.1) (history t ω)
    let times := fun f : ℕ → Bool => insert T ((range T).filter (fun t => f t = true))
    let first := fun f => (times f).min' ⟨T, mem_insert_self _ _⟩
    let τX := fun n (ω : Ω) => first (fun t => testX n (pub ω.1) (row ω.1) (history t ω))
    let τY := fun ω : Ω => first (fun t => testY (pub ω.1) (col ω.1) (history t ω))
    let τ := τX k
    let ρ := fun ω : Ω => out (pub ω.1) (row ω.1) (history (τ ω) ω)
    let z := 8 * ε
    let r := fun j t ω => if arm t ω = j then
      (if t < τ ω then (if bit t ω then 1 + z else 1 - z) else 1) else 1
    let L := fun j n ω => ∏ t ∈ range n, r j t ω
    (∀ n, n = 1 ∨ n = k → (∑ ω, if τX n ω = τY ω then 0 else w ω) = 0) →
    (∑ ω, w ω * (τX 1 ω : ℝ) ≤ E) →
    (∀ j, (∑ ω, if τ ω < T ∧ ε < 4*ε*(1 - ρ ω j) then w ω * L j T ω else 0) ≤ δ) →
    (∀ ω, 0 < w ω → τX 1 ω = τ ω) ∧
    (∀ j, ∑ ω, w ω * L j T ω = 1) ∧
    (k:ℝ) * log (1/δ) / (128*ε^2) ≤ E) := by
  intro entry code Seed rep pub row col μ
  constructor
  · intro a v hv
    have eq : code (rep ⟨code a,a,rfl⟩) = code a := (show ∃ z, code z = code a from ⟨a,rfl⟩).choose_spec
    have m := congrFun (congrFun eq (⟨v.length,hv⟩ : Fin T)) v.get
    simpa only [code,List.ofFn_get] using m
  intro hμ total Ω w bit history arm times first τX τY τ ρ z r L agree mean hacc
  have hn (ω : Ω) (j : Fin k) : 0 ≤ ρ ω j := nonneg _ _ _ _
  have hs (ω : Ω) : ∑ j, ρ ω j = 1 := valid _ _ _
  have card : 0 < (Fintype.card (Fin T → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw (ω : Ω) : 0 ≤ w ω := div_nonneg (hμ _) card.le
  have hnorm : ∑ ω, w ω = 1 := by
    refine Eq.trans (Fintype.sum_prod_type w) ?_
    simp only [w, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ card.ne']
    exact total
  have sameClock (n : ℕ) (hn' : n = 1 ∨ n = k) (ω : Ω) (h : 0 < w ω) : τX n ω = τY ω := by
    by_contra no
    have d : (if τX n ω = τY ω then 0 else w ω) ≤
          ∑ a, if τX n a = τY a then 0 else w a := by
      apply single_le_sum _ (mem_univ ω)
      intro a _
      split <;> first | exact hw a | exact le_rfl
    rw [agree n hn', if_neg no] at d
    exact h.not_ge d
  have common (ω : Ω) (h : 0 < w ω) : τX 1 ω = τ ω :=
    (sameClock 1 (.inl rfl) ω h).trans (sameClock k (.inr rfl) ω h).symm
  refine ⟨common, ?_⟩
  have hE : ∑ ω, w ω * (τ ω:ℝ) ≤ E := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) mean
    intro ω _
    rcases (hw ω).eq_or_lt with h | h
    · simp [← h]
    · rw [common ω h]
  have hτ (ω : Ω) : τ ω ≤ T := Finset.min'_le _ T (mem_insert_self _ _)
  let toggle := fun (t : ℕ) (ω : Ω) =>
    (ω.1,fun i : Fin T => if i.val = t then !(ω.2 i) else ω.2 i)
  have toggle2 (t : ℕ) : Function.Involutive (toggle t) := by
    intro ω
    apply Prod.ext
    · rfl
    funext i
    by_cases h : i.val = t <;> simp [toggle, h]
  let flip := fun t => Function.Involutive.toPerm (toggle t) (toggle2 t)
  have law (t : ℕ) (_ : t < T) (ω : Ω) : w (flip t ω) = w ω := rfl
  have coin (t : ℕ) (ht : t < T) (ω : Ω) : bit t (flip t ω) = !(bit t ω) := by
    change bit t (toggle t ω) = _
    simp [bit,toggle,ht]
  have past (t : ℕ) (ht : t < T) (s : ℕ) (hst : s < t) (ω : Ω) :
      bit s (flip t ω) = bit s ω := by
    change bit s (toggle t ω) = _
    simp [bit,toggle,hst.trans ht,hst.ne]
  have before (t : ℕ) (ht : t < T) (s : ℕ) (hs' : s ≤ t) (ω : Ω) :
      history s (flip t ω) = history s ω := by
    unfold history
    apply congrArg List.ofFn
    funext i
    exact past t ht i.val (lt_of_lt_of_le i.isLt hs') ω
  have adapt (t : ℕ) (ht : t < T) (s : ℕ) (hs' : s ≤ t) (ω : Ω) :
      arm s (flip t ω) = arm s ω := by
    unfold arm
    rw [before t ht s hs' ω]
    rfl
  have live (s : ℕ) (slt : s < T) (f : ℕ → Bool) :
      s < first f ↔ ∀ r ≤ s, f r ≠ true := by
    constructor
    · intro lt r hrs pos
      have hh : r ∈ times f := mem_insert_of_mem (mem_filter.mpr
        ⟨mem_range.mpr (lt_of_le_of_lt hrs slt),pos⟩)
      exact (lt_of_le_of_lt hrs lt).not_ge (min'_le _ r hh)
    · intro before'
      change s+1 ≤ (times f).min' ⟨T, mem_insert_self _ _⟩
      apply Finset.le_min'
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact slt
      · exact lt_of_not_ge (fun h => before' r h (mem_filter.mp hr).2)
  have predict (t : ℕ) (ht : t < T) (s : ℕ) (hs' : s ≤ t) (ω : Ω) :
      s < τ (flip t ω) ↔ s < τ ω := by
    unfold τ τX
    rw [live s (lt_of_le_of_lt hs' ht), live s (lt_of_le_of_lt hs' ht)]
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hrs
    rw [before t ht r (hrs.trans hs') ω]
    rfl
  have zp : 0 < z := by dsimp [z]; positivity
  have zsmall : z ≤ 1 / 2 := by unfold z; linarith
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
        simp only [r, adapt t ht s hst.le ω, past t ht s hst ω, predict t ht s hst.le ω]
      have pair (ω : Ω) : r j t (flip t ω) + r j t ω = 2 := by
        simp only [r, adapt t ht t le_rfl ω, coin t ht ω,predict t ht t le_rfl ω]
        cases bit t ω <;> by_cases hj : arm t ω = j <;> by_cases on : t < τ ω <;> simp [hj,on] <;> ring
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
  refine ⟨fun j => norm j T le_rfl, ?_⟩
  -- Sum the log likelihoods over alternatives before averaging over tapes.
  let R := fun t ω => if t < τ ω then (if bit t ω then 1+z else 1-z) else 1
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
  let N := ∑ ω, w ω * (τ ω : ℝ)
  have nn : 0 ≤ N := sum_nonneg fun ω _ => mul_nonneg (hw ω) (Nat.cast_nonneg _)
  have flog (t : ℕ) (ht : t < T) :
      ∑ ω, w ω * log (R t ω) =
        ∑ ω, w ω * (if t < τ ω then log (1-z^2)/2 else 0) := by
    have pair (ω : Ω) :
        w (flip t ω) * log (R t (flip t ω)) + w ω * log (R t ω) =
        2 * (w ω * (if t < τ ω then log (1-z^2)/2 else 0)) := by
      rw [law t ht, show 1-z^2=(1-z)*(1+z) by ring, Real.log_mul p1.ne' p2.ne']
      simp only [R, coin t ht ω, predict t ht t le_rfl ω]
      cases bit t ω <;> by_cases on : t < τ ω <;> simp [on] <;> ring
    have a := sum_congr (s₁ := univ) rfl (fun ω _ => pair ω)
    rw [sum_add_distrib, ← mul_sum,
      Equiv.sum_comp (flip t) (fun ω => w ω * log (R t ω))] at a
    linarith
  let D := fun j => ∑ ω, w ω * log (L j T ω)
  have agg : ∑ j, D j = N * (log (1-z^2)/2) := by
    unfold D
    rw [sum_comm]
    simp only [← mul_sum, ltape]
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_congr rfl (fun t ht => flog t (mem_range.mp ht))).trans ?_
    unfold N
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro ω _
    rw [← mul_sum, mul_assoc]
    congr 1
    rw [← sum_filter, show (range T).filter (fun t => t < τ ω) = range (τ ω) by
        have hi := hτ ω; ext t; simp; omega, sum_const, card_range, nsmul_eq_mul]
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
  let bad := fun j ω => τ ω < T ∧ ε < 4*ε*(1 - ρ ω j)
  let score := fun j ω => if bad j ω then M else 0
  let B := fun j => ∑ ω, w ω * score j ω
  have test (j : Fin k) : D j + B j ≤ log 2 := by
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
    have b : (∑ ω, if bad j ω then w ω * L j T ω else 0) / (2*δ) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by rw [show (1:ℝ)/2*(2*δ) = δ by ring]; exact hacc j)
    unfold D B
    linarith
  -- At most one coordinate of the recommendation can carry mass ≥ 3/4.
  let ok := fun ω => if τ ω < T then (1:ℝ) else 0
  have count (ω : Ω) : ok ω * (((k:ℝ)-1) * M) ≤ ∑ j, score j ω := by
    by_cases cap : τ ω < T
    case neg =>
      simp only [ok,if_neg cap,zero_mul]
      exact sum_nonneg fun j _ => by unfold score; split <;> linarith
    simp only [ok,if_pos cap,one_mul]
    have low (j : Fin k) (h : ¬bad j ω) : 3/4 ≤ ρ ω j := by
      simp only [bad,cap,true_and] at h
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
  have enough : 11/12 ≤ ∑ ω, w ω * ok ω := by
    have markov (ω : Ω) : w ω * (T:ℝ) ≤ w ω * (τ ω:ℝ) + (w ω * ok ω) * T := by
      by_cases c : τ ω < T
      · simp only [ok,if_pos c,mul_one]
        exact le_add_of_nonneg_left (mul_nonneg (hw ω) (Nat.cast_nonneg _))
      · have eq := le_antisymm (hτ ω) (le_of_not_gt c)
        simp only [ok, if_neg c, mul_zero, zero_mul, add_zero, eq,le_refl]
    have ma := sum_le_sum (s := univ) (fun ω _ => markov ω)
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, hnorm] at ma
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<T by exact_mod_cast htime)
    linarith only [ma,hE,hcut]
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have count' : (11/12) * (((k:ℝ)-1)*M) ≤ ∑ j, B j := by
    have a := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (count ω) (hw ω))
    unfold B
    rw [sum_comm]
    apply (mul_le_mul_of_nonneg_right enough (mul_nonneg (by linarith) hm)).trans
    simp only [sum_mul, mul_assoc]
    simpa only [mul_sum, mul_assoc] using a
  have sumtest := sum_le_sum (s := univ) (fun j _ => test j)
  rw [sum_add_distrib, agg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sumtest
  -- Exact numerical constants.
  have info : (k:ℝ) * M ≤ 3 * N * (-log (1-z^2)/2) := by
    linarith only [sumtest, count', mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg (sub_nonneg.mpr hk') hm, hm]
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
  apply le_trans _ hE
  rw [div_le_iff₀ (by positivity)]
  change (k:ℝ)*M ≤ N * (128*ε^2)
  unfold z at tot
  linarith only [tot]

end AdaptiveFTRL.Foundations.Clock
