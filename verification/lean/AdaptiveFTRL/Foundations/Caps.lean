import Mathlib

namespace AdaptiveFTRL.Foundations.Caps
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Finset Real

/- Theorem 18, upper bound. E is the excess budget,
   a the actual number of coordinates at each depth. S is any collection
   of active depths, each with at least two coordinates. The inputs hreg
   and hgap are the per-player regret inequalities on those depths and
   the regret-to-gap identity, respectively. Use G = I*L or G = I^2. -/
theorem part1 (H : ℕ) (E : Fin 2 → ℕ) (a V : Fin 2 → Fin H → ℕ)
    (S : Fin 2 → Finset (Fin H))
    (ha : ∀ i j, 1 ≤ a i j) (hV : ∀ i j, V i j ≤ a i j)
    (hS : ∀ i j, j ∈ S i → 2 ≤ a i j)
    (hc : ∀ i, ∑ j, a i j ≤ H + E i)
    (R : Fin 2 → ℝ) (G T ε gap : ℝ) (hG : 0 ≤ G) (hT : 0 < T) (hε : 0 < ε)
    (hreg : ∀ i, R i ≤ 48 * √G * ∑ j ∈ S i, √(V i j : ℝ))
    (hgap : √T * gap = ∑ i, R i)
    (hb : 96^2 * G * (∑ i, (E i : ℝ) * (min (E i) H : ℕ)) / ε^2 ≤ T) :
    gap ≤ ε := by
  let z (i : Fin 2) := ∑ j ∈ S i, √(V i j : ℝ)
  let K (i : Fin 2) := (E i : ℝ) * (min (E i) H : ℕ)
  have one (i : Fin 2) : z i ^ 2 ≤ 2*K i := by
    have hsingle : (∑ j ∈ S i, (a i j - 1)) ≤ E i := by
      apply le_trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
      rw [sum_tsub_distrib univ (fun j _ => ha i j),sum_const,card_univ,
          Fintype.card_fin,smul_eq_mul,mul_one]
      have := hc i
      omega
    have hsize : (S i).card ≤ min (E i) H := by
      refine le_min ?_ (by simpa using card_le_univ (S i))
      have aux : ∑ _j ∈ S i, (1:ℕ) ≤ ∑ j ∈ S i, (a i j - 1) := by
        apply sum_le_sum
        intro j hj
        have := hS i j hj
        omega
      simpa using aux.trans hsingle
    have htotal : (∑ j ∈ S i, V i j) ≤ 2 * E i := by
      apply le_trans _ (Nat.mul_le_mul_left 2 hsingle)
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have := hS i j hj
      have := hV i j
      omega
    have cs := sum_mul_sq_le_sq_mul_sq (S i) (fun _ => (1:ℝ)) (fun j => √(V i j : ℝ))
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_sqrt (Nat.cast_nonneg _)] at cs
    refine le_trans cs ?_
    have hsize' : ((S i).card : ℝ) ≤ (min (E i) H : ℕ) := by exact_mod_cast hsize
    have htotal' : (∑ j ∈ S i, (V i j : ℝ)) ≤ 2 * E i := by exact_mod_cast htotal
    refine (mul_le_mul hsize' htotal' (by positivity) (by positivity)).trans_eq ?_
    unfold K
    ring
  have two : (z 0 + z 1)^2 ≤ 4 * (K 0 + K 1) := by
    nlinarith only [one 0,one 1,sq_nonneg (z 0 - z 1)]
  have sumR : √T * gap ≤ 48*√G * (z 0 + z 1) := by
    rw [hgap,Fin.sum_univ_two,mul_add]
    exact add_le_add (hreg 0) (hreg 1)
  have hb' : 96^2 * G * (K 0 + K 1) ≤ T * ε^2 := by
    rw [Fin.sum_univ_two] at hb
    exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp hb
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hT)
  refine sumR.trans ?_
  have zn (i : Fin 2) : 0 ≤ z i := by unfold z; positivity
  apply (sq_le_sq₀ (by have := zn 0; have := zn 1; positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hG,mul_pow,Real.sq_sqrt hT.le]
  linarith only [hb',mul_le_mul_of_nonneg_left two hG]

/- Theorem 18, the budget reduction from the one-menu Bernoulli lower
   bound at accuracy ε ≤ d/16. The hypothesis htest isolates the
   statistical test on k arms. d and k are defined in the statement. -/
theorem part2 (H X Y : ℕ) (ε δ N : ℝ) (hH : 0 < H) (hE : 0 < max X Y)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ ≤ 1/8) :
    let E := max X Y
    let d := min E H
    let k := E/d + 1
    let D := X * min X H + Y * min Y H
    d*(k-1) ≤ E ∧ 2 ≤ k ∧ D ≤ 2*k*d^2 ∧
    (ε ≤ (d : ℝ)/16 →
       (((k:ℝ)-1)*d^2 / (128*ε^2) * log (1/(4*δ)) ≤ N) →
       (D:ℝ) / (512*ε^2) * log (1/(4*δ)) ≤ N) := by
  intro E d k D
  have hd : 0 < d := lt_min hE hH
  have hdk : d ≤ E := min_le_left _ _
  have aux : 1 ≤ E/d := Nat.div_pos hdk hd
  have hk : 2 ≤ k := by unfold k; omega
  have cap : D ≤ 2*E*d := by
    have hx : X ≤ E := le_max_left _ _
    have hy : Y ≤ E := le_max_right _ _
    rw [two_mul,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hx (min_le_min_right _ hx))
      (Nat.mul_le_mul hy (min_le_min_right _ hy))
  have floor : E < k * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have bound : D ≤ 2*k*d^2 := by
    refine cap.trans ?_
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right d (by simpa [mul_assoc] using Nat.mul_le_mul_left 2 floor.le)
  refine ⟨by simpa [k] using Nat.mul_div_le E d,hk,bound,?_⟩
  intro _ htest
  have ht : 1 ≤ 1/(4*δ) := (one_le_div (by positivity : 0 < 4*δ)).mpr (by linarith)
  refine le_trans ?_ htest
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg ht)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hd' : (D : ℝ) ≤ 2*(k:ℝ)*(d:ℝ)^2 := by exact_mod_cast bound
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith only [mul_le_mul_of_nonneg_right hd' (sq_nonneg ε),
    mul_le_mul_of_nonneg_right hk' (show 0 ≤ (d:ℝ)^2 * ε^2 by positivity)]

/- Theorem 18, deterministic lower bound at intermediate accuracies.
   Ω contains all random choices of the learner, including the draws of
   its training actions. For each fixed seed, the action in episode t may
   depend on all earlier binary observations. The deployed distribution
   out uses the first N observations. rec i j gives the reward sequence
   when j alone pays one. The proof derives the common all-zero record by
   induction and counts successful recommendations without a testing
   lemma. The relation between D and the chosen k,d is proved above. -/
theorem part3 {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (k d D N : ℕ) (hk : 2 ≤ k) (hd : 0 < d) (hD : D ≤ 2*k*d^2)
    (ε δ : ℝ) (he : (d:ℝ)/16 ≤ ε) (hδ : δ ≤ 1/8)
    (he' : ε < (1 - 1 / (((k/2 : ℕ) : ℝ) + 1)) * d)
    (act : Ω → ℕ → (ℕ → Bool) → Fin k)
    (out : Ω → (ℕ → Bool) → Fin k → ℝ)
    (tr : Ω → Fin k → ℕ → Bool)
    (hact : ∀ i t r s, (∀ a < t, r a = s a) → act i t r = act i t s)
    (hout : ∀ i r s, (∀ a < N, r a = s a) → out i r = out i s)
    (hpos : ∀ i r j, 0 ≤ out i r j)
    (hsum : ∀ i r, ∑ j, out i r j = 1)
    (hgame : ∀ i j t, t < N → (tr i j t = true ↔ act i t (tr i j) = j))
    (hacc : ∀ j, 1-δ ≤ ∑ i, w i *
      (if d * (1 - out i (tr i j) j) ≤ ε then 1 else 0)) :
    3 * (k:ℝ) / 8 ≤ N ∧ 3 * (D:ℝ) / (4096 * ε^2) ≤ N := by
  let z : ℕ → Bool := fun _ => false
  let tried (i : Ω) := (range N).image (fun t => act i t z)
  let good (i : Ω) (j : Fin k) := d * (1 - out i (tr i j) j) ≤ ε
  let m := k / 2
  let heavy (i : Ω) := univ.filter (fun j => 1 / ((m:ℝ)+1) < out i z j)
  have shadow (i : Ω) (j : Fin k) (hj : j ∉ tried i) :
      ∀ a < N, tr i j a = z a := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro ha
      have neq : act i a z ≠ j := fun heq =>
        hj (mem_image.mpr ⟨a,mem_range.mpr ha,heq⟩)
      have hh := hact i a (tr i j) z (fun t ht => ih t ht (ht.trans ha))
      have ht : tr i j a ≠ true := fun ht => neq (hh.symm.trans ((hgame i j a ha).mp ht))
      simpa [z] using ht
  have large (i : Ω) : (heavy i).card ≤ m := by
    by_contra! h
    have ne := card_pos.mp (Nat.zero_lt_of_lt h)
    have one : 1 ≤ ∑ _j ∈ heavy i, 1 / ((m:ℝ)+1) := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      apply (one_le_div (by positivity : 0 < (m:ℝ)+1)).mpr
      exact_mod_cast (show m+1 ≤ (heavy i).card from h)
    have lt : (∑ _j ∈ heavy i, 1 / ((m:ℝ)+1)) < ∑ j ∈ heavy i, out i z j :=
      sum_lt_sum_of_nonempty ne (fun j hj => (mem_filter.mp hj).2)
    have le : ∑ j ∈ heavy i, out i z j ≤ 1 :=
      (sum_le_univ_sum_of_nonneg (hpos i z)).trans_eq (hsum i z)
    exact (one.trans_lt lt).not_ge le
  have coeff (i : Ω) : (∑ j, if good i j then (1:ℝ) else 0) ≤ (N:ℝ) + m := by
    rw [sum_boole]
    have sub : univ.filter (good i) ⊆ tried i ∪ heavy i := by
      intro j hj
      have hg := (mem_filter.mp hj).2
      by_cases hjt : j ∈ tried i
      · exact mem_union_left _ hjt
      apply mem_union_right
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      unfold good at hg
      rw [hout i _ _ (shadow i j hjt)] at hg
      have dd : 0 < (d:ℝ) := by exact_mod_cast hd
      unfold m
      apply lt_of_mul_lt_mul_left _ dd.le
      linarith only [hg,he']
    have triedN : (tried i).card ≤ N := card_image_le.trans_eq (card_range N)
    have all := (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add triedN (large i)))
    exact_mod_cast all
  have both : (k:ℝ) * (1 - δ) ≤ (N:ℝ) + m := by
    calc
      _ = ∑ _j : Fin k, (1 - δ) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ ∑ j, ∑ i, w i * (if good i j then (1:ℝ) else 0) := sum_le_sum (fun j _ => hacc j)
      _ = ∑ i, w i * ∑ j, (if good i j then (1:ℝ) else 0) := by
          rw [sum_comm]
          simp_rw [mul_sum]
      _ ≤ ∑ i, w i * ((N:ℝ) + m) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (coeff i) (hw i)
      _ = _ := by rw [← sum_mul,hs,one_mul]
  have mm : 2*(m:ℝ) ≤ k := by exact_mod_cast Nat.mul_div_le k 2
  have kk : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have need : 3 * (k:ℝ) / 8 ≤ N := by
    linarith only [both,mm,mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg k)]
  refine ⟨need,le_trans ?_ need⟩
  have dd : 0 < (d:ℝ) := by exact_mod_cast hd
  have ep : 0 < ε := by linarith only [dd,he]
  have d2 : (d:ℝ)^2 ≤ 256 * ε^2 := by
    nlinarith only [pow_le_pow_left₀ dd.le (show (d:ℝ) ≤ 16 * ε by linarith only [he]) 2]
  have dd' : (D:ℝ) ≤ 2 * (k:ℝ) * (d:ℝ)^2 := by exact_mod_cast hD
  apply (div_le_iff₀ (by positivity : 0 < 4096 * ε^2)).mpr
  linarith only [dd',mul_le_mul_of_nonneg_left d2 (Nat.cast_nonneg k)]

/- Appendix D, confidence refinement for d/16 ≤ ε ≤ d/3.
   n i j and out i j are respectively the number of times arm j is
   tested and its deployed mass on the all-zero record for seed i.
   The hypothesis hzero is the conditional probability of an all-zero
   trace, expressed as a lower bound on failure when the recommendation
   is inaccurate. The exponential bound is derived below by a supporting
   line, including the averaging over seeds. -/
theorem result {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (k d D N : ℕ) (hk : 2 ≤ k) (hd : 0 < d) (hD : D ≤ 2*k*d^2)
    (ε δ : ℝ) (he : (d:ℝ)/16 ≤ ε) (he' : ε ≤ (d:ℝ)/3) (hd0 : 0 < δ) (hd1 : δ ≤ 1/8)
    (n : Ω → Fin k → ℕ) (out fail : Ω → Fin k → ℝ)
    (hn : ∀ i, ∑ j, n i j ≤ N)
    (hpos : ∀ i j, 0 ≤ out i j) (hsum : ∀ i, ∑ j, out i j = 1)
    (hf : ∀ i j, 0 ≤ fail i j)
    (hzero : ∀ i j, ε < (3/4:ℝ)*d*(1-out i j) →
       (1/(4:ℝ))^(n i j) ≤ fail i j)
    (hacc : ∀ j, ∑ i, w i * fail i j ≤ δ) :
    ((k:ℝ)-1) / k * exp (-((N:ℝ) / (k-1:ℝ)) * log 4) ≤ δ ∧
    (D:ℝ) * log (1/(2*δ)) / (1024 * ε^2 * log 4) ≤ N := by
  let m := (k:ℝ)-1
  let b := (N:ℝ)/m
  let L := log 4
  have kk : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have km : 0 < m := by unfold m; linarith
  have hk0 : 0 < (k:ℝ) := by linarith
  have b0 : 0 ≤ b := by unfold b; positivity
  have bm : b*m = N := div_mul_cancel₀ _ km.ne'
  have l0 : 0 < L := Real.log_pos (by norm_num)
  have dd : 0 < (d:ℝ) := by exact_mod_cast hd
  let bad (i : Ω) := univ.filter (fun j => out i j ≤ 1/2)
  have many (i : Ω) : m ≤ ((bad i).card : ℝ) := by
    let heavy := univ.filter (fun j => 1/2 < out i j)
    have hcard : heavy.card ≤ 1 := by
      by_contra! h
      have ne : heavy.Nonempty := card_pos.mp (by omega)
      have hh : (∑ _j ∈ heavy, (1:ℝ)/2) < ∑ j ∈ heavy, out i j :=
        sum_lt_sum_of_nonempty ne (fun j hj => (mem_filter.mp hj).2)
      have ht : ∑ j ∈ heavy, out i j ≤ 1 :=
        (sum_le_univ_sum_of_nonneg (hpos i)).trans_eq (hsum i)
      rw [sum_const,nsmul_eq_mul] at hh
      have h₂ : (2:ℝ) ≤ heavy.card := by exact_mod_cast h
      linarith
    have hu : univ ⊆ bad i ∪ heavy := by
      intro j _
      rcases le_or_gt (out i j) (1/2) with hj | hj
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
    have kt := (card_le_card hu).trans (card_union_le _ _)
    rw [card_univ,Fintype.card_fin] at kt
    have kt' : (k:ℝ) ≤ (bad i).card + (1:ℝ) := by
      exact_mod_cast kt.trans (Nat.add_le_add_left hcard _)
    unfold m
    linarith
  have one (i : Ω) : m * exp (-b * L) ≤ ∑ j, fail i j := by
    have tot : (∑ j ∈ bad i, (n i j : ℝ)) ≤ N := by
      exact_mod_cast (sum_le_univ_sum_of_nonneg (s := bad i)
        (fun j => Nat.zero_le (n i j))).trans (hn i)
    have cnt : m ≤ ∑ j ∈ bad i, ((1+b*L) - (n i j : ℝ) * L) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul]
      have h₁ := mul_le_mul_of_nonneg_right (many i) (show 0 ≤ 1+b*L by positivity)
      have h₂ := mul_le_mul_of_nonneg_right tot l0.le
      linarith only [h₁,h₂,congrArg (fun r : ℝ => r*L) bm]
    refine le_trans (mul_le_mul_of_nonneg_right cnt (Real.exp_pos _).le) ?_
    rw [sum_mul]
    apply le_trans _ (sum_le_univ_sum_of_nonneg (s := bad i) (hf i))
    apply sum_le_sum
    intro j hj
    have light : out i j ≤ 1/2 := (mem_filter.mp hj).2
    have lose : ε < (3/4:ℝ)*d*(1-out i j) := by
      linarith only [he',dd,mul_le_mul_of_nonneg_left light dd.le]
    refine le_trans ?_ (hzero i j lose)
    have tangent := Real.add_one_le_exp (b*L - (n i j : ℝ)*L)
    rw [show 1+b*L - (n i j:ℝ)*L = (b*L - (n i j:ℝ)*L)+1 by ring]
    refine (mul_le_mul_of_nonneg_right tangent (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,show b*L - (n i j:ℝ)*L + -b*L = -((n i j:ℝ)*L) by ring,
      Real.exp_neg,Real.exp_nat_mul,show exp L = 4 from Real.exp_log (by norm_num),one_div,inv_pow]
  have avg : m * exp (-b*L) ≤ (k:ℝ)*δ := by
    calc
      _ = ∑ i, w i * (m * exp (-b*L)) := by rw [← sum_mul,hs,one_mul]
      _ ≤ ∑ i, w i * ∑ j, fail i j := sum_le_sum
            fun i _ => mul_le_mul_of_nonneg_left (one i) (hw i)
      _ = ∑ j, ∑ i, w i * fail i j := by simp_rw [mul_sum]; rw [sum_comm]
      _ ≤ ∑ _j : Fin k, δ := sum_le_sum fun j _ => hacc j
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have frac : m / k * exp (-b*L) ≤ δ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hk0,mul_comm δ]
    exact avg
  refine ⟨frac,?_⟩
  have half : (k:ℝ)/2 ≤ m := by unfold m; linarith
  have small : exp (-b*L) ≤ 2*δ := by
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hk0).mpr
      (show (1/2:ℝ)*k ≤ m by linarith)) (exp_pos (-b*L)).le
    linarith only [h,frac]
  have lnum : log (1/(2*δ)) ≤ b*L := by
    rw [one_div,Real.log_inv]
    have hlog := Real.log_le_log (exp_pos _) small
    rw [Real.log_exp] at hlog
    linarith only [hlog]
  have ep : 0 < ε := by linarith only [dd,he]
  have d2 : (d:ℝ)^2 ≤ 256 * ε^2 := by
    nlinarith only [pow_le_pow_left₀ dd.le (show (d:ℝ) ≤ 16 * ε by linarith only [he]) 2]
  have dd' : (D:ℝ) ≤ 2 * (k:ℝ) * (d:ℝ)^2 := by exact_mod_cast hD
  have upper : (D:ℝ) ≤ 1024 * (ε^2 * m) := by
    linarith only [dd',mul_le_mul_of_nonneg_left d2 (Nat.cast_nonneg k),
                   mul_le_mul_of_nonneg_left half (sq_nonneg ε)]
  have lnonneg : 0 ≤ log (1/(2*δ)) :=
    Real.log_nonneg ((one_le_div (by positivity : 0 < 2*δ)).mpr (by linarith only [hd1]))
  apply (div_le_iff₀ (by positivity : 0 < 1024 * ε^2 * L)).mpr
  calc
    _ ≤ 1024 * (ε^2 * m) * (b * L) :=
          mul_le_mul upper lnum lnonneg (by positivity)
    _ = b*m*(1024*ε^2*L) := by ring
    _ = _ := by rw [bm]

end AdaptiveFTRL.Foundations.Caps
