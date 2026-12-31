import AdaptiveFTRL.Missed

/-!
# Search bounds for large target errors

With deterministic rewards the relevant threshold depends on the number of actions.
With a random reward we keep the exact confidence term, including the factor k−1.
-/

namespace AdaptiveFTRL.Learning

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {k T D : ℕ} {d ε δ : ℝ}

/-- At most `r` arms have mass strictly greater than `1/(r+1)`. -/
lemma light_count (v : Fin k → ℝ) (hn : ∀ j, 0 ≤ v j)
    (hs : ∑ j, v j ≤ 1) (r : ℕ) :
    k ≤ (univ.filter fun j ↦ v j ≤ 1 / ((r:ℝ)+1)).card + r := by
  let L := univ.filter fun j ↦ v j ≤ 1/((r:ℝ)+1)
  let B := univ.filter fun j ↦ 1/((r:ℝ)+1) < v j
  have cover : univ ⊆ L ∪ B := fun j _ ↦ by
    simp [L, B,le_or_gt]
  have hb : B.card ≤ r := by
    by_contra! h
    have low : (r:ℝ)+1 ≤ B.card := by exact_mod_cast h
    have pos : 0 < (r:ℝ)+1 := by positivity
    have ne : B.Nonempty := card_pos.mp (by omega)
    have strict : (∑ _ ∈ B, 1/((r:ℝ)+1)) < 1 :=
      (sum_lt_sum_of_nonempty ne fun j hj ↦ (mem_filter.mp hj).2).trans_le
        ((sum_le_univ_sum_of_nonneg hn).trans hs)
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_lt_iff₀ pos,one_mul] at strict
    exact (not_lt.mpr low) strict
  have p := (card_le_card cover).trans ((card_union_le L B).trans (Nat.add_le_add_left hb _))
  simpa only [card_univ,Fintype.card_fin] using p

def threshold (k : ℕ) := 1 - 1 / (((k/2:ℕ):ℝ)+1)

lemma threshold_half (hk : 2 ≤ k) : 1/2 ≤ threshold k := by
  have hp : (1:ℝ) ≤ ((k / 2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ k / 2 by omega)
  have he : 1 / (((k/2:ℕ):ℝ)+1) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold threshold
  linarith

theorem Missed.search (h : Missed k T 1 d ε δ)
    (hd : 0 < d) (he : ε < threshold k * d) (hδ : δ ≤ 1/8) :
    (k:ℝ) * (1-δ) ≤ T + ((k/2:ℕ):ℝ) ∧ 3*(k:ℝ)/8 ≤ T := by
  obtain ⟨n,v,budget,nn,tot,risk⟩ := h
  let L := univ.filter fun j ↦ v j ≤ 1 / (((k/2:ℕ):ℝ)+1)
  have cnt : k ≤ L.card + k/2 := light_count v nn tot _
  let loss (j) := if ε < 1 * d * (1-v j) then ((1:ℝ)-1)^n j else 0
  have lp (j) : 0 ≤ loss j := by unfold loss; split <;> norm_num
  have one (j) (hj : j ∈ L) : 1 ≤ (n j:ℝ) + loss j := by
    by_cases hzero : n j = 0
    · have bad : ε < 1*d*(1-v j) := by
        have := mul_le_mul_of_nonneg_right (mem_filter.mp hj).2 hd.le
        unfold threshold at he
        linarith
      unfold loss
      rw [if_pos bad,hzero]
      simp
    · have enough : (1:ℝ) ≤ n j := by exact_mod_cast (show 1 ≤ n j by omega)
      linarith [lp j]
  have cost := (sum_le_sum one).trans (sum_le_univ_sum_of_nonneg
    (fun j ↦ add_nonneg (Nat.cast_nonneg _) (lp j)))
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← Nat.cast_sum] at cost
  have card : (k:ℝ) ≤ L.card + ((k/2:ℕ):ℝ) := by exact_mod_cast cnt
  have half : 2*((k/2:ℕ):ℝ) ≤ k := by exact_mod_cast (show 2*(k/2) ≤ k by omega)
  have top : (L.card:ℝ) ≤ T + k * δ := cost.trans (add_le_add (Nat.cast_le.mpr budget) risk)
  constructor <;> linarith only [card,half,top,mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg k)]


theorem Missed.search_rate (h : Missed k T 1 d ε δ)
    (hd : 0 < d) (he : d/16 ≤ ε) (he' : ε < threshold k * d) (hδ : δ ≤ 1/8)
    (hD : (D:ℝ) ≤ 2*k*d^2) : 3*D/(4096*ε^2) ≤ (T:ℝ) := by
  have ep : 0 < ε := by linarith
  have d2 : d^2 ≤ 256 * ε^2 := by
    nlinarith only [pow_le_pow_left₀ hd.le (show d ≤ 16*ε by linarith) 2]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hD,mul_le_mul_of_nonneg_left d2 (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right (h.search hd he' hδ).2 (sq_nonneg ε)]

theorem Missed.random (h : Missed k T (3/4) d ε δ)
    (hk : 2 ≤ k) (dd : 0 < d) (he : d/16 ≤ ε) (he' : ε ≤ d/3)
    (hd0 : 0 < δ) (hd1 : δ ≤ 1/8) (hD : (D:ℝ) ≤ 2*k*d^2) :
    let m := (k:ℝ)-1
    m/k * exp (-((T:ℝ)/m) * log 4) ≤ δ ∧
    m/log 4 * log (m/(k*δ)) ≤ T ∧
    D*log (1/(2*δ))/(1024*ε^2*log 4) ≤ m/log 4 * log (m/(k*δ)) := by
  obtain ⟨n,v,hn,hpos,hsum,hacc⟩ := h
  let m := (k:ℝ)-1
  let b := (T:ℝ)/m
  let L := log 4
  have kk : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have km : 0 < m := by unfold m; linarith
  have hk0 : 0 < (k:ℝ) := by linarith
  have b0 : 0 ≤ b := by unfold b; positivity
  have bm : b*m = T := div_mul_cancel₀ _ km.ne'
  have l0 : 0 < L := Real.log_pos (by norm_num)
  let bad := univ.filter (fun j => v j ≤ 1/2)
  have many : m ≤ (bad.card : ℝ) := by
    have cnt : k ≤ bad.card + 1 := by simpa [bad,one_add_one_eq_two] using light_count v hpos hsum 1
    have cp : (k:ℝ) ≤ bad.card + 1 := by exact_mod_cast cnt
    unfold m
    linarith
  let fail := fun j ↦ if ε < 3/4*d*(1 - v j) then ((1:ℝ)-3/4)^n j else 0
  have hf (j) : 0 ≤ fail j := by unfold fail; split <;> norm_num
  have one : m * exp (-b * L) ≤ ∑ j, fail j := by
    have tot : (∑ j ∈ bad, (n j : ℝ)) ≤ T := by
      exact_mod_cast (sum_le_univ_sum_of_nonneg (s := bad)
        (fun j => Nat.zero_le (n j))).trans hn
    have cnt : m ≤ ∑ j ∈ bad, ((1+b*L) - (n j : ℝ) * L) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul]
      have h₁ := mul_le_mul_of_nonneg_right many (show 0 ≤ 1+b*L by positivity)
      have h₂ := mul_le_mul_of_nonneg_right tot l0.le
      linarith only [h₁,h₂,congrArg (fun r : ℝ => r*L) bm]
    refine le_trans (mul_le_mul_of_nonneg_right cnt (Real.exp_pos _).le) ?_
    rw [sum_mul]
    apply le_trans _ (sum_le_univ_sum_of_nonneg (s := bad) hf)
    apply sum_le_sum
    intro j hj
    have light : v j ≤ 1/2 := (mem_filter.mp hj).2
    have lose : ε < (3/4:ℝ)*d*(1-v j) := by
      linarith only [he',dd,mul_le_mul_of_nonneg_left light dd.le]
    unfold fail
    rw [if_pos lose,show (1:ℝ)-3/4 = 1/4 by norm_num]
    have tangent := Real.add_one_le_exp (b*L - (n j : ℝ)*L)
    rw [show 1+b*L - (n j:ℝ)*L = (b*L - (n j:ℝ)*L)+1 by ring]
    refine (mul_le_mul_of_nonneg_right tangent (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,show b*L - (n j:ℝ)*L + -b*L = -((n j:ℝ)*L) by ring,
      Real.exp_neg,Real.exp_nat_mul,show exp L = 4 from Real.exp_log (by norm_num),one_div,inv_pow]
  have avg := one.trans hacc
  have frac : m / k * exp (-b*L) ≤ δ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hk0,mul_comm δ]
    exact avg
  refine ⟨frac,?_,?_⟩
  · have md : 0 < m / (k*δ) := by positivity
    have sm : m/(k*δ) ≤ exp (b*L) := by
      rw [div_le_iff₀ (by positivity),mul_comm]
      rwa [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at avg
    have p := log_le_log md sm
    rw [log_exp] at p
    calc
      _ ≤ m/L * (b*L) := mul_le_mul_of_nonneg_left p (by positivity)
      _ = b*m := by field_simp
      _ = T := bm
  have half : (k:ℝ)/2 ≤ m := by unfold m; linarith
  have lnum : log (1/(2*δ)) ≤ log (m/(k*δ)) :=
    log_le_log (by positivity) ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right half hd0.le]))
  have ep : 0 < ε := by linarith only [dd,he]
  have d2 : d^2 ≤ 256 * ε^2 := by
    nlinarith only [pow_le_pow_left₀ dd.le (show d ≤ 16 * ε by linarith only [he]) 2]
  have upper : (D:ℝ) ≤ 1024 * (ε^2 * m) := by
    linarith only [hD,mul_le_mul_of_nonneg_left d2 (Nat.cast_nonneg k),
                   mul_le_mul_of_nonneg_left half (sq_nonneg ε)]
  have lnonneg : 0 ≤ log (1/(2*δ)) :=
    Real.log_nonneg ((one_le_div (by positivity : 0 < 2*δ)).mpr (by linarith only [hd1]))
  calc
    _ ≤ 1024 * (ε^2*m) * log (m/(k*δ)) / (1024*ε^2*L) :=
      div_le_div_of_nonneg_right (mul_le_mul upper lnum lnonneg (by positivity)) (by positivity)
    _ = _ := by change _ = m / L * log (m/(k*δ)); field_simp

end
end AdaptiveFTRL.Learning
