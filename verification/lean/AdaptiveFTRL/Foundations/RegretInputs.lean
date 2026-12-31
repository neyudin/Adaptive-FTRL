import Mathlib

namespace AdaptiveFTRL.Foundations.RegretInputs
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset Real
/- From the per-coordinate conditional loss identity in Appendix B.1 to
   the finite conditional-mean hypothesis used by Regret.lean. K is the
   active number of stages. Each play visits one coordinate at each stage.
   The case K=0 uses Lean's convention 0/0=0, hence x=p=1. -/
open scoped Classical in
theorem part1 {Ω S E : Type*} [Fintype Ω] [Fintype S] [Fintype E]
    (w : Ω → ℝ) (K T : ℕ) (hist : ℕ → Ω → S)
    (pick : Fin K → ℕ → Ω → E) (Z : Fin K → ℕ → Ω → ℝ)
    (q ℓ : Fin K → E → ℕ → Ω → ℝ)
    (hrecord : ∀ t < T, ∀ ω η, hist t ω = hist t η →
       ∀ r < t, hist r ω = hist r η ∧ ∀ d, Z d r ω = Z d r η)
    (hpred : ∀ t < T, ∀ ω η, hist t ω = hist t η →
       ∀ d e, q d e t ω = q d e t η ∧ ℓ d e t ω = ℓ d e t η)
    (hz : ∀ t < T, ∀ d ω, Z d t ω ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ t < T, ∀ d ω, (∑ e, q d e t ω * ℓ d e t ω) ∈ Set.Icc (0:ℝ) 1)
    (hcell : ∀ d e t, t < T → ∀ σ,
      ∑ ω with hist t ω = σ, w ω * (if pick d t ω = e then Z d t ω else 0) =
        ∑ ω with hist t ω = σ, w ω * (q d e t ω * ℓ d e t ω)) :
    let x := fun t ω => 1 - (∑ d, Z d t ω)/(K:ℝ)
    let p := fun t ω => 1 - (∑ d, ∑ e, q d e t ω * ℓ d e t ω)/(K:ℝ)
    (∀ t < T, ∀ ω, x t ω ∈ Set.Icc (0:ℝ) 1 ∧ p t ω ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ t < T, ∀ f : Ω → ℝ,
      (∀ ω η, p t ω = p t η → (∀ r < t, x r ω = x r η ∧ p r ω = p r η) → f ω = f η) →
      ∑ ω, w ω * (f ω * (x t ω - p t ω)) = 0 := by
  classical
  intro x p
  have complement (z : Fin K → ℝ) (hz : ∀ d, z d ∈ Set.Icc (0:ℝ) 1) :
      1 - (∑ d, z d)/(K:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    have low : 0 ≤ ∑ d, z d := sum_nonneg (fun d _ => (hz d).1)
    have high : ∑ d, z d ≤ (K:ℝ) := by
      simpa using sum_le_sum (s := univ) (fun d _ => (hz d).2)
    have hin : (∑ d, z d)/(K:ℝ) ≤ 1 := by
      by_cases h : K = 0
      · simp [h]
      · exact (div_le_one (by positivity)).mpr high
    exact ⟨sub_nonneg.mpr hin, sub_le_self _ (div_nonneg low (by positivity))⟩
  refine ⟨fun t ht ω => ⟨complement _ (fun d => hz t ht d ω),
    complement _ (fun d => hl t ht d ω)⟩,?_⟩
  intro t ht f hf
  have pred (s : ℕ) (hs : s < T) (ω η : Ω) (h : hist s ω = hist s η) : p s ω = p s η := by
    have a : ∀ d, ∑ e, q d e s ω * ℓ d e s ω = ∑ e, q d e s η * ℓ d e s η := by
      intro d
      apply sum_congr rfl
      intro e _
      rw [(hpred s hs ω η h d e).1, (hpred s hs ω η h d e).2]
    simp only [p, a]
  have meas (ω η : Ω) (h : hist t ω = hist t η) : f ω = f η := by
    apply hf _ _ (pred t ht ω η h)
    intro r hr
    obtain ⟨old, ze⟩ := hrecord t ht ω η h r hr
    exact ⟨by simp only [x, ze], pred r (hr.trans ht) ω η old⟩
  have eq (d : Fin K) (σ : S) :
      (∑ ω with hist t ω = σ, w ω * Z d t ω) =
      ∑ ω with hist t ω = σ, w ω * (∑ e, q d e t ω * ℓ d e t ω) := by
    calc
      _ = ∑ ω with hist t ω = σ, ∑ e, w ω * (if pick d t ω = e then Z d t ω else 0) := by simp
      _ = _ := by
        rw [sum_comm]
        simp_rw [hcell d _ t ht, mul_sum]
        rw [sum_comm]
  rw [← sum_fiberwise univ (hist t)]
  apply sum_eq_zero
  intro σ _
  by_cases occ : ∃ η, hist t η = σ
  · obtain ⟨η,rfl⟩ := occ
    calc
      _ = f η / K * ∑ d, ((∑ ω with hist t ω = hist t η, w ω *
           (∑ e, q d e t ω * ℓ d e t ω)) - ∑ ω with hist t ω = hist t η, w ω * Z d t ω) := by
        simp_rw [← sum_sub_distrib]
        rw [sum_comm (s := univ),mul_sum]
        apply sum_congr rfl
        intro ω hω
        rw [meas ω η (mem_filter.mp hω).2]
        unfold x p
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
        ring
      _ = 0 := by simp [eq]
  · apply sum_eq_zero
    exact fun ω hω => (occ ⟨ω,(mem_filter.mp hω).2⟩).elim

/- Final prefix of the simultaneous concentration event in the concentration proof.
   The first conclusion normalizes the count by the virtual count M.
   The second replaces the last pre-episode numerator by the final one.
   P is the sum of the reach probabilities and err the cumulative
   estimation error of one coordinate. -/
theorem part2 {E : Type*} [DecidableEq E] (T : ℕ) (hT : 0 < T)
    (I κ M : ℝ) (hI : 0 < I) (hk : 0 ≤ κ) (hm : 0 < M)
    (seq : ℕ → E) (p : ℕ → ℝ) (hp : ∀ t < T, p t ∈ Set.Icc (0:ℝ) 1)
    (n err : ℕ → ℝ)
    (ev : ∀ s < T,
      let b := 4*I + κ / √((1 + (((range s).image seq).card:ℝ)) / T)
      n (s+1) ≤ 2*M + 2 * ∑ t ∈ range (s+1), p t ∧
        err (s+1) ≤ 7*I / b * (M + ∑ t ∈ range (s+1), p t)) :
    let V := ((range T).image seq).card
    n T / M ≤ 2+2*(T:ℝ)/M ∧ err T ≤
      7*I / (4*I+κ/√((1+(V:ℝ))/T)) * (M + ∑ t ∈ range T, p t) := by
  intro V
  have Ppos : 0 ≤ ∑ t ∈ range T, p t :=
    sum_nonneg (fun t ht => (hp t (mem_range.mp ht)).1)
  have Pcap : ∑ t ∈ range T, p t ≤ T := by
    simpa using sum_le_sum (s := range T) (fun t ht => (hp t (mem_range.mp ht)).2)
  have h := ev (T-1) (by omega)
  rw [show T-1+1=T by omega] at h
  constructor
  · rw [div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
    linarith [h.1]
  · have hc : ((range (T-1)).image seq).card ≤ V :=
      card_le_card (image_mono seq (range_mono (Nat.sub_le _ _)))
    apply h.2.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply add_le_add (le_refl _)
    apply div_le_div_of_nonneg_left hk (by positivity)
    gcongr

/- The cap on κ in the concentration proof, including both tunings. -/
theorem result (I L : ℝ) (hL : 1 ≤ L) (hI : L ≤ I) :
    1 ≤ √(I/L) ∧ √(I/L) ≤ I := by
  have lp : 0 < L := by linarith
  have ip : 0 < I := by linarith
  constructor
  · apply (le_sqrt (by norm_num) (by positivity)).mpr
    rw [one_pow,le_div_iff₀ lp,one_mul]
    exact hI
  · apply sqrt_le_iff.mpr
    refine ⟨ip.le, (div_le_iff₀ lp).mpr ?_⟩
    exact le_trans (show I ≤ I^2 by nlinarith) (le_mul_of_one_le_right (sq_nonneg I) hL)

end AdaptiveFTRL.Foundations.RegretInputs
