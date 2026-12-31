import AdaptiveFTRL.SparseCut
import AdaptiveFTRL.Search
import AdaptiveFTRL.PrivateBounds
import AdaptiveFTRL.Explicit
import AdaptiveFTRL.Foundations.ScoreCuts

/-!
# Total action budgets

The lower bound uses one game template for all three error ranges. The same allowed
profiles enter the private-information upper bound and the full-record lower bound.
-/

namespace AdaptiveFTRL.Learning

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {H T : ℕ} {pool : Bool} {ε δ C : ℝ} {E : Bool → ℕ}

def caps (E : Bool → ℕ) (w : DepthProfile H) : Prop := ∀ i, ∑ j, w i j ≤ H + E i

def excessMax (E : Bool → ℕ) := max (E false) (E true)
def window (H : ℕ) (E : Bool → ℕ) := min H (excessMax E)
def arms (H : ℕ) (E : Bool → ℕ) := excessMax E / window H E + 1
def capacity (H : ℕ) (E : Bool → ℕ) := ∑ i, E i * min (E i) H

lemma capacity_eq (H : ℕ) (E : Bool → ℕ) : (capacity H E : ℝ) = capScore H E := by
  simp [capacity, capScore, add_comm]

lemma capacity_le (hh : 0 < H) (hp : 0 < excessMax E) :
    capacity H E ≤ 2 * excessMax E * window H E ∧
    2 * excessMax E * window H E ≤ 2 * arms H E * window H E ^ 2 := by
  let m := excessMax E
  let d := window H E
  have hd : 0 < d := lt_min hh hp
  have p (i : Bool) : E i * min (E i) H ≤ m * d := by
    have h : E i ≤ m := by cases i; exact le_max_left _ _; exact le_max_right _ _
    exact Nat.mul_le_mul h (by unfold d window; omega)
  constructor
  · rw [capacity,Fintype.sum_bool,two_mul,add_mul]
    exact Nat.add_le_add (p true) (p false)
  · have f : m ≤ arms H E * d := by
      change m ≤ (m / d + 1) * d
      rw [add_mul,one_mul]
      exact (Nat.lt_div_mul_add hd).le
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul_left 2 f).trans_eq (mul_assoc _ _ _).symm)

def CapLower (k : ℕ) (d D ε δ : ℝ) (T : ℕ) :=
  2 ≤ k ∧ (1/2:ℝ) ≤ threshold k ∧
  (ε ≤ d/16 → D/(512*ε^2)*log (1/(4*δ)) ≤ T) ∧
  (ε < threshold k*d → 3*(k:ℝ)/8 ≤ T ∧ (d/16 ≤ ε → 3*D/(4096*ε^2) ≤ T)) ∧
  (d/16 ≤ ε → ε ≤ d/3 →
    let m := (k:ℝ)-1
    m/k * exp (-((T:ℝ)/m) * log 4) ≤ δ ∧
    m/log 4 * log (m/(k*δ)) ≤ T ∧
    D*log (1/(2*δ))/(1024*ε^2*log 4) ≤ m/log 4 * log (m/(k*δ)))

theorem FullOK.total_lower (ok : FullOK H false pool (caps E) ε δ T)
    (hh : 0 < H) (hp : 0 < excessMax E) (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    CapLower (arms H E) (window H E) (capScore H E) ε δ T := by
  obtain ⟨a,i,h,root,mono,allow,one,hH,two,_,len,width,_,small⟩ :=
    Foundations.ScoreCuts.result H hh E hp
  have aux (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1) :
      Missed (arms H E) T b (window H E) ε δ := by
    have r := ok.sparse_cut a root mono allow i h one hH (by simp) two hb hb'
    rw [len,width] at r
    exact r
  have hk : 2 ≤ arms H E := two.trans_eq width
  have hw : 0 < (window H E : ℝ) := by
    exact_mod_cast (show 0 < window H E from lt_min hh hp)
  have bound : (capacity H E:ℝ) ≤ 2*(arms H E:ℝ)*(window H E:ℝ)^2 := by
    exact_mod_cast (capacity_le hh hp).1.trans (capacity_le hh hp).2
  rw [← capacity_eq]
  refine ⟨hk, threshold_half hk, ?_, ?_, ?_⟩
  · intro low
    obtain ⟨le,ineq⟩ := small ε δ he low hd hd'
    exact ineq.trans (ok.cut he hd hd' a root mono allow i h one hH (by simp) two le)
  · intro le
    have p := aux 1 one_pos le_rfl
    exact ⟨(p.search hw le hd').2, fun low ↦ p.search_rate hw low le hd' bound⟩
  · intro low le
    exact (aux (3/4) (by norm_num) (by norm_num)).random hk hw low le hd hd' bound


theorem total_minimax (E : Bool → ℕ) (pool : Bool) (hh : 0 < H)
    (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    let n := minimax H false pool (caps E) ε δ
    let B := max 1 (capScore H E / ε^2)
    let L := Budget.factor H B δ
    IsLeast (budgets H false pool (caps E) ε δ) n ∧
    (excessMax E = 0 → n = 0) ∧
    n ≤ Budget.coarse H B δ ∧ (Budget.coarse H B δ:ℝ) ≤ 2^41 * B * L^6 ∧
    (0 < excessMax E → CapLower (arms H E) (window H E) (capScore H E) ε δ n) := by
  intro n B L
  have hd1 : δ < 1 := by linarith
  have good : Budget.Valid H B δ := ⟨hh, le_max_left _ _, hd, hd1.le⟩
  have rule : PrivateOK H false pool (caps E) ε δ (Budget.coarse H B δ) := by
    apply total_upper hh good.coarse_range.1 he hd hd1 (E := E) (fun _ h ↦ h) (Or.inl ?_)
    refine le_trans ?_ (good.coarse_suffices hd1)
    have hl : 1 ≤ L^2 := one_le_pow₀ (by linarith only [show 5 ≤ L from good.large])
    have pos := good.bp
    rw [mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (by
      change _ ≤ 24 * _ * L^2
      linarith only [mul_le_mul_of_nonneg_left hl
        (sq_nonneg (gamma (confidence H (Budget.coarse H B δ) δ))),sq_nonneg
          (gamma (confidence H (Budget.coarse H B δ) δ))]) pos.le
  obtain ⟨least,up⟩ := rule.least
  have ok : PrivateOK H false pool (caps E) ε δ n := least.1
  refine ⟨least, ?_, up, good.coarse_range.2.2, fun hp ↦
    FullOK.total_lower (E := E) (pool := pool) (PrivateOK.full hh ok) hh hp he hd hd'⟩
  intro zero
  apply PrivateOK.zero
  apply free hh he hd hd1 (Or.inr ?_)
  intro w hw i
  have z : E i = 0 := by unfold excessMax at zero; cases i <;> omega
  simpa [z] using hw i

/-- Explicit episode counts with the two confidence schedules, on the same unknown trees. -/
theorem unknown_tree_budgets (pool : Bool) (hh : 0 < H) (he : 0 < ε) (he' : ε ≤ H)
    (hd : 0 < δ) (hd' : δ < 1) (C : ℝ) :
    let B := max 1 (H * C / ε^2)
    let L := Budget.factor H B δ
    let A := fun w : DepthProfile H ↦ total w ≤ C
    PrivateOK H false pool A ε δ (Budget.standard H B δ) ∧
    (Budget.standard H B δ:ℝ) ≤ 2^41*B*L^2 ∧
    PrivateOK H false pool A ε δ (Budget.linear H B δ) ∧
    (Budget.linear H B δ:ℝ) ≤ 2^41*B*(L*(Budget.second H B δ)^2) := by
  intro B L A
  have a : Budget.Valid H B δ := ⟨hh, le_max_left _ _, hd, hd'.le⟩
  have h : H*C/ε^2 ≤ B := le_max_right _ _
  exact ⟨hc_upper hh a.standard_range.1 he he' hd hd' (fun _ hw ↦ hw)
    (a.standard_suffices hd' h), a.standard_range.2.2,
    confidence_upper hh a.linear_range.1 he he' hd hd' (fun _ hw ↦ hw)
    (a.linear_suffices hd' h), a.linear_range.2.2⟩

end
end AdaptiveFTRL.Learning
