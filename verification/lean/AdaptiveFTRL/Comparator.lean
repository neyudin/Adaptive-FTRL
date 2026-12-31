import AdaptiveFTRL.ChainProjection
import AdaptiveFTRL.Minimax

/-!
# Adaptive FTRL with the published descendant maximum

Both fixed-budget events and the constant-retuning theorem hold for every minimizing
selector. The horizon threshold and the constant in the episode budget precede all
game and learning parameters except the confidence and the allowed multipliers.
-/

namespace AdaptiveFTRL.Chain

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {n b T A : ℕ}

def actions (H : ℕ) := H*(H+3)/2

def iota (A T : ℕ) (δ : ℝ) := log (3*(A:ℝ)*T/δ)

def epochs (T : ℕ) := 1 + log (1+(T:ℝ)) / log 2

def eta (A T : ℕ) (δ : ℝ) := 2 * √(iota A T δ*T/(epochs T*A))

def exploration (H A T : ℕ) (δ : ℝ) := √(2*iota A T δ*H*T/(epochs T*A))

def trials (γ : ℝ) := let g := max 1 γ; ⌈4*g*log (1+g)⌉₊

def guarantee (n A T : ℕ) (η γ Δ δ M N c H₀ : ℝ)
    (w loss : Tape T n (A-actions (n+1)) → ℝ) : Prop :=
  let H := n+1
  (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧
  ((T:ℝ)*η*Δ ≤ H/64 → (7:ℝ)/8 ≤ ∑ x, if Δ/2 ≤ loss x then w x else 0) ∧
  ((trials γ:ℝ) ≤ T/8 → η*Δ ≤ H/2048 →
    7/8 - exp (-(T:ℝ)/64) ≤ ∑ x, if Δ/8 ≤ loss x then w x else 0) ∧
  (∀ ε : ℝ, H₀ ≤ H → 0 < ε → ε ≤ 1/16 → (T:ℝ) ≤ c*H^2*A/ε^2 →
    η ≤ M * eta A T δ → γ ≤ N * exploration H A T δ →
    Δ = 16 * ε → 3/4 ≤ ∑ x, if 2*ε ≤ loss x then w x else 0)

theorem uniform_reference (δ M N : ℝ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hM : 0 < M) (hN : 0 < N) :
    ∃ c H₀ : ℝ, 0 < c ∧ 4 ≤ H₀ ∧
    ∀ (n A T : ℕ), 4 ≤ n+1 → actions (n+1) ≤ A → 1 ≤ T →
    let b := A-actions (n+1)
    ((∑ h ∈ range n, Fintype.card (Fin 2 ⊕ Fin h)) + Fintype.card (End n b) = A) ∧
    (∃ a : Selector n b, Best a) ∧
    ∀ r : Rule n b,
      guarantee n A T r.η r.γ r.Δ δ M N c H₀ r.weight r.gap := by
  obtain ⟨c,H₀,hc,hh,law⟩ := AdaptiveFTRL.separation δ M N hδ hδ' hM hN
  refine ⟨c,H₀,hc,hh,?_⟩
  intro n A T hH ha ht b
  have hn : 1 ≤ n := by omega
  have init := law n A T 1 1 1 hn hH ht one_pos one_pos one_pos ha
  refine ⟨init.1,init.2.1,fun r ↦ ?_⟩
  have res : guarantee n A T r.η r.γ r.Δ δ M N c H₀ r.product r.exploit :=
    (law n A T r.η r.γ r.Δ r.hn hH ht r.he r.hg r.hd ha).2.2
      r.choose r.best r.inputs r.padding r.padding_nn
  rw [show (r.product : Tape T n b → ℝ) = r.weight from funext r.product_eq,
    show (r.exploit : Tape T n b → ℝ) = r.gap from funext r.exploit_eq] at res
  exact res


lemma epochs_pos (T : ℕ) : 0 < epochs T := by
  have p := log_nonneg (show 1 ≤ 1+(T:ℝ) by simp)
  have := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold epochs
  positivity

lemma iota_pos {δ : ℝ} (ha : 0 < A) (ht : 0 < T) (hd : 0 < δ) (hd' : δ < 1) :
    0 < iota A T δ := by
  have a : 1 ≤ (A:ℝ) := by exact_mod_cast ha
  have t : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  apply log_pos
  rw [lt_div_iff₀ hd]
  nlinarith

lemma eta_pos {δ : ℝ} (ha : 0 < A) (ht : 0 < T) (hd : 0 < δ) (hd' : δ < 1) :
    0 < eta A T δ := by
  unfold eta
  have := iota_pos ha ht hd hd'
  have := epochs_pos T
  positivity

lemma prescribed (H : ℕ) {δ : ℝ} (ha : 0 < A) (ht : 0 < T) (hd : 0 < δ) (hd' : δ < 1) :
    let I := iota A T δ
    let v := epochs T
    let R := H/4096 * √(v*A/(I*T))
    H / (2048 * eta A T δ) = R ∧
    eta A T δ * min 1 R ≤ H/2048 ∧
    (R ≤ 1 → 6*H * √(I*v*A/T) = 196608 * I * (min 1 R / 8)) := by
  intro I v R
  have hi : 0 < I := iota_pos ha ht hd hd'
  have hv : 0 < v := epochs_pos T
  have he := eta_pos ha ht hd hd'
  have eq : H / (2048 * eta A T δ) = R := by
    change (H:ℝ)/(2048*(2*√(I*T/(v*A)))) = H/4096 * √(v*A/(I*T))
    rw [show v*A/(I*T) = (I*T/(v*A))⁻¹ from (inv_div _ _).symm,sqrt_inv]
    ring
  refine ⟨eq, ?_, ?_⟩
  · rw [←eq]
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le) ?_
    exact le_of_eq (by field_simp)
  intro small
  rw [min_eq_right small]
  have rad : √(I*v*A/T) = I*√(v*A/(I*T)) := by
    rw [← sqrt_sq hi.le,← sqrt_mul (by positivity)]
    rw [sqrt_sq hi.le]
    congr 1
    field_simp
  rw [rad]
  unfold R
  ring


theorem prescribed_event {n A T : ℕ} {γ δ M N c H₀ : ℝ}
    (ha : 0 < A) (ht : 0 < T) (hd : 0 < δ) (hd' : δ < 1)
    (hk : (trials γ:ℝ) ≤ T/8) (w loss : Tape T n (A-actions (n+1)) → ℝ)
    (h : guarantee n A T (eta A T δ) γ (min 1 ((n+1:ℕ) / (2048 * eta A T δ)))
      δ M N c H₀ w loss) :
    7/8-exp (-(T:ℝ)/64) ≤ ∑ x,
      if min 1 (((n+1:ℕ):ℝ)/4096 * √(epochs T*A/(iota A T δ*T))) /8 ≤ loss x then w x else 0 := by
  obtain ⟨eq,bound,_⟩ := prescribed (n+1) ha ht hd hd'
  rw [eq] at h
  exact h.2.2.2.1 hk bound

lemma actions_large {H : ℕ} (hh : 1 ≤ H) :
    H ≤ actions H ∧ H^2 ≤ 2*actions H ∧ actions H ≤ 2*H^2 := by
  have : H ≤ H^2 := Nat.le_self_pow (by decide) _
  unfold actions
  rw [Nat.mul_add,← sq]
  omega

lemma total_conversion {H A : ℕ} (hh : 1 ≤ H) (ha : actions H ≤ A) :
    (A:ℝ) ≤ A + (H:ℝ) ∧ (A:ℝ)+H ≤ 2*A ∧
    (H:ℝ)^4 / 2 ≤ (H:ℝ)^2 * A ∧
    (A = actions H → (H:ℝ) * (A+H) ≤ 3*(H:ℝ)^3) := by
  obtain ⟨a,b,c⟩ := actions_large hh
  refine ⟨by simp,?_,?_,?_⟩
  · exact_mod_cast (by omega : A+H ≤ 2*A)
  · have : (H:ℝ)^2 ≤ 2*A := by exact_mod_cast b.trans (Nat.mul_le_mul_left 2 ha)
    linarith only [mul_le_mul_of_nonneg_left this (sq_nonneg (H:ℝ))]
  intro eq
  have t : H ≤ H^2 := Nat.le_self_pow (by decide) _
  have : (A:ℝ) + H ≤ 3*(H:ℝ)^2 := by exact_mod_cast (show A + H ≤ 3*H^2 by omega)
  linarith only [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg H)]

end
end AdaptiveFTRL.Chain
