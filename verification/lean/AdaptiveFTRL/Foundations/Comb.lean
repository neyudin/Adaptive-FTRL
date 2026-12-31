import Mathlib

namespace AdaptiveFTRL.Foundations.Comb
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 3500
open Finset Real

/- Theorems 20 and 6 in terminal-coordinate form. The finite sample points ω are
complete runs, with weights w. z is the terminal coordinate after H continuations,
j is the exit at the last binary decision. The terminal action i_t has law q_t
given the past, expressed by testing against every predictable integrand. n
follows the exact visit recursion. Every x_h on the continuation path has x_H
among its descendants, so the maximum in its inverse rate can be written
max(other, (n(z)+n(j))/2). The proof works for arbitrary 'other'.

The game is expressed through plan maps. P gives the probability of continuing
at each decision, Q is the terminal distribution, D is the distribution at
the possibly padded terminal menu after immediate exit. B can be a singleton.
Uniform play and always continuing must be feasible. The update minimizes
the full objective over the feasible set. Its terminal loss estimates L follow
the actual importance-weighted recursion. The returned gap is the average
loss minus the infimum over all fixed plans.
The second case uses a direct exponential argument with ceil(T/2) trials.
The second conjunct specializes to the retuned parameters. A is the row
action budget. Its threshold is uniform over all H,A,T,ε,η,γ.
The profile maps are parameters satisfying the laws of this game, so no
separate Lean tree representation or simulation is required. -/
theorem result :
  (∀ {Ω E S Policy B : Type} [Fintype Ω] [Fintype E] [DecidableEq E]
    [Fintype B] [Nonempty B]
    (H T : ℕ) (η γ Δ : ℝ) (_hH : 4 ≤ H) (_hT : 1 ≤ T)
    (_he : 0 < η) (_hg : 0 < γ) (_hd : 0 < Δ)
    (w : Ω → ℝ) (_hw : ∀ ω, 0 ≤ w ω) (_hnorm : ∑ ω, w ω = 1)
    (z j : E) (i : ℕ → Ω → E) (past : ℕ → Ω → S)
    (P : Policy → ℕ → ℝ) (Q : Policy → E → ℝ) (D : Policy → B → ℝ)
    (_hP : ∀ σ h, h < H → P σ h ∈ Set.Icc (0:ℝ) 1)
    (_hQ : ∀ σ e, Q σ e ∈ Set.Icc (0:ℝ) 1)
    (_hQs : ∀ σ, ∑ e, Q σ e = 1)
    (_hQz : ∀ σ, Q σ z = ∏ h ∈ range H, P σ h)
    (_hD : ∀ σ b, 0 ≤ D σ b) (_hDs : ∀ σ, ∑ b, D σ b = 1)
    (uni allC : Policy) (_hU : ∀ h < H, P uni h = 1/2)
    (_hDu : ∀ b, D uni b = 1 / Fintype.card B)
    (_hC : ∀ h < H, P allC h = 1)
    (play : ℕ → Ω → Policy)
    (n L : ℕ → Ω → E → ℝ)
    (other : ℕ → Ω → ℕ → ℝ) (bpad : ℕ → Ω → ℝ)
    (_hpad : ∀ t < T, ∀ ω, 0 ≤ bpad t ω)
    (_hinit : ∀ ω e, n 0 ω e = 0)
    (_hℓ : ∀ ω e, L 0 ω e = 0),
    let q := fun t ω => Q (play t ω)
    (∀ t < T, ∀ ω e, n (t+1) ω e = n t ω e +
      if i t ω = e then 1 / (q t ω e + γ/(1+n t ω e)) else 0) →
    (∀ t < T, ∀ ω e, L (t+1) ω e = L t ω e +
      if i t ω = e then (if e = z then 0 else Δ) / (q t ω e + γ/(1+n t ω e)) else 0) →
    (∀ t < T, ∀ ω ω', past t ω = past t ω' →
      (∀ a ≤ t, q a ω = q a ω' ∧ n a ω = n a ω') ∧
      (∀ a < t, i a ω = i a ω')) →
    (∀ t < T, ∀ e (f : Ω → ℝ), (∀ ω ω', past t ω = past t ω' → f ω = f ω') →
      ∑ ω, w ω * (if i t ω = e then f ω else 0) = ∑ ω, w ω * (f ω * q t ω e)) →
    (∀ t < T, ∀ ω,
      let β := fun h => (1 + max (other t ω h) ((n t ω z + n t ω j)/2)) / η
      let F := fun σ =>
        (∑ e, Q σ e * L t ω e) +
        (1-P σ 0) * bpad t ω * (∑ b, D σ b * log (Fintype.card B * D σ b)) +
        (∑ h ∈ range H, (∏ a ∈ range h, P σ a) * β h *
          (P σ h * log (2*P σ h) + (1-P σ h)*log (2*(1-P σ h))))
      ∀ σ, F (play t ω) ≤ F σ) →
    let gap := fun ω => Δ * (1 - (∑ t ∈ range T, q t ω z) / T)
      - sInf (Set.range fun σ => Δ * (1 - Q σ z))
    let g := max 1 γ
    let k := ⌈4*g*log (1+g)⌉₊
    ((T:ℝ)*η*Δ ≤ H/64 → (7:ℝ)/8 ≤ ∑ ω, if Δ/2 ≤ gap ω then w ω else 0) ∧
    ((k:ℝ) ≤ T/8 → η*Δ ≤ H/2048 →
      7/8 - exp (-(T:ℝ)/64) ≤ ∑ ω, if Δ/8 ≤ gap ω then w ω else 0)) ∧
  (∀ (δ M N : ℝ), 0 < δ → δ < 1 → 0 < M → 0 < N →
    ∃ c H₀ : ℝ, 0 < c ∧ 4 ≤ H₀ ∧ ∀ (H T : ℕ) (A ε η γ : ℝ), H₀ ≤ H →
      (H:ℝ)*(H+3)/2 ≤ A → 1 ≤ T → 0 < ε → ε ≤ 1/16 → (T:ℝ) ≤ c*H^2*A/ε^2 →
      let I := log (3*A*T/δ)
      let v := 1 + log (1+(T:ℝ)) / log 2
      0 < η → η ≤ M * (2 * √(I*T/(v*A))) →
      0 < γ → γ ≤ N * √(2*I*H*T/(v*A)) →
      let Δ := 16 * ε
      ∀ {Ω E S Policy B : Type} [Fintype Ω] [Fintype E] [DecidableEq E]
    [Fintype B] [Nonempty B]
    (w : Ω → ℝ) (_hw : ∀ ω, 0 ≤ w ω) (_hnorm : ∑ ω, w ω = 1)
    (z j : E) (i : ℕ → Ω → E) (past : ℕ → Ω → S)
    (P : Policy → ℕ → ℝ) (Q : Policy → E → ℝ) (D : Policy → B → ℝ)
    (_hP : ∀ σ h, h < H → P σ h ∈ Set.Icc (0:ℝ) 1)
    (_hQ : ∀ σ e, Q σ e ∈ Set.Icc (0:ℝ) 1)
    (_hQs : ∀ σ, ∑ e, Q σ e = 1)
    (_hQz : ∀ σ, Q σ z = ∏ h ∈ range H, P σ h)
    (_hD : ∀ σ b, 0 ≤ D σ b) (_hDs : ∀ σ, ∑ b, D σ b = 1)
    (uni allC : Policy) (_hU : ∀ h < H, P uni h = 1/2)
    (_hDu : ∀ b, D uni b = 1 / Fintype.card B)
    (_hC : ∀ h < H, P allC h = 1)
    (play : ℕ → Ω → Policy)
    (n L : ℕ → Ω → E → ℝ)
    (other : ℕ → Ω → ℕ → ℝ) (bpad : ℕ → Ω → ℝ)
    (_hpad : ∀ t < T, ∀ ω, 0 ≤ bpad t ω)
    (_hinit : ∀ ω e, n 0 ω e = 0)
    (_hℓ : ∀ ω e, L 0 ω e = 0),
    let q := fun t ω => Q (play t ω)
    (∀ t < T, ∀ ω e, n (t+1) ω e = n t ω e +
      if i t ω = e then 1 / (q t ω e + γ/(1+n t ω e)) else 0) →
    (∀ t < T, ∀ ω e, L (t+1) ω e = L t ω e +
      if i t ω = e then (if e = z then 0 else Δ) / (q t ω e + γ/(1+n t ω e)) else 0) →
    (∀ t < T, ∀ ω ω', past t ω = past t ω' →
      (∀ a ≤ t, q a ω = q a ω' ∧ n a ω = n a ω') ∧
      (∀ a < t, i a ω = i a ω')) →
    (∀ t < T, ∀ e (f : Ω → ℝ), (∀ ω ω', past t ω = past t ω' → f ω = f ω') →
      ∑ ω, w ω * (if i t ω = e then f ω else 0) = ∑ ω, w ω * (f ω * q t ω e)) →
    (∀ t < T, ∀ ω,
      let β := fun h => (1 + max (other t ω h) ((n t ω z + n t ω j)/2)) / η
      let F := fun σ =>
        (∑ e, Q σ e * L t ω e) +
        (1-P σ 0) * bpad t ω * (∑ b, D σ b * log (Fintype.card B * D σ b)) +
        (∑ h ∈ range H, (∏ a ∈ range h, P σ a) * β h *
          (P σ h * log (2*P σ h) + (1-P σ h)*log (2*(1-P σ h))))
      ∀ σ, F (play t ω) ≤ F σ) →
    let gap := fun ω => Δ * (1 - (∑ t ∈ range T, q t ω z) / T)
      - sInf (Set.range fun σ => Δ * (1 - Q σ z))
    3/4 ≤ ∑ ω, if 2*ε ≤ gap ω then w ω else 0) := by
  have fixed {Ω E S Policy B : Type} [Fintype Ω] [Fintype E] [DecidableEq E]
      [Fintype B] [Nonempty B]
      (H T : ℕ) (η γ Δ : ℝ) (hH : 4 ≤ H) (hT : 1 ≤ T)
      (he : 0 < η) (hg : 0 < γ) (hd : 0 < Δ)
      (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
      (z j : E) (i : ℕ → Ω → E) (past : ℕ → Ω → S)
      (P : Policy → ℕ → ℝ) (Q : Policy → E → ℝ) (D : Policy → B → ℝ)
      (hP : ∀ σ h, h < H → P σ h ∈ Set.Icc (0:ℝ) 1)
      (hQ : ∀ σ e, Q σ e ∈ Set.Icc (0:ℝ) 1)
      (hQs : ∀ σ, ∑ e, Q σ e = 1)
      (hQz : ∀ σ, Q σ z = ∏ h ∈ range H, P σ h)
      (hD : ∀ σ b, 0 ≤ D σ b) (hDs : ∀ σ, ∑ b, D σ b = 1)
      (uni allC : Policy) (hU : ∀ h < H, P uni h = 1/2)
      (hDu : ∀ b, D uni b = 1 / Fintype.card B)
      (hC : ∀ h < H, P allC h = 1)
      (play : ℕ → Ω → Policy)
      (n L : ℕ → Ω → E → ℝ)
      (other : ℕ → Ω → ℕ → ℝ) (bpad : ℕ → Ω → ℝ)
      (hpad : ∀ t < T, ∀ ω, 0 ≤ bpad t ω)
      (hinit : ∀ ω e, n 0 ω e = 0)
      (hℓ : ∀ ω e, L 0 ω e = 0) :
      let q := fun t ω => Q (play t ω)
      (∀ t < T, ∀ ω e, n (t+1) ω e = n t ω e +
        if i t ω = e then 1 / (q t ω e + γ/(1+n t ω e)) else 0) →
      (∀ t < T, ∀ ω e, L (t+1) ω e = L t ω e +
        if i t ω = e then (if e = z then 0 else Δ) / (q t ω e + γ/(1+n t ω e)) else 0) →
      (∀ t < T, ∀ ω ω', past t ω = past t ω' →
        (∀ a ≤ t, q a ω = q a ω' ∧ n a ω = n a ω') ∧
        (∀ a < t, i a ω = i a ω')) →
      (∀ t < T, ∀ e (f : Ω → ℝ), (∀ ω ω', past t ω = past t ω' → f ω = f ω') →
        ∑ ω, w ω * (if i t ω = e then f ω else 0) = ∑ ω, w ω * (f ω * q t ω e)) →
      (∀ t < T, ∀ ω,
        let β := fun h => (1 + max (other t ω h) ((n t ω z + n t ω j)/2)) / η
        let F := fun σ =>
          (∑ e, Q σ e * L t ω e) +
          (1-P σ 0) * bpad t ω * (∑ b, D σ b * log (Fintype.card B * D σ b)) +
          (∑ h ∈ range H, (∏ a ∈ range h, P σ a) * β h *
            (P σ h * log (2*P σ h) + (1-P σ h)*log (2*(1-P σ h))))
        ∀ σ, F (play t ω) ≤ F σ) →
      let gap := fun ω => Δ * (1 - (∑ t ∈ range T, q t ω z) / T)
        - sInf (Set.range fun σ => Δ * (1 - Q σ z))
      let g := max 1 γ
      let k := ⌈4*g*log (1+g)⌉₊
      ((T:ℝ)*η*Δ ≤ H/64 → (7:ℝ)/8 ≤ ∑ ω, if Δ/2 ≤ gap ω then w ω else 0) ∧
      ((k:ℝ) ≤ T/8 → η*Δ ≤ H/2048 →
        7/8 - exp (-(T:ℝ)/64) ≤ ∑ ω, if Δ/8 ≤ gap ω then w ω else 0) := by
    classical
    intro q hstep hLoss hinfo hlaw hmin
    have zero : sInf (Set.range fun σ => Δ * (1 - Q σ z)) = 0 := by
      refine IsLeast.csInf_eq ⟨?_,?_⟩
      · refine ⟨allC,?_⟩
        change Δ * (1 - Q allC z) = 0
        rw [hQz,prod_eq_one (fun a ha => hC a (mem_range.mp ha)),sub_self,mul_zero]
      · rintro _ ⟨σ,rfl⟩
        exact mul_nonneg hd.le (sub_nonneg.mpr (hQ σ z).2)
    rw [zero]
    let xp := fun ω => Δ * (1 - (∑ t ∈ range T, q t ω z) / T)
    rw [show (fun ω => Δ * (1 - (∑ t ∈ range T, q t ω z) / T) - 0) = xp from funext (fun _ => sub_zero _)]
    let r := Q uni
    have hr (e : E) := (hQ uni e).1
    have hrsum : ∑ e, r e = 1 := hQs uni
    let p := fun t ω => P (play t ω)
    have hp (t : ℕ) (_ : t < T) (ω : Ω) := hP (play t ω)
    have hq (t : ℕ) (_ : t < T) (ω : Ω) (e : E) :
        q t ω e ∈ Set.Icc (0:ℝ) 1 := hQ (play t ω) e
    have hz (t : ℕ) (_ : t < T) (ω : Ω) : q t ω z = ∏ h ∈ range H, p t ω h := hQz _
    have loss (t : ℕ) (ht : t ≤ T) (ω : Ω) (e : E) :
        L t ω e = if e = z then 0 else Δ * n t ω e := by
      induction t with
      | zero => simp [hℓ,hinit]
      | succ t ih =>
        have tt : t < T := ht
        rw [hLoss t tt,ih tt.le,hstep t tt]
        split_ifs <;> ring
    let extra := fun t ω => (1-P (play t ω) 0) * bpad t ω *
      (∑ b, D (play t ω) b * log (Fintype.card B * D (play t ω) b))
    have card : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
    have hex (t : ℕ) (ht : t < T) (ω : Ω) : 0 ≤ extra t ω := by
      apply mul_nonneg (mul_nonneg (sub_nonneg.mpr (hP (play t ω) 0 (by omega)).2) (hpad t ht ω))
      have aux (b : B) : D (play t ω) b - 1 / Fintype.card B ≤
          D (play t ω) b * log (Fintype.card B * D (play t ω) b) := by
        rcases (hD (play t ω) b).eq_or_lt with h | h
        · rw [← h,zero_mul]; linarith [one_div_pos.mpr card]
        have key := mul_le_mul_of_nonneg_right
          (log_le_sub_one_of_pos (inv_pos.mpr (mul_pos card h))) h.le
        rw [log_inv,sub_mul,mul_inv, mul_assoc,inv_mul_cancel₀ h.ne',mul_one] at key
        rw [one_div];linarith
      have hh := sum_le_sum (s := univ) (fun b _ => aux b)
      rw [sum_sub_distrib,hDs,sum_const,card_univ,nsmul_eq_mul,
        mul_one_div,div_self card.ne',sub_self] at hh
      exact hh
    have hopt : ∀ t < T, ∀ ω,
        let L := fun e => if e = z then 0 else Δ * n t ω e
        let β := fun h => (1 + max (other t ω h) ((n t ω z + n t ω j)/2)) / η
        let x := p t ω
        (∑ e, q t ω e * L e) + extra t ω +
          (∑ h ∈ range H, (∏ a ∈ range h, x a) * β h *
            (x h * log (2*x h) + (1-x h)*log (2*(1-x h)))) ≤ ∑ e, r e * L e := by
      intro t ht ω
      have hh := hmin t ht ω uni
      dsimp only at hh
      have null (a : ℕ) (ha : a ∈ range H) :
          P uni a * log (2*P uni a) + (1-P uni a)*log (2*(1-P uni a)) = 0 := by
        rw [hU a (mem_range.mp ha)]; norm_num
      have nul : ∑ b, D uni b * log (Fintype.card B * D uni b) = 0 :=
        sum_eq_zero fun b _ => by
          rw [hDu,mul_one_div,div_self card.ne',log_one,mul_zero]
      rw [nul,mul_zero,add_zero] at hh
      have elim : (∑ h ∈ range H, (∏ a ∈ range h, P uni a) *
          ((1+max (other t ω h) ((n t ω z + n t ω j)/2))/η) *
          (P uni h * log (2*P uni h) + (1-P uni h)*log (2*(1-P uni h)))) = 0 :=
        sum_eq_zero fun a ha => by rw [null a ha,mul_zero]
      rw [elim,add_zero] at hh
      simp only [loss t ht.le ω] at hh
      exact hh
    intro gap g k
    have posT : (0:ℝ) < T := by exact_mod_cast hT
    have bigH : (4:ℝ) ≤ H := by exact_mod_cast hH
    have count (t : ℕ) (ht : t ≤ T) (ω : Ω) (e : E) : 0 ≤ n t ω e := by
      induction t with
      | zero => simp [hinit]
      | succ t ih =>
        have tlt : t < T := ht
        have := ih tlt.le
        have h := (hq t tlt ω e).1
        rw [hstep t tlt]
        split <;> positivity
    have gl : 1 ≤ g := le_max_left _ _
    have gγ : γ ≤ g := le_max_right _ _
    have gp : 0 < g := hg.trans_le gγ
    let s := fun t ω => q t ω z
    let Y := fun t ω => if i t ω = z then (1:ℝ) else 0
    have cost (x β : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
        (hx : ∀ h < H, x h ∈ Set.Icc (0:ℝ) 1) (hβ : ∀ h < H, b ≤ β h)
        (hs : 1/2 ≤ ∏ h ∈ range H, x h) :
        b*H/8 < ∑ h ∈ range H, (∏ a ∈ range h, x a) * β h *
            (x h * log (2*x h) + (1-x h)*log (2*(1-x h))) := by
      have tangent (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
          u-v ≤ u*log (2*u)-u*log (2*v) := by
        rcases hu.eq_or_lt with hh | hh
        · subst u; simpa using hv.le
        have d := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hv hh)) hu
        rw [log_div hv.ne' hh.ne',sub_mul,sub_mul,div_mul_cancel₀ _ hh.ne'] at d
        rw [log_mul (by norm_num) hv.ne', log_mul (by norm_num) hh.ne']
        linarith
      let A := fun h : ℕ => 1+(2:ℝ)^h
      let M := fun h : ℕ => (∏ a ∈ range h, x a) * log (A h)
      let D := fun h => x h * log (2*x h) + (1-x h)*log (2*(1-x h))
      have step (h : ℕ) (hh : h ∈ range H) :
          b * (M (h+1) - M h) ≤ (∏ a ∈ range h, x a)*β h*D h := by
        have hl := mem_range.mp hh
        obtain ⟨hlx,hux⟩ := hx h hl
        have hcomp := sub_nonneg.mpr hux
        have hprod : 0 ≤ ∏ a ∈ range h, x a :=
          prod_nonneg fun a ha => (hx a ((mem_range.mp ha).trans hl)).1
        have hD : 0 ≤ D h := by
          have u := tangent _ (1/2) hlx (by norm_num)
          have v := tangent _ (1/2) hcomp (by norm_num)
          norm_num at u v
          unfold D
          linarith
        have a : 0 < A h := by unfold A; positivity
        have c : 0 < A (h+1) := by unfold A; positivity
        have u := tangent _ (A (h+1)/(2*A h)) hlx (by positivity)
        have v := tangent _ (1/(2*A h)) hcomp (by positivity)
        have equ : A (h+1)/(2*A h)+1/(2*A h) = 1 := by
          rw [← add_div,div_eq_one_iff_eq (by positivity)]
          unfold A; rw [pow_succ]; ring
        rw [show 2*(A (h+1)/(2*A h)) = A (h+1)/A h by field_simp,
          log_div c.ne' a.ne'] at u
        rw [show 2*(1/(2*A h)) = 1/A h by field_simp,log_div one_ne_zero a.ne',log_one] at v
        have d : x h * log (A (h+1)) - log (A h) ≤ D h := by
          unfold D; linarith only [u,v,equ]
        calc
          _ = (∏ a ∈ range h, x a)*b*(x h * log (A (h+1))-log (A h)) := by
            unfold M; rw [prod_range_succ]; ring
          _ ≤ (∏ a ∈ range h, x a)*b*D h :=
            mul_le_mul_of_nonneg_left d (mul_nonneg hprod hb.le)
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ h hl) hprod) hD
      have hh := sum_le_sum step
      rw [← mul_sum,sum_range_sub,show M 0 = log 2 by norm_num [M,A]] at hh
      have hl : (1:ℝ)/2 < log 2 := by
        have h := log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<1/2) (by norm_num)
        rw [log_div one_ne_zero (by norm_num),log_one] at h
        linarith
      have hlog : (H:ℝ)*log 2 ≤ log (A H) := by
        rw [← log_pow]
        exact log_le_log (by positivity) (by unfold A; linarith)
      have hM : (H:ℝ)/8 < M H - log 2 := by
        have lo := mul_le_mul hs hlog (by positivity : 0 ≤ (H:ℝ)*log 2) (by linarith)
        unfold M
        nlinarith only [lo, mul_pos (sub_pos.mpr hl) (show (0:ℝ)<H by linarith),
          mul_nonneg (sub_nonneg.mpr bigH) (sub_nonneg.mpr hl.le), bigH, hl]
      refine lt_of_lt_of_le ?_ hh
      linarith only [mul_lt_mul_of_pos_left hM hb]
    have rates (ω : Ω) (t : ℕ) (ht : t ≤ T) :
        (∑ a ∈ range t, Y a ω) ≤ 2*n t ω z + k := by
      let N := fun d => n d ω z
      let R := fun u : ℝ => 2*u + 4*g*log (min (1+u) (1+g))
      have step (a : ℕ) (ha : a ∈ range t) : Y a ω ≤ R (N (a+1))-R (N a) := by
        have ha' := (mem_range.mp ha).trans_le ht
        have na : 0 ≤ N a := count a ha'.le ω z
        have nstep : N (a+1) = N a + (if i a ω = z then 1/(s a ω+γ/(1+N a)) else 0) :=
          hstep a ha' ω z
        unfold Y
        by_cases hh : i a ω = z
        · rw [if_pos hh]
          rw [if_pos hh] at nstep
          obtain ⟨sql,squ⟩ : s a ω ∈ Set.Icc (0:ℝ) 1 := hq a ha' ω z
          have inc : (1+N a)/(1+N a+g) ≤ 1/(s a ω+γ/(1+N a)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), mul_add, mul_div_cancel₀ _ (by positivity)]
            nlinarith
          have NN : N a ≤ N (a+1) := by rw [nstep]; exact le_add_of_nonneg_right (by positivity)
          rcases le_total g (1+N a) with h | h
          · have hs : (1:ℝ)/2 ≤ (1+N a)/(1+N a+g) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            have lm := log_le_log (by positivity : 0 < min (1+N a) (1+g))
              (min_le_min (add_le_add_right NN 1) le_rfl)
            unfold R
            linarith only [mul_le_mul_of_nonneg_left lm (show 0 ≤ 4*g by positivity),hs,inc,nstep]
          · let L := min (1+N (a+1)) (1+g)
            have hL : 1+N a+(1+N a)/(1+N a+g) ≤ L := by
              apply le_min
              · linarith only [inc,nstep]
              · have u : (1+N a)/(1+N a+g) ≤ 1 := by
                  rw [div_le_one (by positivity)];linarith
                by_cases small : N a < g
                · linarith
                · linarith
            have hLp : 0 < L := by
              have := na.trans NN; unfold L; positivity
            have ll := log_le_sub_one_of_pos (div_pos (show 0 < 1+N a by positivity) hLp)
            rw [log_div (by positivity) hLp.ne'] at ll
            have u : (1+N a)/L ≤ 1-1/(4*g) := by
              apply (div_le_iff₀ hLp).mpr
              have h4 : 0 < 4*g := by positivity
              have ht0 : 0 ≤ 1-1/(4*g) := by
                rw [sub_nonneg,div_le_one h4];linarith
              refine le_trans ?_ (mul_le_mul_of_nonneg_left hL ht0)
              field_simp
              nlinarith [mul_nonneg (show 0 ≤ 1+N a by positivity)
                (show 0 ≤ 4*g-(1+N a+g+1) by linarith)]
            have v : 1 / (4*g) ≤ log L - log (1+N a) := by linarith only [ll,u]
            rw [div_le_iff₀ (by positivity)] at v
            unfold R
            rw [min_eq_left (show 1+N a ≤ 1+g by linarith)]
            unfold L at v
            linarith only [v,NN]
        · rw [if_neg hh]
          rw [if_neg hh,add_zero] at nstep
          simp [nstep]
      have h := sum_le_sum step
      rw [sum_range_sub (fun a => R (N a)),show N 0 = 0 from hinit ω z,
        show R 0 = 0 by simp [R,min_eq_left (show 1 ≤ 1+g by linarith)]] at h
      have nt : 0 ≤ N t := count t ht ω z
      have hu := mul_le_mul_of_nonneg_left
        (log_le_log (by positivity : 0 < min (1+N t) (1+g)) (min_le_right _ _))
        (show 0 ≤ 4*g by positivity)
      have hk : 4*g*log (1+g) ≤ (k:ℝ) := Nat.le_ceil _
      change _ ≤ 2*N t + k
      unfold R at h
      linarith only [hu,h,hk]
    have avg (t : ℕ) (ht : t ≤ T) (e : E) :
        ∑ ω, w ω * n t ω e ≤ t := by
      induction t with
      | zero => simp [hinit]
      | succ t ih =>
        have h : t < T := ht
        let f := fun ω => 1 / (q t ω e + γ/(1+n t ω e))
        have hf : ∀ ω ω', past t ω = past t ω' → f ω = f ω' := by
          intro ω ω' e'
          unfold f
          rw [((hinfo t h ω ω' e').1 t le_rfl).1, ((hinfo t h ω ω' e').1 t le_rfl).2]
        simp only [hstep t h,mul_add,sum_add_distrib,Nat.cast_succ]
        refine add_le_add (ih h.le) ?_
        rw [hlaw t h e f hf,← hnorm]
        apply sum_le_sum
        intro ω _
        obtain ⟨hl,hu⟩ := hq t h ω e
        have := count t h.le ω e
        apply mul_le_of_le_one_right (hw ω)
        unfold f
        rw [div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
        exact le_add_of_nonneg_right (by positivity)
    let A := fun ω => ∑ e, r e * n T ω e
    have aveA : ∑ ω, w ω * A ω ≤ T := by
      unfold A
      simp only [mul_sum]
      rw [sum_comm]
      calc
        _ = ∑ e, r e * ∑ ω, w ω * n T ω e := by
          simp only [mul_sum]; congr 1; ext e; congr 1; ext ω; ring
        _ ≤ ∑ e, r e * (T:ℝ) := sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (avg T le_rfl e) (hr e)
        _ = T := by rw [← sum_mul,hrsum,one_mul]
    have hA (ω : Ω) : 0 ≤ A ω :=
      sum_nonneg fun e _ => mul_nonneg (hr e) (count T le_rfl ω e)
    have pay (ω : Ω) (t : ℕ) (ht : t < T) (hs : 1/2 ≤ s t ω) :
        (1+n t ω z/2)*H < 8 * Δ * η * A ω := by
      let β := fun h => (1 + max (other t ω h) ((n t ω z + n t ω j)/2)) / η
      let b := (1+n t ω z/2)/η
      let L : E → ℝ := fun e => if e = z then 0 else Δ*n t ω e
      have low (h : ℕ) (_ : h < H) : b ≤ β h := by
        apply div_le_div_of_nonneg_right _ he.le
        linarith only [le_max_right (other t ω h) ((n t ω z + n t ω j)/2),count t ht.le ω j]
      have nz := count t ht.le ω z
      have cp := cost _ β b (by unfold b; positivity) (hp t ht ω) low ((hz t ht ω) ▸ hs)
      have non : 0 ≤ ∑ e, q t ω e * L e := by
        apply sum_nonneg
        intro e _
        apply mul_nonneg (hq t ht ω e).1
        unfold L
        have := count t ht.le ω e
        split <;> positivity
      have ub : (∑ e, r e * L e) ≤ Δ * A ω := by
        unfold A
        rw [mul_sum]
        apply sum_le_sum
        intro e _
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (hr e)
        have := count T le_rfl ω e
        unfold L
        split
        · positivity
        · apply mul_le_mul_of_nonneg_left _ hd.le
          have mono : MonotoneOn (fun a => n a ω e) (Set.Iic T) := by
            apply monotoneOn_of_le_succ (Set.ordConnected_Iic)
            intro a _ _ ha
            have ha' : a < T := ha
            have := (hq a ha' ω e).1
            have nh := count a ha'.le ω e
            change n a ω e ≤ n (a+1) ω e
            rw [hstep a ha']
            apply le_add_of_nonneg_right; split <;> positivity
          exact mono ht.le (show T ≤ T from le_rfl) ht.le
      have opt := hopt t ht ω
      dsimp only at opt
      have small : b*H/8 < Δ*A ω := by
        unfold L at non ub; unfold β at cp
        linarith only [cp,opt,non,hex t ht ω,ub]
      unfold b at small
      field_simp at small
      linarith only [small]
    let X := fun t ω => (3:ℝ)/8 * (∑ a ∈ range t, s a ω) - (1:ℝ)/2 * (∑ a ∈ range t, Y a ω)
    have scalar : exp (-(1:ℝ)/2) ≤ 5/8 := by
      rw [neg_div,exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
      have u := add_one_le_exp (1/8:ℝ)
      have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8 + 1) u 4
      rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(1/8)=1/2 by norm_num] at v
      linarith
    have mgf (t : ℕ) (ht : t ≤ T) : ∑ ω, w ω * exp (X t ω) ≤ 1 := by
      induction t with
      | zero => simp [X,hnorm]
      | succ t ih =>
        have h : t < T := ht
        let F := fun ω => exp (X t ω + 3/8*s t ω)
        have pred : ∀ ω ω', past t ω = past t ω' → F ω = F ω' := by
          intro ω ω' hw'
          obtain ⟨predq,predi⟩ := hinfo t h ω ω' hw'
          have u : ∑ a ∈ range t, s a ω = ∑ a ∈ range t, s a ω' := by
            apply sum_congr rfl
            intro a ha
            unfold s
            rw [(predq a (mem_range.mp ha).le).1]
          have v : ∑ a ∈ range t, Y a ω = ∑ a ∈ range t, Y a ω' := by
            apply sum_congr rfl
            intro a ha
            unfold Y
            rw [predi a (mem_range.mp ha)]
          unfold F X
          rw [u,v,show s t ω = s t ω' by unfold s; rw [(predq t le_rfl).1]]
        let J := fun ω => if i t ω = z then F ω else 0
        have step (ω : Ω) : exp (X (t+1) ω) ≤
            exp (X t ω) + 3/8 * (F ω * s t ω - J ω) := by
          have h₁ : F ω * (1-3/8*s t ω) ≤ exp (X t ω) := by
            have u : 1-3/8*s t ω ≤ exp (-(3/8*s t ω)) := by
              linarith only [add_one_le_exp (-(3/8*s t ω))]
            apply le_trans (mul_le_mul_of_nonneg_left u (by unfold F; positivity : 0 ≤ F ω))
            unfold F; rw [← exp_add,add_neg_cancel_right]
          have h₂ : X (t+1) ω = (X t ω + 3/8*s t ω) + (-(Y t ω)/2) := by
            unfold X; rw [sum_range_succ,sum_range_succ]; ring
          rw [h₂,exp_add]
          change F ω * _ ≤ _
          have hf : 0 ≤ F ω := (exp_pos _).le
          unfold Y J
          by_cases hit : i t ω = z
          · rw [if_pos hit,if_pos hit]
            linarith only [h₁, mul_le_mul_of_nonneg_left scalar hf]
          · rw [if_neg hit,if_neg hit,neg_zero,zero_div,exp_zero]
            linarith only [h₁]
        calc
          _ ≤ ∑ ω, (w ω * exp (X t ω) +
                (3:ℝ)/8*(w ω * (F ω * q t ω z) - w ω * J ω)) := by
            apply sum_le_sum
            intro ω _
            apply le_trans (mul_le_mul_of_nonneg_left (step ω) (hw ω))
            unfold s; apply le_of_eq; ring
          _ ≤ 1 := by
            have e : ∑ ω, w ω * J ω = ∑ ω, w ω * (F ω * q t ω z) := hlaw t h z F pred
            rw [sum_add_distrib,←mul_sum,sum_sub_distrib,e,sub_self,mul_zero,add_zero]
            exact ih h.le
    let m := (T+1)/2
    have hm : m ≤ T := by unfold m; omega
    have half : (T:ℝ) ≤ 2*m := by exact_mod_cast (show T ≤ 2*m by unfold m; omega)
    have plus : 2*(m:ℝ) ≤ T+1 := by exact_mod_cast (show 2*m ≤ T+1 by unfold m; omega)
    have qbound (t : ℕ) (ht : t ≤ T) (ω : Ω) :
        ∑ a ∈ range t, s a ω ≤ (t:ℝ) := by
      calc
        _ ≤ ∑ _ ∈ range t, (1:ℝ) :=
          sum_le_sum fun a ha => (hq a ((mem_range.mp ha).trans_le ht) ω z).2
        _ = _ := by simp
    have tail (ω : Ω) (b : ℝ) (hb : ∀ t, m ≤ t → t < T → s t ω ≤ b) :
        (∑ t ∈ range T, s t ω) ≤ (∑ t ∈ range m, s t ω) + (T-m:ℝ)*b := by
      have split' : T = m + (T-m) := (Nat.add_sub_of_le hm).symm
      conv_lhs => rw [split',sum_range_add]
      apply add_le_add_right
      calc
        _ ≤ ∑ _ ∈ range (T-m), b :=
          sum_le_sum fun a ha => hb (m+a) (by omega) (by have := mem_range.mp ha; omega)
        _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hm]
    have aggregate (d : ℝ) (U : Ω → ℝ) (c : ℝ)
        (up : ∀ ω, 0 ≤ U ω) (umean : ∑ ω, w ω * U ω ≤ c)
        (stop : ∀ ω, A ω ≤ 8*T → U ω < 1 → d ≤ gap ω) :
        7/8 - c ≤ ∑ ω, if d ≤ gap ω then w ω else 0 := by
      have single (ω : Ω) : w ω - w ω * A ω / (8*T) - w ω * U ω ≤
          if d ≤ gap ω then w ω else 0 := by
        have wa := mul_nonneg (hw ω) (hA ω)
        have wu := mul_nonneg (hw ω) (up ω)
        have dpos : 0 < 8*(T:ℝ) := by positivity
        have nw := div_nonneg wa dpos.le
        split_ifs with good
        · linarith only [wu,nw]
        · by_cases lo : A ω ≤ 8*T
          · have uu : 1 ≤ U ω := le_of_not_gt fun h => good (stop ω lo h)
            linarith only [nw,mul_le_mul_of_nonneg_left uu (hw ω)]
          · have uw : w ω ≤ w ω * A ω / (8*T) :=
              (le_div_iff₀ dpos).mpr (mul_le_mul_of_nonneg_left (le_of_not_ge lo) (hw ω))
            linarith only [uw,wu]
      have hb : (∑ ω, w ω * A ω)/(8*T) ≤ 1/8 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [aveA]
      have hs := sum_le_sum (s := univ) (fun ω _ => single ω)
      rw [sum_sub_distrib,sum_sub_distrib,← sum_div,hnorm] at hs
      linarith only [hs,hb,umean]
    have consequence (ω : Ω) (lo : A ω ≤ 8*T) (t : ℕ) (ht : t < T) (high : 1/2 ≤ s t ω) :
        (1+n t ω z/2)*H < 64*(T:ℝ)*η*Δ := by
      have h := pay ω t ht high
      linarith only [h, mul_le_mul_of_nonneg_left lo (show 0 ≤ 8*Δ*η by positivity)]
    constructor
    · intro small
      rw [← sub_zero ((7:ℝ)/8)]
      refine aggregate _ (fun _ => 0) 0 (fun _ => le_rfl) (by simp) ?_
      intro ω lo _
      have bound : ∑ t ∈ range T, s t ω ≤ (T:ℝ)/2 := by
        calc
          _ ≤ ∑ _ ∈ range T, (1:ℝ)/2 := by
            apply sum_le_sum
            intro t h
            have ht := mem_range.mp h
            by_contra! hi
            have hn := mul_nonneg (count t ht.le ω z) (Nat.cast_nonneg (α := ℝ) H)
            linarith only [hn, consequence ω lo t ht hi.le,small]
          _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
      have low : (∑ t ∈ range T, s t ω)/(T:ℝ) ≤ 1/2 := by
        rw [div_le_iff₀ posT]; linarith only [bound]
      unfold gap; unfold s at low
      linarith only [mul_le_mul_of_nonneg_left low hd.le]
    · intro hk hb
      let U := fun ω => exp (X m ω) * exp (-(T:ℝ)/64)
      have med : (∑ ω, w ω * U ω) ≤ exp (-(T:ℝ)/64) := by
        unfold U
        simp only [← mul_assoc,← sum_mul]
        exact mul_le_of_le_one_left (exp_pos _).le (mgf m hm)
      refine aggregate _ U _ (fun ω => by unfold U; positivity) med ?_
      intro ω lo hu
      have highT : (8:ℝ) ≤ T := by
        have hkpos : 0 < k := Nat.ceil_pos.mpr
          (mul_pos (by positivity) (log_pos (by linarith only [gp])))
        have hkone : (1:ℝ) ≤ k := by exact_mod_cast hkpos
        linarith only [hk,hkone]
      have bound : ∑ t ∈ range T, s t ω ≤ (7:ℝ)/8*T := by
        by_contra! bad
        have sum₀ := tail ω 1 fun a _ ha => (hq a ha ω z).2
        have many : (T:ℝ)/4 ≤ ∑ a ∈ range m, Y a ω := by
          unfold U at hu
          rw [←exp_add,exp_lt_one_iff] at hu
          unfold X at hu
          linarith only [sum₀,half,bad,hu]
        have late : ∃ t, m ≤ t ∧ t < T ∧ 1/2 ≤ s t ω := by
          by_contra! nd
          have h := tail ω (1/2) fun t h₁ h₂ => (nd t h₁ h₂).le
          linarith only [qbound m hm ω,bad,h,highT,plus]
        obtain ⟨t,hmt,ht,hi⟩ := late
        have trunc : ∑ a ∈ range m, Y a ω ≤ ∑ a ∈ range t, Y a ω :=
          sum_le_sum_of_subset_of_nonneg (range_mono hmt)
            (fun a _ _ => by unfold Y; split <;> norm_num)
        have big : (T:ℝ)/16 ≤ n t ω z := by
          linarith only [many,trunc,rates ω t ht.le,hk]
        have nh := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) H)
        have hx := mul_le_mul_of_nonneg_left hb posT.le
        linarith only [consequence ω lo t ht hi,nh,hx,bigH]
      have low : (∑ t ∈ range T, s t ω)/(T:ℝ) ≤ 7/8 :=
        (div_le_iff₀ posT).mpr bound
      unfold gap; unfold s at low
      linarith only [mul_le_mul_of_nonneg_left low hd.le]

  refine ⟨@fixed,?_⟩
  have transfer (δ M N : ℝ) (hd : 0 < δ) (hd' : δ < 1) (hm : 0 < M) (hn : 0 < N) :
      ∃ c H₀ : ℝ, 0 < c ∧ 4 ≤ H₀ ∧ ∀ H A T ε η γ : ℝ, H₀ ≤ H →
        H*(H+3)/2 ≤ A → 1 ≤ T → 0 < ε → ε ≤ 1/16 → T ≤ c*H^2*A/ε^2 →
        let I := log (3*A*T/δ)
        let v := 1 + log (1+T) / log 2
        let g := max 1 γ
        0 < η → η ≤ M * (2 * √(I*T/(v*A))) →
        0 < γ → γ ≤ N * √(2*I*H*T/(v*A)) →
        (T*η*(16*ε) ≤ H/64) ∨
        (((⌈4*g*log (1+g)⌉₊ : ℕ) : ℝ) ≤ T/8 ∧
          η*(16*ε) ≤ H/2048 ∧ 3/4 ≤ 7/8-exp (-T/64)) := by
    let C := 8+log (3/δ)
    have hc : 8 ≤ C := by
      have := log_nonneg (show 1 ≤ 3/δ from (le_div_iff₀ hd).mpr (by linarith))
      unfold C; linarith
    have cp : 0 < C := by linarith
    let K := 67108864 * C * (1 + M^2 + N^2)
    have kp : 67108864 * C ≤ K := by
      unfold K; nlinarith only [mul_nonneg cp.le (sq_nonneg M),mul_nonneg cp.le (sq_nonneg N)]
    have km : 67108864 * C * M^2 ≤ K := by
      unfold K; nlinarith only [cp,mul_nonneg cp.le (sq_nonneg N)]
    have kn : 67108864 * C * N^2 ≤ K := by
      unfold K; nlinarith only [cp,mul_nonneg cp.le (sq_nonneg M)]
    have k2 : 1000 ≤ K := by linarith
    let c := 1 / (34359738368*C*M^2)
    refine ⟨c,K^2,by unfold c; positivity,by nlinarith,?_⟩
    intro H A T ε η γ hH hA hT he he' hbud I v g hp hη hγ gcap
    have HK : K ≤ H := by nlinarith
    have H1 : 1000 ≤ H := k2.trans HK
    have H0 : 0 < H := by linarith
    have T0 : 0 < T := by linarith
    have A2 : H^2 ≤ 2*A := by nlinarith
    have A0 : 0 < A := by nlinarith
    have log2 := log_pos (show (1:ℝ) < 2 by norm_num)
    have log2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    have v1 : 1 ≤ v := by
      have h := div_nonneg (log_nonneg (show 1 ≤ 1+T by linarith)) log2.le
      unfold v; linarith
    have vp : 0 < v := by linarith
    have I0 : 0 < I := by
      apply log_pos
      apply (lt_div_iff₀ hd).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hT A0.le,A2,H1,hd']
    have ident (U : ℝ) (uu : 0 < U) :
        I = log (3/δ) + log T + 2*log U + log (A/U^2) := by
      rw [log_div A0.ne' (by positivity),log_pow]
      unfold I
      rw [log_div (by positivity) hd.ne',log_mul (by positivity) T0.ne',
          log_mul (by norm_num) A0.ne',log_div (by norm_num) hd.ne']
      push_cast
      ring
    have base : η^2 ≤ 4*M^2*(I*T/(v*A)) := by
      refine le_trans (pow_le_pow_left₀ hp.le hη 2) ?_
      rw [mul_pow,mul_pow, Real.sq_sqrt (by positivity)]
      exact le_of_eq (by ring)
    have MA : M^2 ≤ C*M^2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    by_cases small : T < H
    · left
      have u1 : K ≤ √H := (Real.le_sqrt (by linarith) H0.le).mpr hH
      have u : 1 ≤ √H := by linarith
      have lh : log H ≤ 2 * √H := by
        have hh := log_le_self (Real.sqrt_nonneg H)
        rw [Real.log_sqrt H0.le] at hh
        linarith
      have lt := log_le_log T0 small.le
      have ub : I ≤ C*√H + A/H^2 := by
        rw [ident H H0]
        have h := log_le_self (show 0 ≤ A/H^2 by positivity)
        have hC : log (3/δ) ≤ log (3/δ)*√H :=
          le_mul_of_one_le_right (by unfold C at hc; linarith) u
        unfold C; linarith
      have div : I*T/(v*A) ≤ (C*√H+A/H^2)*H/A := by
        rw [show I*T/(v*A) = (I*T/v)/A by field_simp, div_le_div_iff_of_pos_right A0]
        exact (div_le_self (by positivity) v1).trans
          (mul_le_mul ub small.le T0.le (by positivity))
      have top : (C*√H+A/H^2)*H/A ≤ 3*C/√H := by
        have sp : 0 < √H := by positivity
        have hh : √H ≤ C*H := by
          have v' : √H ≤ H := by nlinarith only [Real.sq_sqrt H0.le,u]
          exact v'.trans (le_mul_of_one_le_left H0.le (by linarith))
        rw [div_le_div_iff₀ A0 sp]
        rw [add_mul,add_mul]
        have eq : C*√H*H*√H = C*(H^2) := by
          calc
            _ = C*(√H)^2*H := by ring
            _ = _ := by rw [Real.sq_sqrt H0.le]; ring
        rw [eq]
        have last : A/H^2 * H * √H ≤ A*C := by
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left hh A0.le]
        linarith only [last, mul_le_mul_of_nonneg_left A2 cp.le]
      have w : η^2 ≤ 1/4096 := by
        refine base.trans ((mul_le_mul_of_nonneg_left (div.trans top) (by positivity)).trans ?_)
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith only [km,u1, cp, mul_pos cp (sq_pos_of_pos hm)])
      have r : η ≤ 1/64 := by nlinarith only [w,sq_nonneg (η-1/64)]
      have p : η*(16*ε) ≤ 1/64 := (mul_le_of_le_one_right hp.le (by linarith)).trans r
      linarith only [mul_le_mul_of_nonneg_left p T0.le,small]
    · right
      have big := le_of_not_gt small
      have lt : log T ≤ v := by
        have hh := log_le_log T0 (show T ≤ 1+T by linarith)
        have h := le_div_self (log_nonneg (show 1 ≤ 1+T by linarith)) log2 log2'
        unfold v; linarith
      have ub : I ≤ C*v + A/T^2 := by
        rw [ident T T0]
        have h := log_le_self (show 0 ≤ A/T^2 by positivity)
        have hC : log (3/δ) ≤ log (3/δ)*v :=
          le_mul_of_one_le_right (by unfold C at hc; linarith) v1
        unfold C; linarith
      have basic : I*T/(v*A) ≤ C*T/A + 1/T := by
        calc
          _ ≤ (C*v+A/T^2)*T/(v*A) := by gcongr
          _ = C*T/A + 1/T/v := by field_simp
          _ ≤ _ := add_le_add le_rfl (div_le_self (by positivity) v1)
      have sq : γ^2 ≤ 6*C*N^2*T/H := by
        calc
          _ ≤ (N * √(2*I*H*T/(v*A)))^2 := pow_le_pow_left₀ hγ.le gcap _
          _ = 2*N^2*H*(I*T/(v*A)) := by
            rw [mul_pow,Real.sq_sqrt (by positivity)];ring
          _ ≤ 2*N^2*H*(C*T/A + 1/T) := by gcongr
          _ ≤ 2*N^2*H*(2*C*T/H^2 + C*T/H^2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply add_le_add
            · rw [div_le_div_iff₀ A0 (by positivity)]
              linarith only [mul_le_mul_of_nonneg_left A2 (show 0 ≤ C*T by positivity)]
            · rw [div_le_div_iff₀ T0 (by positivity)]
              have a := pow_le_pow_left₀ H0.le big 2
              nlinarith only [a,le_mul_of_one_le_left (sq_nonneg T) (show 1 ≤ C by linarith)]
          _ = _ := by field_simp; ring
      have ks : γ^2 ≤ T/64 := by
        apply sq.trans
        rw [div_le_iff₀ H0]
        have h : 384*C*N^2 ≤ H := by linarith [mul_nonneg cp.le (sq_nonneg N)]
        linarith only [mul_le_mul_of_nonneg_right h T0.le]
      refine ⟨?_,?_,?_⟩
      · have gs : g^2 ≤ T/64 := by
          unfold g; rcases le_total γ 1 with a|a
          · rw [max_eq_left a];linarith
          · rwa [max_eq_right a]
        have gp : 0 < g := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hlog := log_le_sub_one_of_pos (show 0 < 1+g by positivity)
        have clo := Nat.ceil_lt_add_one (show 0 ≤ 4*g*log (1+g) from
          mul_nonneg (by positivity) (log_nonneg (by linarith)))
        linarith [mul_le_mul_of_nonneg_left hlog gp.le]
      · have w : (η*(16*ε))^2 ≤ (H/2048)^2 := by
          rw [mul_pow]
          refine (mul_le_mul_of_nonneg_right
            (base.trans (mul_le_mul_of_nonneg_left basic (by positivity))) (sq_nonneg (16*ε))).trans ?_
          have hbud' : T * ε^2 ≤ c*H^2*A := (le_div_iff₀ (by positivity)).mp hbud
          have h1 : (C*T/A)*(16*ε)^2 ≤ 256*C*c*H^2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ A0]
            linarith only [mul_le_mul_of_nonneg_left hbud' cp.le]
          have h2 : (1/T)*(16*ε)^2 ≤ 1 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ T0]
            nlinarith only [hT,he,he']
          rw [mul_assoc,add_mul]
          apply (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 4*M^2)).trans
          have ciden : C*M^2*c = 1/34359738368 := by unfold c; field_simp
          have H2 : H ≤ H^2 := by nlinarith only [H1]
          linarith only [MA,km,HK,H2,sq_nonneg H, mul_nonneg cp.le (sq_nonneg M),congrArg (fun z : ℝ => z*H^2) ciden]
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp w
      · have hi : 8 ≤ exp (T/64) := by linarith [Real.add_one_le_exp (T/64)]
        rw [neg_div,exp_neg]
        linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8) hi,
          show 1/exp (T/64) = (exp (T/64))⁻¹ from one_div _]

  intro δ M N hhδ hδ' hm hn
  obtain ⟨c,H₀,hc,hH₀,hr⟩ := transfer δ M N hhδ hδ' hm hn
  refine ⟨c,H₀,hc,hH₀,?_⟩
  intro H T A ε η γ hH hA hT he he' hbud I v hη ηu hγ γu Δ
    Ω E S Policy B Ωf Ef Ed Bf Bn w hw hnorm z j i past P Q D hP hQ hQs hQz hD hDs
    uni allC hU hDu hC play n L other bpad hpad hinit hℓ q hs hl hi hd hmin gap
  have large : 4 ≤ H := by exact_mod_cast hH₀.trans hH
  have result := fixed H T η γ Δ large hT hη hγ (by unfold Δ; positivity) w hw hnorm
    z j i past P Q D hP hQ hQs hQz hD hDs uni allC hU hDu hC play n L other bpad hpad
    hinit hℓ hs hl hi hd hmin
  have lower (x : ℝ) (hx : 2*ε ≤ x) :
      (∑ ω, if x ≤ gap ω then w ω else 0) ≤ ∑ ω, if 2*ε ≤ gap ω then w ω else 0 := by
    apply sum_le_sum
    intro ω _
    split_ifs with a b b
    · exact le_rfl
    · exact (b (hx.trans a)).elim
    · exact hw ω
    · exact le_rfl
  rcases hr H A T ε η γ hH hA (by exact_mod_cast hT) he he' hbud hη ηu hγ γu with hp | ⟨hk,he2,pp⟩
  · exact le_trans (by norm_num : (3:ℝ)/4 ≤ 7/8)
      (le_trans (result.1 hp) (lower (Δ/2) (by unfold Δ; linarith only [he])))
  · exact le_trans pp (le_trans (result.2 hk he2) (lower (Δ/8) (by unfold Δ; linarith only [he])))

end AdaptiveFTRL.Foundations.Comb
