import Mathlib

namespace AdaptiveFTRL.Foundations.SeparationRun
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8500
open Finset Real
open scoped Classical

/- Theorems 6 and 20 on the deterministic chain with padding.
   The antecedent is verbatim the statement checked in Comb.lean.
   We choose common constants before H, A and T, construct the plan maps,
   the static minimization rule and the full adaptive trajectory law.
   Other descendant weights and the nonnegative weight on the padded
   terminal menu may be arbitrary functions of previous observations.
   The bounds hold for each minimizing selector, including ties. -/
theorem result (comb :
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
    3/4 ≤ ∑ ω, if 2*ε ≤ gap ω then w ω else 0))
  (δ M N : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hM : 0 < M) (hN : 0 < N) :
  ∃ c H₀ : ℝ, 0 < c ∧ 4 ≤ H₀ ∧
  ∀ (n A T : ℕ) (η γ Δ : ℝ) (hn : 1 ≤ n) (_hH : 4 ≤ n+1) (_hT : 1 ≤ T)
    (_he : 0 < η) (_hg : 0 < γ) (_hd : 0 < Δ),
    let H := n+1
    let A₀ := H*(H+3)/2
    A₀ ≤ A →
    let B := Fin (1+(A-A₀))
    let Policy := (Fin H → Set.Icc (0:ℝ) 1) × ↥(stdSimplex ℝ B)
    let E := Option (B ⊕ Fin n)
    let z : E := none
    let j : E := some (.inr ⟨n-1,Nat.sub_lt hn Nat.one_pos⟩)
    let P := fun (σ : Policy) (h : ℕ) => if hh : h < H then (σ.1 ⟨h,hh⟩).val else (1:ℝ)
    let D := fun (σ : Policy) (b : B) => σ.2.val b
    let reach := fun (σ : Policy) (h : ℕ) => ∏ a ∈ range h, P σ a
    let Q : Policy → E → ℝ := fun σ e =>
        e.elim (reach σ H) (Sum.elim (fun b => (1-P σ 0) * D σ b)
          (fun l : Fin n => reach σ (l.val+1) * (1-P σ (l.val+1))))
    let F := fun (L : E → ℝ) (β : ℕ → ℝ) (bpad : ℝ) (σ : Policy) =>
      (∑ e, Q σ e * L e) +
      (1-P σ 0) * bpad * (∑ b, D σ b * log (Fintype.card B * D σ b)) +
      (∑ h ∈ range H, (∏ a ∈ range h, P σ a) * β h *
        (P σ h * log (2*P σ h) + (1-P σ h)*log (2*(1-P σ h))))
    let prior := ∑ h ∈ range n, Fintype.card (Fin 2 ⊕ Fin h)
    prior + Fintype.card E = A ∧
    (∃ best : (E → ℝ) → (ℕ → ℝ) → ℝ → Policy, ∀ L β b σ, F L β b (best L β b) ≤ F L β b σ) ∧
    ∀ (best : (E → ℝ) → (ℕ → ℝ) → ℝ → Policy)
      (_ : ∀ L β b σ, F L β b (best L β b) ≤ F L β b σ)
      (other : ℕ → (Fin T → Option E) → ℕ → ℝ)
      (pad : ℕ → (Fin T → Option E) → ℝ) (_ : ∀ t σ, 0 ≤ pad t σ),
    let Tape := Fin T → E
    let past := fun t (x : Tape) j => if j.val < t then some (x j) else none
    let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else z
    let State := (E → ℝ) × (E → ℝ)
    let β := fun (t : ℕ) σ (s : State) h => (1 + max (other t σ h) ((s.1 z + s.1 j)/2)) / η
    let chosen := fun t σ (s : State) => best s.2 (β t σ s) (pad t σ)
    let step := fun t σ (e : E) (s : State) =>
      let q := Q (chosen t σ s)
      ((fun k => s.1 k + if e = k then 1 / (q k + γ/(1+s.1 k)) else 0),
       (fun k => s.2 k + if e = k then (if k = z then 0 else Δ) / (q k + γ/(1+s.1 k)) else 0))
    let state := fun t (x : Tape) => Nat.rec (motive := fun _ => State) (0,0)
        (fun r s => step r (past r x) (draw r x) s) t
    let play := fun t x => chosen t (past t x) (state t x)
    let q := fun t x => Q (play t x)
    let wt := fun n (x : Tape) => ∏ t ∈ range n, q t x (draw t x)
    let gap := fun x => Δ * (1 - (∑ t ∈ range T, q t x z) / T)
        - sInf (Set.range fun σ => Δ * (1 - Q σ z))
    let g := max 1 γ
    let k := ⌈4*g*log (1+g)⌉₊
    (∀ x, 0 ≤ wt T x) ∧ (∑ x, wt T x = 1) ∧
    ((T:ℝ)*η*Δ ≤ H/64 → (7:ℝ)/8 ≤ ∑ x, if Δ/2 ≤ gap x then wt T x else 0) ∧
    ((k:ℝ) ≤ T/8 → η*Δ ≤ H/2048 →
        7/8 - exp (-(T:ℝ)/64) ≤ ∑ x, if Δ/8 ≤ gap x then wt T x else 0) ∧
    (∀ ε : ℝ, H₀ ≤ H → 0 < ε → ε ≤ 1/16 → (T:ℝ) ≤ c*H^2*A/ε^2 →
      let I := log (3*(A:ℝ)*T/δ)
      let v := 1 + log (1+(T:ℝ)) / log 2
      η ≤ M * (2 * √(I*T/(v*A))) → γ ≤ N * √(2*I*H*T/(v*A)) →
      Δ = 16 * ε → 3/4 ≤ ∑ x, if 2*ε ≤ gap x then wt T x else 0) := by
  obtain ⟨c,H₀,hc,h₀,retune⟩ := comb.2 δ M N hδ hδ' hM hN
  refine ⟨c,H₀,hc,h₀,?_⟩
  have models {B : Type} [Fintype B] [Nonempty B] (n : ℕ) (hn : 1 ≤ n) :
      let H := n+1
      let Policy := (Fin H → Set.Icc (0:ℝ) 1) × ↥(stdSimplex ℝ B)
      let E := Option (B ⊕ Fin n)
      let z : E := none
      let j : E := some (.inr ⟨n-1,Nat.sub_lt hn Nat.one_pos⟩)
      let P := fun (σ : Policy) (h : ℕ) => if hh : h < H then (σ.1 ⟨h,hh⟩).val else (1:ℝ)
      let D := fun (σ : Policy) (b : B) => σ.2.val b
      let reach := fun (σ : Policy) (h : ℕ) => ∏ a ∈ range h, P σ a
      let Q : Policy → E → ℝ := fun σ e =>
        e.elim (reach σ H) (Sum.elim (fun b => (1-P σ 0) * D σ b)
          (fun l : Fin n => reach σ (l.val+1) * (1-P σ (l.val+1))))
      let F := fun (L : E → ℝ) (β : ℕ → ℝ) (bpad : ℝ) (σ : Policy) =>
        (∑ e, Q σ e * L e) +
        (1-P σ 0) * bpad * (∑ b, D σ b * log (Fintype.card B * D σ b)) +
        (∑ h ∈ range H, (∏ a ∈ range h, P σ a) * β h *
          (P σ h * log (2*P σ h) + (1-P σ h)*log (2*(1-P σ h))))
      let prior := ∑ h ∈ range n, Fintype.card (Fin 2 ⊕ Fin h)
      let A₀ := H*(H+3)/2
      (Fintype.card E = H + Fintype.card B) ∧
      (prior + Fintype.card E = A₀ + (Fintype.card B - 1)) ∧
      (∀ A : ℕ, A₀ ≤ A →
        prior + Fintype.card (Option (Fin (1+(A-A₀)) ⊕ Fin n)) = A) ∧
      z ≠ j ∧
      (∀ σ h, h < H → P σ h ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ σ e, Q σ e ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ σ, ∑ e, Q σ e = 1) ∧
      (∀ σ, Q σ z = ∏ h ∈ range H, P σ h) ∧
      (∀ σ, Q σ j = reach σ n * (1-P σ n)) ∧
      (∀ σ, Q σ z + Q σ j = reach σ n) ∧
      (∀ σ b, 0 ≤ D σ b) ∧
      (∀ σ, ∑ b, D σ b = 1) ∧
      (∀ σ, ∑ b, Q σ (some (.inl b)) = 1-P σ 0) ∧
      (∀ σ (Δ : ℝ), (∑ e, Q σ e * (if e = z then 0 else Δ)) = Δ * (1-Q σ z)) ∧
      (∃ uni allC : Policy,
        (∀ h < H, P uni h = 1/2) ∧ (∀ b, D uni b = 1 / Fintype.card B) ∧
        (∀ h < H, P allC h = 1) ∧ Q uni z = (1/2)^H ∧ Q allC z = 1) ∧
      (∀ L β bpad, Continuous (F L β bpad)) ∧
      ∃ minimize : (E → ℝ) → (ℕ → ℝ) → ℝ → Policy,
        ∀ L β bpad σ, F L β bpad (minimize L β bpad) ≤ F L β bpad σ := by
    clear comb retune hδ hδ' hM hN hc h₀
    intro H Policy E z j P D reach Q F prior A₀
    have cardB : 0 < Fintype.card B := Fintype.card_pos
    have cardR : (0:ℝ) < Fintype.card B := by exact_mod_cast cardB
    have cardE : Fintype.card E = H + Fintype.card B := by
      simp only [E,H,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
      omega
    have twice (k : ℕ) : 2 * ((∑ h ∈ range k, (2+h)) + (k+1) + 1) = (k+1)*(k+1+3) := by
      induction k with
      | zero => norm_num
      | succ k ih => rw [sum_range_succ]; nlinarith only [ih]
    have baseCount : A₀ = prior + H + 1 := by
      simp only [prior,H,A₀,Fintype.card_sum,Fintype.card_fin]
      rw [← twice]
      omega
    refine ⟨cardE,?_,?_,by simp [z,j],?_⟩
    · omega
    · intro A hA
      simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
      unfold H at baseCount
      omega
    have hp (σ : Policy) (h) : P σ h ∈ Set.Icc (0:ℝ) 1 := by
      unfold P
      split
      · exact (σ.1 _).property
      · exact ⟨zero_le_one,le_rfl⟩
    have hd (σ : Policy) (b) : 0 ≤ D σ b := σ.2.property.1 b
    have hdSum (σ : Policy) : ∑ b, D σ b = 1 := σ.2.property.2
    have pad (σ : Policy) : ∑ b, Q σ (some (.inl b)) = 1-P σ 0 := by
      change (∑ b, (1-P σ 0) * D σ b) = _
      rw [← mul_sum,hdSum,mul_one]
    have step (σ : Policy) (h) : reach σ (h+1) = reach σ h * P σ h :=
      prod_range_succ _ _
    have hreach (σ : Policy) (h) : 0 ≤ reach σ h :=
      prod_nonneg fun a _ => (hp σ a).1
    have nonneg (σ : Policy) (e : E) : 0 ≤ Q σ e := by
      rcases e with _ | (b | i)
      · exact hreach σ H
      · exact mul_nonneg (sub_nonneg.mpr (hp σ 0).2) (hd σ b)
      · exact mul_nonneg (hreach σ (i.val+1)) (sub_nonneg.mpr (hp σ _).2)
    have total (σ : Policy) : ∑ e, Q σ e = 1 := by
      have telescoping :
          (∑ i ∈ range n, reach σ (i+1) * (1-P σ (i+1))) = reach σ 1 - reach σ H := by
        calc
          _ = ∑ i ∈ range n, (reach σ (i+1) - reach σ (i+1+1)) := by
            apply sum_congr rfl
            intro i _
            rw [step σ (i+1)]
            ring
          _ = _ := sum_range_sub' (fun i => reach σ (i+1)) n
      change (∑ e : Option (B ⊕ Fin n), Q σ e) = 1
      rw [Fintype.sum_option,Fintype.sum_sum_type]
      change reach σ H + ((∑ b, Q σ (some (.inl b))) +
        ∑ i : Fin n, reach σ (i.val+1) * (1-P σ (i.val+1))) = 1
      rw [pad,Fin.sum_univ_eq_sum_range (fun i => reach σ (i+1) * (1-P σ (i+1))) n,
        telescoping,show reach σ 1 = P σ 0 by simp [reach]]
      ring
    have qlast (σ : Policy) : Q σ j = reach σ n * (1-P σ n) := by
      change reach σ (n-1+1) * (1-P σ (n-1+1)) = _
      rw [Nat.sub_add_cancel hn]
    refine ⟨fun σ h _ => hp σ h,?_,total,fun _ => rfl,qlast,?_,hd,hdSum,pad,?_,?_⟩
    · intro σ e
      exact mem_Icc_of_mem_stdSimplex (show Q σ ∈ stdSimplex ℝ E from ⟨nonneg σ,total σ⟩) e
    · intro σ
      rw [qlast]
      change reach σ (n+1) + _ = _
      rw [step]
      ring
    · intro σ Δ
      calc
        _ = ∑ e, (Q σ e * Δ - if e = z then Q σ e * Δ else 0) := by
          apply sum_congr rfl
          intro e _
          split <;> simp
        _ = _ := by
          rw [sum_sub_distrib,← sum_mul,total,sum_ite_eq',if_pos (mem_univ z)]
          ring
    let uniform : ↥(stdSimplex ℝ B) := ⟨fun _ => 1 / Fintype.card B,
      fun _ => (one_div_pos.mpr cardR).le,by
        rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self cardR.ne']⟩
    let uni : Policy := (fun _ => ⟨1/2, by norm_num⟩, uniform)
    let allC : Policy := (fun _ => ⟨1,zero_le_one,le_rfl⟩, uniform)
    have pu (h) (hh : h < H) : P uni h = 1/2 := by simp only [P,hh,dif_pos,uni]
    have pc (h) (hh : h < H) : P allC h = 1 := by simp only [P,hh,dif_pos,allC]
    refine ⟨⟨uni,allC,pu,fun _ => rfl,pc,?_,?_⟩,?_⟩
    · change (∏ h ∈ range H, P uni h) = _
      rw [prod_congr rfl (fun h hh => pu h (mem_range.mp hh)),prod_const,card_range]
    · exact prod_eq_one (fun a ha => pc a (mem_range.mp ha))
    have cp (h) : Continuous (fun σ => P σ h) := by
      unfold P
      by_cases hh : h < H
      · simp only [dif_pos hh]
        exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)
      · simp only [dif_neg hh]
        exact continuous_const
    have cd (b) : Continuous (fun σ => D σ b) :=
      (continuous_apply b).comp (continuous_subtype_val.comp continuous_snd)
    have cr (h) : Continuous (fun σ => reach σ h) :=
      continuous_finsetProd _ (fun a _ => cp a)
    have cq (e : E) : Continuous (fun σ => Q σ e) := by
      rcases e with _ | (b | i)
      · exact cr H
      · exact (continuous_const.sub (cp 0)).mul (cd b)
      · exact (cr (i.val+1)).mul (continuous_const.sub (cp _))
    have entropy (f : Policy → ℝ) (hf : Continuous f) (c : ℝ) (hc : 0 < c) :
        Continuous (fun σ => f σ * log (c * f σ)) := by
      have sc : Continuous (fun σ => c * f σ) := continuous_const.mul hf
      have eq : (fun σ => f σ * log (c * f σ)) =
          fun σ => (c * f σ) * log (c * f σ) / c := by
        funext σ
        rw [mul_assoc,mul_div_cancel_left₀ _ hc.ne']
      rw [eq]
      exact (Real.continuous_mul_log.comp sc).div_const c
    have cont (L β bpad) : Continuous (F L β bpad) := by
      unfold F
      refine Continuous.add (Continuous.add ?_ ?_) ?_
      · exact continuous_finsetSum _ (fun e _ => (cq e).mul continuous_const)
      · exact ((continuous_const.sub (cp 0)).mul continuous_const).mul
          (continuous_finsetSum _ (fun b _ => entropy _ (cd b) _ cardR))
      · exact continuous_finsetSum _ (fun h _ => ((cr h).mul continuous_const).mul
          ((entropy _ (cp h) 2 (by norm_num)).add
          (entropy _ (continuous_const.sub (cp h)) 2 (by norm_num))))
    have existsMin (L β bpad) : ∃ x, ∀ σ, F L β bpad x ≤ F L β bpad σ := by
      obtain ⟨x,_,opt⟩ := isCompact_univ.exists_isMinOn ⟨uni,Set.mem_univ _⟩
        (cont L β bpad).continuousOn
      exact ⟨x,fun _ => opt (Set.mem_univ _)⟩
    choose minimize opt using existsMin
    exact ⟨cont,minimize,opt⟩

  have run {E Policy B : Type} [Fintype E] [DecidableEq E] [Fintype B] [Nonempty B]
    (H T : ℕ) (η γ Δ : ℝ) (hH : 4 ≤ H) (hT : 1 ≤ T)
    (he : 0 < η) (hg : 0 < γ) (hd : 0 < Δ)
    (z j : E)
      (P : Policy → ℕ → ℝ) (Q : Policy → E → ℝ) (D : Policy → B → ℝ)
      (_hP : ∀ σ h, h < H → P σ h ∈ Set.Icc (0:ℝ) 1)
      (_hQ : ∀ σ e, Q σ e ∈ Set.Icc (0:ℝ) 1)
      (_hQs : ∀ σ, ∑ e, Q σ e = 1)
      (_hQz : ∀ σ, Q σ z = ∏ h ∈ range H, P σ h)
      (_hD : ∀ σ b, 0 ≤ D σ b) (_hDs : ∀ σ, ∑ b, D σ b = 1)
      (uni allC : Policy) (_hU : ∀ h < H, P uni h = 1/2)
      (_hDu : ∀ b, D uni b = 1 / Fintype.card B)
      (_hC : ∀ h < H, P allC h = 1)
    (best : (E → ℝ) → (ℕ → ℝ) → ℝ → Policy)
    (optimal : ∀ (ℓ : E → ℝ) (β : ℕ → ℝ) (bpad : ℝ),
        let F := fun σ =>
          (∑ e, Q σ e * ℓ e) +
          (1-P σ 0) * bpad * (∑ b, D σ b * log (Fintype.card B * D σ b)) +
          (∑ h ∈ range H, (∏ a ∈ range h, P σ a) * β h *
            (P σ h * log (2*P σ h) + (1-P σ h)*log (2*(1-P σ h))))
        ∀ σ, F (best ℓ β bpad) ≤ F σ)
    (other : ℕ → (Fin T → Option E) → ℕ → ℝ)
    (pad : ℕ → (Fin T → Option E) → ℝ) (padpos : ∀ t σ, 0 ≤ pad t σ) :
    let Tape := Fin T → E
    let past := fun t (x : Tape) j => if j.val < t then some (x j) else none
    let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else z
    let State := (E → ℝ) × (E → ℝ)
    let β := fun (t : ℕ) σ (s : State) h => (1 + max (other t σ h) ((s.1 z + s.1 j)/2)) / η
    let chosen := fun t σ (s : State) => best s.2 (β t σ s) (pad t σ)
    let step := fun t σ (e : E) (s : State) =>
      let q := Q (chosen t σ s)
      ((fun k => s.1 k + if e = k then 1 / (q k + γ/(1+s.1 k)) else 0),
       (fun k => s.2 k + if e = k then (if k = z then 0 else Δ) / (q k + γ/(1+s.1 k)) else 0))
    let state := fun t (x : Tape) => Nat.rec (motive := fun _ => State) (0,0)
        (fun r s => step r (past r x) (draw r x) s) t
    let play := fun t x => chosen t (past t x) (state t x)
    let q := fun t x => Q (play t x)
    let wt := fun n (x : Tape) => ∏ t ∈ range n, q t x (draw t x)
    let gap := fun x => Δ * (1 - (∑ t ∈ range T, q t x z) / T)
        - sInf (Set.range fun σ => Δ * (1 - Q σ z))
    let g := max 1 γ
    let k := ⌈4*g*log (1+g)⌉₊
    (∀ x, 0 ≤ wt T x) ∧ (∑ x, wt T x = 1) ∧
    ((T:ℝ)*η*Δ ≤ H/64 → (7:ℝ)/8 ≤ ∑ x, if Δ/2 ≤ gap x then wt T x else 0) ∧
    ((k:ℝ) ≤ T/8 → η*Δ ≤ H/2048 →
        7/8 - exp (-(T:ℝ)/64) ≤ ∑ x, if Δ/8 ≤ gap x then wt T x else 0) ∧
    (∀ (A ε : ℝ), H₀ ≤ H →
        (H:ℝ)*(H+3)/2 ≤ A → 0 < ε → ε ≤ 1/16 → (T:ℝ) ≤ c*H^2*A/ε^2 →
        let I := log (3*A*T/δ)
        let v := 1 + log (1+(T:ℝ)) / log 2
        η ≤ M * (2 * √(I*T/(v*A))) → γ ≤ N * √(2*I*H*T/(v*A)) →
        Δ = 16 * ε → 3/4 ≤ ∑ x, if 2*ε ≤ gap x then wt T x else 0) := by
    intro Tape past draw State β chosen step state play q wt gap g k
    have : Nonempty E := ⟨z⟩
    let n := fun t x => (state t x).1
    let L := fun t x => (state t x).2
    have agree (t : ℕ) (x y : Tape) (h : past t x = past t y) :
        ∀ a ≤ t, q a x = q a y ∧ n a x = n a y := by
      have old (r) (hr : r ≤ t) : past r x = past r y := by
        funext a
        by_cases ha : a.val < r
        · simpa only [past,ha,ha.trans_le hr,if_true] using congrFun h a
        · simp only [past,ha,if_false]
      have samedraw (r) (hr : r < t) : draw r x = draw r y := by
        unfold draw
        split
        · rename_i hrt
          exact Option.some.inj (by simpa only [past,hr,if_true] using congrFun h ⟨r,hrt⟩)
        · rfl
      have eq (a : ℕ) (ha : a ≤ t) : state a x = state a y := by
        induction a with
        | zero => rfl
        | succ a ih =>
          change step a (past a x) (draw a x) (state a x) = step a (past a y) (draw a y) (state a y)
          rw [old a (by omega), samedraw a ha, ih (by omega)]
      intro a ha
      unfold q play n
      rw [eq a ha,old a ha]
      exact ⟨rfl,rfl⟩
    have ps (t) (_ : t < T) (x) : ∑ e, q t x e = 1 := _hQs _
    have pos (x : Tape) : 0 ≤ wt T x := prod_nonneg (fun t _ => (_hQ _ _).1)
    let C := (Fintype.card E : ℝ)
    have cp : 0 < C := by unfold C; exact_mod_cast (Fintype.card_pos (α:=E))
    let rep := fun (t : Fin T) (x : Tape) (y : E) => Function.update x t y
    have old (t : Fin T) (x : Tape) (y) (r : ℕ) (le : r ≤ t.val) :
        past r (rep t x y) = past r x := by
      funext j
      by_cases h : j.val < r
      · have ne : j ≠ t := fun jt => by rw [jt] at h; omega
        simp only [past,rep,Function.update_apply,ne,if_false]
      · simp [past,h]
    have before (t : Fin T) (x : Tape) (y) (r : ℕ) (lt : r < t.val) :
        draw r (rep t x y) = draw r x := by
      have hr : r < T := lt.trans t.isLt
      have ne : (⟨r,hr⟩:Fin T) ≠ t := fun eq => by
        have e : r = t.val := congrArg Fin.val eq
        omega
      simp [draw,hr,rep,ne]
    have frozenQ (t : Fin T) (x : Tape) (y) (r) (le : r ≤ t.val) :
        q r (rep t x y) = q r x := by
      exact (agree r (rep t x y) x (old t x y r le) r le_rfl).1
    have frozen (t : Fin T) (x : Tape) (y) :
        wt t.val (rep t x y) = wt t.val x := by
      apply prod_congr rfl
      intro r hr
      rw [frozenQ t x y r (mem_range.mp hr).le,before t x y r (mem_range.mp hr)]
    have now (t : Fin T) (x : Tape) (y) : draw t.val (rep t x y) = y := by
      simp [draw,t.isLt,rep]
    have exchange (t : Fin T) (f : Tape → ℝ) :
        C * ∑ x, f x = ∑ x, ∑ y : E, f (rep t x y) := by
      let g := fun p : Tape × E => (rep t p.1 p.2, p.1 t)
      have inv : Function.Involutive g := by
        rintro ⟨x,y⟩
        simp [g,rep]
      have eq := Fintype.sum_equiv (inv.toPerm g) (fun p => f (rep t p.1 p.2))
        (fun p => f p.1) (fun _ => rfl)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
      simpa only [C,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using eq.symm
    have one (t : Fin T) (f : Tape → ℝ) :
        C * ∑ x, wt (t.val+1) x * f x =
          ∑ x, wt t.val x * ∑ y, q t.val x y * f (rep t x y) := by
      rw [exchange t]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      have upd (u : Tape) : wt (t.val+1) u = wt t.val u * q t.val u (draw t.val u) :=
        prod_range_succ _ _
      rw [upd,frozen,frozenQ t x y _ le_rfl,now,mul_assoc]
    have projection (s : ℕ) (hs : s ≤ T) (f : Tape → ℝ)
        (hp : ∀ j : Fin T, s ≤ j.val → ∀ x y, f (rep j x y) = f x) :
        C^(T-s) * ∑ x, wt T x * f x = ∑ x, wt s x * f x := by
      have pastOnly (t : Fin T) (le : s ≤ t.val) :
          C * ∑ x, wt (t.val+1) x * f x = ∑ x, wt t.val x * f x := by
        rw [one t f]
        refine sum_congr rfl fun x _ => ?_
        simp only [hp t le,← sum_mul,ps _ t.isLt,one_mul]
      have aux (n) (hn : s ≤ n) (hu : n ≤ T) :
          C^(n-s) * ∑ x, wt n x * f x = ∑ x, wt s x * f x := by
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ n le ih =>
          rw [show n+1-s=n-s+1 by omega, pow_succ,mul_assoc]
          exact (congrArg (C^(n-s)*·) (pastOnly ⟨n,hu⟩ le)).trans (ih (by omega))
      exact aux T hs le_rfl
    have full : (∑ x, wt T x) = 1 := by
      have id := projection 0 (Nat.zero_le T) (fun _ => 1) (fun _ _ _ _ => rfl)
      apply mul_left_cancel₀ (pow_pos cp T).ne'
      have raw (x) : wt 0 x = 1 := by simp [wt]
      simpa only [Nat.sub_zero,mul_one,raw,sum_const,card_univ,nsmul_eq_mul,Tape,
         Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,C] using id
    have cond (t : ℕ) (ht : t < T) (e : E) (f : Tape → ℝ)
        (pred : ∀ x y, past t x = past t y → f x = f y) :
        ∑ x, wt T x * (if draw t x = e then f x else 0) = ∑ x, wt T x * (f x * q t x e) := by
      let i : Fin T := ⟨t,ht⟩
      let u := fun x => if draw t x = e then f x else 0
      let v := fun x => f x * q t x e
      have keep (r : Fin T) (le : t ≤ r.val) (x y) : f (rep r x y) = f x :=
        pred _ _ (old r x y t le)
      have first := projection (t+1) ht u (by
        intro r le x y
        unfold u
        rw [before r x y t le,keep r (by omega)])
      have second := projection (t+1) ht v (by
        intro r le x y
        unfold v
        rw [keep r (by omega),frozenQ r x y t (by omega)])
      apply mul_left_cancel₀ (pow_pos cp (T-(t+1))).ne'
      refine first.trans (Eq.trans ?_ second.symm)
      apply mul_left_cancel₀ cp.ne'
      refine (one i u).trans (Eq.trans ?_ (one i v).symm)
      refine sum_congr rfl fun x _ => ?_
      have now' (y) : draw t (rep i x y) = y := now i x y
      have eq (y) : f (rep i x y) = f x := keep i le_rfl x y
      have eq' (y) : q t (rep i x y) = q t x := frozenQ i x y t le_rfl
      change wt t x * ∑ y, q t x y * u (rep i x y) = wt t x * ∑ y, q t x y * v (rep i x y)
      simp only [u,v,eq,eq',now',← sum_mul,ps t ht,one_mul,mul_ite,mul_zero,
        sum_ite_eq',mem_univ,if_true]
      ring
    have predictable (t) (ht : t < T) (x y) (h : past t x = past t y) :
        (∀ a ≤ t, q a x = q a y ∧ n a x = n a y) ∧ (∀ a < t, draw a x = draw a y) := by
      refine ⟨agree t x y h,?_⟩
      intro a ha
      have lt := ha.trans ht
      simpa only [past,ha,if_true,Option.some.injEq,draw,lt,dif_pos] using congrFun h ⟨a,lt⟩
    have fxd := comb.1 H T η γ Δ hH hT he hg hd (wt T) pos full z j draw past P Q D _hP _hQ _hQs
      _hQz _hD _hDs uni allC _hU _hDu _hC play n L (fun t x => other t (past t x))
      (fun t x => pad t (past t x)) (fun t _ x => padpos _ _) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) predictable cond
      (fun t _ x => optimal (L t x) (β t (past t x) (state t x)) _)
    refine ⟨pos,full,fxd.1,fxd.2,?_⟩
    intro A ε big amin hε hε' small I v eta gamma scale
    have path := retune H T A ε η γ big amin hT hε hε' small he eta hg gamma
      (wt T) pos full z j draw past P Q D _hP _hQ _hQs _hQz _hD _hDs uni allC _hU _hDu _hC
      play n L (fun t x => other t (past t x)) (fun t x => pad t (past t x))
      (fun t _ x => padpos _ _) (fun _ _ => rfl) (fun _ _ => rfl)
    have update (t) (_ : t < T) (x e) : L (t+1) x e = L t x e +
        if draw t x = e then (if e = z then 0 else 16*ε) / (q t x e + γ/(1+n t x e)) else 0 := by
      rw [← scale]
    have law := path (fun _ _ _ _ => rfl) update predictable cond
      (fun t _ x => optimal (L t x) (β t (past t x) (state t x)) _)
    unfold gap
    rw [scale]
    exact law
  intro n A T η γ Δ hn hH hT he hg hd H A₀ cap B Policy E z j P D reach Q F prior
  have : Nonempty B := ⟨⟨0,by omega⟩⟩
  obtain ⟨_,_,count,_,hP,hQ,hQs,hQz,_,_,hD,hDs,_,_,⟨uni,allC,hU,hDu,hC,_⟩,_,minimize⟩ :=
    models (B:=B) n hn
  refine ⟨count A cap,minimize,?_⟩
  intro best opt other pad hp
  obtain ⟨pos,norm,low,high,uniform⟩ := run H T η γ Δ hH hT he hg hd z j P Q D hP hQ hQs hQz hD hDs
    uni allC hU hDu hC best opt other pad hp
  refine ⟨pos,norm,low,high,?_⟩
  intro ε big hε hε' small
  have hm : (H:ℝ)*(H+3)/2 ≤ A := by
    have two (k : ℕ) : 2 * ((∑ h ∈ range k, (2+h)) + (k+1) + 1) = (k+1)*(k+1+3) := by
      induction k with
      | zero => norm_num
      | succ k ih => rw [sum_range_succ]; nlinarith only [ih]
    have mul : H*(H+3) = 2*A₀ := by
      unfold A₀ H
      rw [← two n]
      omega
    have m : (H:ℝ)*(H+3) = 2*A₀ := by exact_mod_cast mul
    rw [m,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast cap
  exact uniform A ε big hm hε hε' small

end AdaptiveFTRL.Foundations.SeparationRun
