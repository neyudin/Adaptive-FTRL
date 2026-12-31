import Mathlib

namespace AdaptiveFTRL.Foundations.SameRule
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
open Finset Real
open scoped Classical

/- The two values of r index two games or two realized tapes. Fix one player.
   The chance laws, opponents and future observations need not agree. The
   rule in both runs selects its minimizer from the same observation space.
   For an unseen menu the plan splits the parent's realization mass equally.
   Agreement up to t in the private record therefore implies agreement at t
   in every coordinate, including on branches never traversed. -/
theorem result {D X E Names : Type} [Fintype D] [Fintype E]
    (T K : ℕ) (I m κ : ℝ)
    (own : D → X) (par : X → Option D) (dep : X → ℕ)
    (hpar : ∀ x e, par x = some e → dep (own e) < dep x)
    (name : D → Names) (key : E → Option D)
    (select : Set (Option Names × Finset Names) → ((Names → ℝ) → ℝ) → (Names → ℝ))
    (recSet : Bool → ℕ → Set X)
    (a : Bool → ℕ → Fin K → E) (z : Bool → ℕ → Fin K → ℝ)
    (plans : Bool → ℕ → D → ℝ) (n : Bool → ℕ → Fin K × E → ℝ) :
    let menu := fun x => univ.filter (fun e => own e = x)
    let base := fun (p : D → ℝ) x => (par x).elim (1:ℝ) p
    let form := fun x => ((par x).map name,(menu x).image name)
    let info := fun r t => form '' (recSet r t)
    let q := fun r t (e : Fin K × E) => (key e.2).elim (1:ℝ) (plans r t)
    let shift : ℝ := m / (3*m+2*T)
    let k := fun r h t => ((range t).image fun s => a r s h).card
    let scale := fun r h t => √((1+(k r h t:ℝ))/T)
    let b := fun r h t => 4*I + κ / scale r h t
    let g := fun r t (e : Fin K × E) => b r e.1 t / (m + n r t e)
    let inc := fun r t (e : Fin K × E) =>
      if a r t e.1 = e.2 then 1/(q r t e + g r t e) else 0
    let est := fun r t (e : Fin K × E) =>
      if e.2 = a r t e.1 then z r t e.1/(q r t e + g r t e) else 0
    let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
    let weight := fun r t (e : Fin K × E) =>
      scale r e.1 t * ((if 0 < n r t e then m else 0) + n r t e)
    let sparse := fun r t (x : Names → ℝ) => ∑ s ∈ range t, ∑ e : Fin K × E
        with ∃ j < s+1, a r j e.1 = e.2,
      let y := (key e.2).elim (1:ℝ) (fun d => x (name d))
      y * est r s e + (weight r (s+1) e-weight r s e)*B y (q r s e)
    (∀ r e, n r 0 e = 0) →
    (∀ r t, t < T → ∀ e, n r (t+1) e = n r t e + inc r t e) →
    (∀ r t, t ≤ T →
      let v := select (info r t) (sparse r t)
      (∀ e, own e ∈ recSet r t → plans r t e = v (name e)) ∧
      (∀ e, own e ∉ recSet r t →
        plans r t e = base (plans r t) (own e) / (menu (own e)).card)) →
    ∀ t ≤ T, (∀ s ≤ t, recSet false s = recSet true s) →
      (∀ s < t, ∀ h, a false s h = a true s h) →
      (∀ s < t, ∀ h, z false s h = z true s h) →
      (∀ s ≤ t, plans false s = plans true s ∧ n false s = n true s ∧ q false s = q true s) ∧
      (∑ j : Fin t, (t:ℝ)⁻¹ • plans false j.val) =
        ∑ j : Fin t, (t:ℝ)⁻¹ • plans true j.val := by
  intro menu base form info q shift k scale b g inc est B weight sparse
    start step update t ht sets actions losses
  have sk (s : ℕ) (hs : s ≤ t) (h) : scale false h s = scale true h s := by
    have e : (range s).image (fun j => a false j h) =
        (range s).image (fun j => a true j h) :=
      image_congr (fun j hj => actions j ((mem_range.mp hj).trans_le hs) h)
    unfold scale k
    rw [e]
  have unseen (j : ℕ) (hj : j ≤ t) (obj : sparse false j = sparse true j) :
      plans false j = plans true j := by
    have infoEq : info false j = info true j := by
      unfold info
      rw [sets j hj]
    obtain ⟨observed₀,other₀⟩ := update false j (hj.trans ht)
    obtain ⟨observed₁,other₁⟩ := update true j (hj.trans ht)
    have byDepth (d : ℕ) : ∀ e, dep (own e) < d → plans false j e = plans true j e := by
      induction d with
      | zero => intro e he; exact False.elim (Nat.not_lt_zero _ he)
      | succ d ih =>
        intro e he
        by_cases f : own e ∈ recSet false j
        · have g' : own e ∈ recSet true j := (sets j hj) ▸ f
          rw [observed₀ e f,observed₁ e g',infoEq,obj]
        · have g' : own e ∉ recSet true j := (sets j hj) ▸ f
          rw [other₀ e f,other₁ e g']
          unfold base
          cases h : par (own e) with
          | none => rfl
          | some p =>
            have prev := ih p ((hpar (own e) p h).trans_le (Nat.le_of_lt_succ he))
            simp only [Option.elim_some,prev]
    funext e
    exact byDepth _ e (Nat.lt_succ_self _)
  have both (s : ℕ) (hs : s ≤ t) :
      plans false s = plans true s ∧ n false s = n true s ∧ q false s = q true s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      have prior (j : ℕ) (hj : j < s) := ih j hj (hj.le.trans hs)
      have geq (j : ℕ) (hj : j < s) (e) : g false j e = g true j e := by
        unfold g b
        rw [sk j (hj.le.trans hs), (prior j hj).2.1]
      have ne (j : ℕ) (hj : j ≤ s) : n false j = n true j := by
        cases j with
        | zero =>
          funext e
          rw [start,start]
        | succ j =>
          have jl : j < t := Nat.lt_of_succ_le (hj.trans hs)
          have je : j < T := jl.trans_le ht
          have js : j < s := hj
          funext e
          rw [step false j je,step true j je,(prior j js).2.1]
          unfold inc
          rw [actions j jl,geq j js,(prior j js).2.2]
      have weq (j : ℕ) (hj : j ≤ s) (e) : weight false j e = weight true j e := by
        unfold weight
        rw [sk j (hj.trans hs),ne j hj]
      have obj : sparse false s = sparse true s := by
        funext x
        unfold sparse
        apply sum_congr rfl
        intro j hj
        have jl := mem_range.mp hj
        have jt := jl.trans_le hs
        have setEq : (univ.filter fun e : Fin K × E => ∃ u < j+1, a false u e.1 = e.2) =
            (univ.filter fun e : Fin K × E => ∃ u < j+1, a true u e.1 = e.2) := by
          ext e
          simp only [mem_filter,mem_univ,true_and]
          constructor
          · rintro ⟨u,hu,eq⟩
            exact ⟨u,hu,(actions u ((Nat.le_of_lt_succ hu).trans_lt jt) e.1).symm.trans eq⟩
          · rintro ⟨u,hu,eq⟩
            exact ⟨u,hu,(actions u ((Nat.le_of_lt_succ hu).trans_lt jt) e.1).trans eq⟩
        apply sum_congr setEq
        intro e _
        have ee : est false j e = est true j e := by
          unfold est
          rw [actions j jt,losses j jt,geq j jl,(prior j jl).2.2]
        rw [ee,weq (j+1) jl,weq j jl.le,(prior j jl).2.2]
      have pv := unseen s hs obj
      refine ⟨pv,ne s le_rfl,?_⟩
      funext e
      unfold q
      rw [pv]
  refine ⟨both,?_⟩
  apply sum_congr rfl
  intro j _
  rw [(both j.val j.isLt.le).1]

end AdaptiveFTRL.Foundations.SameRule
