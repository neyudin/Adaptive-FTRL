import Mathlib

namespace AdaptiveFTRL.Foundations.PolicyExistence
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8000
open Finset Real
open scoped Classical

/- One player's update on the retained depths. A private observation
   consists of the sampled label and loss at each retained depth.
   The same choice of minimizer is used whenever the objective is the
   same. The recursion below computes the counts and the objective
   together, starting with the zero objective before the first episode.
   It also defines the final minimizer after T episodes. -/
theorem result {E : Type} [Fintype E] [DecidableEq E] (K T : ℕ) (hT : 0 < T)
    (I m κ : ℝ) (hI : 0 < I) (hm : 0 < m) (hκ : 0 ≤ κ)
    (Q : Set (Fin K × E → ℝ)) (compact : IsCompact Q) (nonempty : Q.Nonempty)
    (box : ∀ u ∈ Q, ∀ e, u e ∈ Set.Icc (0:ℝ) 1) :
    let P := Fin K × E → ℝ
    let Obs := Fin K → E × Set.Icc (0:ℝ) 1
    let Stream := ℕ → Obs
    let a := fun (ω : Stream) t h => (ω t h).1
    let z := fun (ω : Stream) t h => (ω t h).2.val
    let k := fun ω h t => ((range t).image fun s => a ω s h).card
    let scale := fun ω t h => √((1+(k ω h t:ℝ))/T)
    let shift : ℝ := m / (3*m+2*T)
    let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
    ∃ q n : Stream → ℕ → P,
      let g := fun ω t (e : Fin K × E) =>
        (4*I + κ / scale ω t e.1) / (m + n ω t e)
      let inc := fun ω t (e : Fin K × E) =>
        if a ω t e.1 = e.2 then 1/(q ω t e + g ω t e) else 0
      let est := fun ω t (e : Fin K × E) =>
        if e.2 = a ω t e.1 then z ω t e.1/(q ω t e + g ω t e) else 0
      let weight := fun ω t (e : Fin K × E) =>
        scale ω t e.1 * ((if 0 < n ω t e then m else 0) + n ω t e)
      let F := fun ω t (x : P) => ∑ s ∈ range t, ∑ e,
        (x e * est ω s e + (weight ω (s+1) e-weight ω s e)*B (x e) (q ω s e))
      (∀ ω τ t, (∀ s < t, ω s = τ s) → q ω t = q τ t ∧ n ω t = n τ t) ∧
      (∀ ω e, n ω 0 e = 0) ∧
      (∀ ω t e, n ω (t+1) e = n ω t e + inc ω t e) ∧
      (∀ ω t e, 0 ≤ n ω t e ∧ 0 < g ω t e ∧ 0 < q ω t e + g ω t e) ∧
      (∀ ω t, q ω t ∈ Q ∧ ∀ x ∈ Q, F ω t (q ω t) ≤ F ω t x) := by
  intro P Obs Stream a z k scale shift B
  have shiftpos : 0 < shift := by unfold shift; positivity
  have selector : ∀ f : P → ℝ, ∃ u ∈ Q, ContinuousOn f Q → IsMinOn f Q u := by
    intro f
    by_cases hc : ContinuousOn f Q
    · obtain ⟨u,hu,ho⟩ := compact.exists_isMinOn nonempty hc
      exact ⟨u,hu,fun _ => ho⟩
    · obtain ⟨u,hu⟩ := nonempty
      exact ⟨u,hu,fun hf => (hc hf).elim⟩
  choose select selmem selmin using selector
  let G := fun (d : Fin K → ℝ) (v : P) (e : Fin K × E) =>
    (4*I + κ / d e.1) / (m + v e)
  let W := fun (d : Fin K → ℝ) (v : P) (e : Fin K × E) =>
    d e.1 * ((if 0 < v e then m else 0) + v e)
  let State := P × (P → ℝ)
  let step := fun (o : Obs) (d d' : Fin K → ℝ) (s : State) =>
    let u := select s.2
    let v : P := fun e => s.1 e +
      if (o e.1).1 = e.2 then 1/(u e + G d s.1 e) else 0
    let r : P := fun e =>
      if e.2 = (o e.1).1 then (o e.1).2.val/(u e + G d s.1 e) else 0
    (v, fun x : P => s.2 x + ∑ e, (x e * r e + (W d' v e - W d s.1 e)*B (x e) (u e)))
  let run := fun (ω : Stream) => Nat.rec (motive := fun _ => State)
    (0,0) (fun t => step (ω t) (scale ω t) (scale ω (t+1)))
  let q := fun ω t => select (run ω t).2
  let n := fun ω t => (run ω t).1
  refine ⟨q,n,?_⟩
  intro g inc est weight F
  have next (ω : Stream) (t : ℕ) :
      run ω (t+1) = step (ω t) (scale ω t) (scale ω (t+1)) (run ω t) := rfl
  have update (ω : Stream) (t : ℕ) (e) : n ω (t+1) e = n ω t e + inc ω t e := rfl
  have sameScale (ω τ : Stream) (t : ℕ) (h : ∀ s < t, ω s = τ s) :
      scale ω t = scale τ t := by
    funext j
    have eq : k ω j t = k τ j t := by
      unfold k
      apply congrArg Finset.card
      apply image_congr
      intro s hs
      simp only [a,h s (mem_range.mp hs)]
    unfold scale
    rw [eq]
  have causal (ω τ : Stream) (t : ℕ) (h : ∀ s < t, ω s = τ s) : run ω t = run τ t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have old : ∀ s < t, ω s = τ s := fun s hs => h s (Nat.lt_succ_of_lt hs)
      rw [next,next,h t (Nat.lt_succ_self _),sameScale ω τ t old,sameScale ω τ (t+1) h,ih old]
  have pos (ω : Stream) (t : ℕ) (e) (hn : 0 ≤ n ω t e) :
      0 < g ω t e ∧ 0 < q ω t e + g ω t e := by
    have hg : 0 < g ω t e := by unfold g scale; positivity
    exact ⟨hg,add_pos_of_nonneg_of_pos (box _ (selmem _) e).1 hg⟩
  have nn (ω : Stream) (t : ℕ) (e) : 0 ≤ n ω t e := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [update]
      apply add_nonneg ih
      unfold inc
      split
      · exact (one_div_pos.mpr (pos ω t e ih).2).le
      · exact le_rfl
  have obj (ω : Stream) (t : ℕ) (x : P) : (run ω t).2 x = F ω t x := by
    induction t with
    | zero => simp [F,run]
    | succ t ih =>
      unfold F at ih ⊢
      rw [sum_range_succ,← ih]
  have continuousF (ω : Stream) (t : ℕ) : ContinuousOn (F ω t) Q := by
    unfold F
    apply continuousOn_finsetSum
    intro s _
    apply continuousOn_finsetSum
    intro e _
    have c : ContinuousOn (fun x : P => x e) Q := (continuous_apply e).continuousOn
    have l := (c.add (continuousOn_const (c := shift))).log
      (fun x hx => (add_pos_of_nonneg_of_pos (box x hx e).1 shiftpos).ne')
    unfold B
    exact (c.mul continuousOn_const).add
      (continuousOn_const.mul ((((c.add continuousOn_const).mul
        (l.sub continuousOn_const)).sub c).add continuousOn_const))
  refine ⟨?_,fun _ _ => rfl,update,fun ω t e => ⟨nn ω t e,pos ω t e (nn ω t e)⟩,?_⟩
  · intro ω τ t h
    unfold q n
    rw [causal ω τ t h]
    exact ⟨rfl,rfl⟩
  · intro ω t
    have eq : (run ω t).2 = F ω t := funext (obj ω t)
    unfold q
    rw [eq]
    exact ⟨selmem _,selmin _ (continuousF ω t)⟩

end AdaptiveFTRL.Foundations.PolicyExistence
