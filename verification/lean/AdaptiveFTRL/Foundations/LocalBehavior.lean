import Mathlib

namespace AdaptiveFTRL.Foundations.LocalBehavior
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800
open Finset
open scoped Classical

/- Fix the observed history and let β give the two behavioral strategies
   on the current menus. The realization plans are chosen before the chance
   law. At every depth the product of the three factors gives the full
   probability of a node, also when a predecessor has zero mass. -/
theorem result (H : ℕ) {N : Type} (nodes : ℕ → Finset N) (up : N → N)
      (X D : Bool → Type) [∀ i, Fintype (D i)]
      (own : ∀ i, D i → X i) (obs : ∀ i, N → X i) (act : ∀ i, N → D i)
      (par : ∀ i, X i → Option (D i)) (dep : ∀ i, X i → ℕ)
      (_hmenu : ∀ i x, ∃ e, own i e = x)
      (hdep : ∀ i x, dep i x < H)
      (hpar : ∀ i x e, par i x = some e → dep i (own i e) < dep i x)
      (hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
      (hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z))
      (hrec : ∀ t < H, ∀ z ∈ nodes t, ∀ i,
          par i (obs i z) = if t=0 then none else some (act i z))
      (β : ∀ i, D i → ℝ) :
      let menu := fun i x => univ.filter (fun e => own i e = x)
      let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
      let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
      (∀ i e, 0 ≤ β i e) → (∀ i x, ∑ e ∈ menu i x, β i e = 1) →
      ∃ q : ∀ i, D i → ℝ,
        (∀ i, q i ∈ U i) ∧
        (∀ i e, q i e = base i (q i) (own i e) * β i e) ∧
        (∀ i t, 0 < t → t ≤ H → ∀ z ∈ nodes t,
          q i (act i z) = ∏ j ∈ range t, β i (act i ((up^[t-(j+1)]) z))) ∧
        ∀ c : N → ℝ,
        let χ := Nat.rec (motive := fun _ => N → ℝ) c
          (fun _ prev z => prev (up z) * c z)
        let law := Nat.rec (motive := fun _ => N → ℝ) c
          (fun _ prev z => prev (up z) * β false (act false z) * β true (act true z) * c z)
        ∀ t, 0 < t → t ≤ H → ∀ z ∈ nodes t,
          χ t z * q false (act false z) * q true (act true z) = law t z ∧
          law t z = c ((up^[t]) z) * ∏ j ∈ range t,
            let y := (up^[t-(j+1)]) z
            β false (act false y) * β true (act true y) * c y := by
  intro menu base U nonneg total
  clear _hmenu
  have compat (i) (u v : D i → ℝ) (x)
      (agree : ∀ a, dep i (own i a) < dep i x → u a = v a) : base i u x = base i v x := by
    unfold base
    cases hp : par i x with
    | none => rfl
    | some a => exact agree a (hpar i x a hp)
  have extend (i k) : ∃ v : D i → ℝ, (∀ e, 0 ≤ v e) ∧
      ∀ e, dep i (own i e) < k → v e = base i v (own i e) * β i e := by
    induction k with
    | zero => exact ⟨fun _ => 0,fun _ => le_rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨v,hv,fv⟩ := ih
      let w := fun a => if dep i (own i a) < k then v a
          else base i v (own i a) * β i a
      have old (a) (ha : dep i (own i a) < k) : w a = v a := if_pos ha
      refine ⟨w,?_,?_⟩
      · intro a
        unfold w
        split
        · exact hv a
        · refine mul_nonneg ?_ (nonneg i a)
          unfold base
          cases par i (own i a) with
          | none => exact zero_le_one
          | some e => exact hv e
      · intro a ha
        rw [compat i w v _ (fun b hb => old b (hb.trans_le (Nat.lt_succ_iff.mp ha)))]
        by_cases h : dep i (own i a) < k
        · exact (old _ h).trans (fv _ h)
        · exact if_neg h
  choose q hq recur using fun i => extend i H
  have step (i e) : q i e = base i (q i) (own i e) * β i e := recur i e (hdep i _)
  have feasible (i) : q i ∈ U i := by
    refine ⟨hq i,?_⟩
    intro x
    calc
      _ = ∑ e ∈ menu i x, base i (q i) x * β i e := by
        refine sum_congr rfl fun e he => ?_
        rw [step i e, (mem_filter.mp he).2]
      _ = _ := by rw [← mul_sum,total,mul_one]
  let m := fun i (t : ℕ) z => if t = 0 then (1:ℝ) else q i (act i z)
  have next (i t) (ht : t < H) (z) (hz : z ∈ nodes (t+1)) :
      m i (t+1) z = m i t (up z) * β i (act i z) := by
    unfold m
    rw [if_neg (Nat.succ_ne_zero t),step,hlegal t ht z hz i]
    unfold base
    rw [hrec t ht _ (hprev t ht z hz) i]
    split <;> rfl
  have unfoldPath (f : N → ℝ) (v : ℕ → N → ℝ)
      (hv : ∀ t < H, ∀ z ∈ nodes (t+1), v (t+1) z = v t (up z) * f z)
      (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
      v t z = v 0 ((up^[t]) z) * ∏ j ∈ range t, f ((up^[t-(j+1)]) z) := by
    induction t generalizing z with
    | zero => simp
    | succ t ih =>
      rw [hv t ht z hz,ih (by omega) _ (hprev t ht z hz),prod_range_succ,
        Nat.sub_self,Function.iterate_zero_apply,Function.iterate_succ_apply,mul_assoc]
      have eq : (∏ j ∈ range t, f ((up^[t-(j+1)]) (up z))) =
          ∏ j ∈ range t, f ((up^[t+1-(j+1)]) z) := by
        refine prod_congr rfl ?_
        intro j hj
        have h := mem_range.mp hj
        rw [show t+1-(j+1) = t-(j+1)+1 by omega,Function.iterate_succ_apply]
      rw [eq]
  refine ⟨q,feasible,step,?_,?_⟩
  · intro i t pos ht z hz
    have e := unfoldPath (fun n => β i (act i n)) (m i) (next i) t ht z hz
    simpa only [m,if_neg pos.ne',if_pos rfl,one_mul] using e
  intro c χ law t pos ht z hz
  have joint (s : ℕ) (hs : s ≤ H) (y) (hy : y ∈ nodes s) :
      χ s y * m false s y * m true s y = law s y := by
    induction s generalizing y with
    | zero =>
      change c y * (1:ℝ) * 1 = c y
      simp
    | succ s ih =>
      rw [next false s hs y hy,next true s hs y hy]
      change χ s (up y) * c y * _ * _ =
        law s (up y) * β false (act false y) * β true (act true y) * c y
      rw [← ih (by omega) _ (hprev s hs y hy)]
      ring
  constructor
  · simpa only [m,if_neg pos.ne'] using joint t ht z hz
  · apply unfoldPath (fun y => β false (act false y) * β true (act true y) * c y) law _ t ht z hz
    intro s _ y _
    change law s (up y) * β false (act false y) * β true (act true y) * c y =
      law s (up y) * (β false (act false y) * β true (act true y) * c y)
    ring

end AdaptiveFTRL.Foundations.LocalBehavior
