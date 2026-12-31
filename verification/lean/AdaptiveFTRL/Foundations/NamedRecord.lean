import Mathlib

namespace AdaptiveFTRL.Foundations.NamedRecord
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
open Finset
open scoped Classical

/- A private record at each stage lists the displayed menu of names,
   the chosen name and the loss. All menu constraints and the last
   strategic label at every retained stage can be read from these
   observations through the current prefix. -/
theorem result {Name N X D : Type} [Fintype D]
    (H K R : ℕ) (nodes : ℕ → Finset N) (up : N → N)
    (own : D → X) (obs : N → X) (act : N → D) (par : X → Option D)
    (cost : N → ℝ) (name : D → Name) (inj : Function.Injective name)
    (hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
    (hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), own (act z) = obs (up z))
    (hrec : ∀ t < H, ∀ z ∈ nodes t, par (obs z) = if t=0 then none else some (act z))
    (L : D → Option D) (pool : Bool) (active : Fin K → Fin H)
    (draw : ℕ → ↥(nodes H)) (data : ℕ → Fin H → Finset Name × Name × ℝ) :
    let menu := fun x => univ.filter (fun e => own e = x)
    let form := fun x => ((par x).map name,(menu x).image name)
    let path := fun s (j : Fin H) => (up^[H-(j.val+1)]) (draw s).val
    let a := fun s j => act (path s j)
    let recSet := fun t => {x | ∃ s < t, ∃ j : Fin H, x = own (a s j)}
    let key := fun e => if pool then L e else some e
    let label := fun s h => key (a s (active h))
    let previous := fun s (j : Fin H) =>
      if j.val=0 then none else some (data s ⟨j.val-1, by omega⟩).2.1
    let last := fun s => Nat.rec (motive := fun _ => Option Name) none
      (fun j old => if hj : j < H then
        if 2 ≤ (data s ⟨j,hj⟩).1.card then some (data s ⟨j,hj⟩).2.1 else old
        else old)
    (∀ e, L e = if 2 ≤ (menu (own e)).card then some e else (par (own e)).bind L) →
    (∀ s < R, ∀ j, data s j = ((menu (own (a s j))).image name, name (a s j), cost (path s j))) →
    (∀ t ≤ R, ∀ x ∈ recSet t, ∀ e, par x = some e → own e ∈ recSet t) ∧
    (∀ t ≤ R, ∀ s < t, ∀ h e, label s h = some e → own e ∈ recSet t) ∧
    (∀ t ≤ R, form '' recSet t = {p | ∃ s < t, ∃ j : Fin H, p = (previous s j,(data s j).1)}) ∧
    (∀ s < R, ∀ h, (label s h).map name =
      if pool then last s ((active h).val+1) else some (data s (active h)).2.1) ∧
    (∀ s < R, ∀ h, cost (path s (active h)) = (data s (active h)).2.2) := by
  intro menu form path a recSet key label previous last rules records
  have ancestor (t : ℕ) (k : ℕ) (hk : t ≤ k) (le : k ≤ H) (w) (hw : w ∈ nodes k) :
      (up^[k-t]) w ∈ nodes t := by
    induction k, hk using Nat.le_induction generalizing w with
    | base => simpa using hw
    | succ k hk ih =>
      rw [show k+1-t=(k-t)+1 by omega,Function.iterate_succ_apply]
      exact ih (by omega) _ (hprev k le w hw)
  have parent (s) (j : Fin H) :
      par (own (a s j)) = if j.val=0 then none else some (a s ⟨j.val-1,by omega⟩) := by
    have hz := ancestor (j.val+1) H j.isLt le_rfl _ (draw s).property
    unfold a path
    rw [hlegal _ j.isLt _ hz,hrec _ j.isLt _ (hprev _ j.isLt _ hz)]
    split
    · rfl
    · change some (act (up _)) = some (act ((up^[H-(j.val-1+1)]) (draw s).val))
      rw [show H-(j.val-1+1) = H-(j.val+1)+1 by omega, Function.iterate_succ_apply']
  have stored (s) (j : Fin H) (e) (he : L (a s j) = some e) :
      ∃ k : Fin H, e = a s k := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero =>
      rw [rules,parent] at he
      split at he
      · exact ⟨⟨0,hj⟩,(Option.some.inj he).symm⟩
      · simp at he
    | succ j ih =>
      rw [rules,parent] at he
      split at he
      · exact ⟨⟨j+1,hj⟩,(Option.some.inj he).symm⟩
      · exact ih (by omega) (by simpa using he)
  have translate (s) (hs : s < R) (j : Fin H) :
      form (own (a s j)) = (previous s j,(data s j).1) := by
    unfold form previous
    rw [parent,records s hs]
    split <;> simp [records s hs]
  have coded (s) (hs : s < R) (j : Fin H) :
      (L (a s j)).map name = last s (j.val+1) := by
    have step (k : ℕ) (hk : k < H) : last s (k+1) =
        if 2 ≤ (menu (own (a s ⟨k,hk⟩))).card then some (name (a s ⟨k,hk⟩))
        else last s k := by
      change (if hj : k < H then
        if 2 ≤ (data s ⟨k,hj⟩).1.card then some (data s ⟨k,hj⟩).2.1
        else last s k else last s k) = _
      rw [dif_pos hk,records s hs]
      simp only [Finset.card_image_of_injective _ inj]
    obtain ⟨j,hj⟩ := j
    change _ = last s (j+1)
    induction j with
    | zero =>
      rw [rules,parent,step 0 hj]
      split <;> rfl
    | succ j ih =>
      rw [rules,parent,step (j+1) hj]
      split
      · rfl
      · exact (by simpa using ih (by omega))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t _ x hx e he
    obtain ⟨s,hs,j,rfl⟩ := hx
    rw [parent] at he
    split at he
    · contradiction
    · exact ⟨s,hs,⟨j.val-1,by omega⟩,congrArg own (Option.some.inj he).symm⟩
  · intro t _ s hs h e he
    unfold label key at he
    split at he
    · obtain ⟨j,rfl⟩ := stored _ _ _ he
      exact ⟨s,hs,j,rfl⟩
    · exact ⟨s,hs,active h,congrArg own (Option.some.inj he).symm⟩
  · intro t ht
    ext p
    constructor
    · rintro ⟨x,⟨s,hs,j,rfl⟩,rfl⟩
      exact ⟨s,hs,j,translate s (hs.trans_le ht) j⟩
    · rintro ⟨s,hs,j,rfl⟩
      exact ⟨_,⟨s,hs,j,rfl⟩,translate s (hs.trans_le ht) j⟩
  · intro s hs h
    cases pool
    · simp [label,key,records s hs]
    · exact coded s hs (active h)
  · intro s hs h
    rw [records s hs]

end AdaptiveFTRL.Foundations.NamedRecord
