import Mathlib

namespace AdaptiveFTRL.Foundations.MenuPath
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4600
open Finset
open scoped Classical

/- Every terminal history exposes a parent-closed set of private menus.
   Every nonempty label at a retained stage comes from one such menu.
   This includes pooled labels inherited through forced actions. -/
theorem result {N : Type} (H : ℕ) (hH : 0 < H)
    (nodes : ℕ → Finset N) (up : N → N)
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
    (L : ∀ i, D i → Option (D i)) (pool : Bool)
    (K : Fin 2 → ℕ) (active : ∀ i, Fin (K i) → Fin H) :
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let key := fun i e => if pool then L i e else some e
    let Z := ↥(nodes H)
    let seen := fun i (y : Z) => {x | ∃ j : Fin H,
      x = own i (act i ((up^[H-(j.val+1)]) y.val))}
    (∀ i e, L i e = if 2 ≤ (menu i (own i e)).card then some e
                     else (par i (own i e)).bind (L i)) →
    (∀ i (y : Z) x, x ∈ seen i y → ∀ e, par i x = some e → own i e ∈ seen i y) ∧
    (∀ (i : Fin 2) (y : Z) (h : Fin (K i)) e,
      key (i==1) (act (i==1) ((up^[H-((active i h).val+1)]) y.val)) = some e →
      own (i==1) e ∈ seen (i==1) y) := by
  intro menu key Z seen rules
  have ancestor (t : ℕ) (k : ℕ) (hk : t ≤ k) (le : k ≤ H) (w) (hw : w ∈ nodes k) :
      (up^[k-t]) w ∈ nodes t := by
    induction k, hk using Nat.le_induction generalizing w with
    | base => simpa using hw
    | succ k hk ih =>
      rw [show k+1-t=(k-t)+1 by omega,Function.iterate_succ_apply]
      exact ih (by omega) _ (hprev k le w hw)
  have closed (i : Bool) (y : Z) (x) (hx : x ∈ seen i y) (e) (he : par i x = some e) :
      own i e ∈ seen i y := by
    obtain ⟨j,rfl⟩ := hx
    have hz := ancestor (j.val+1) H j.isLt le_rfl _ y.property
    rw [hlegal _ j.isLt _ hz i,hrec _ j.isLt _ (hprev _ j.isLt _ hz) i] at he
    split at he
    · contradiction
    · rename_i hne
      refine ⟨⟨j.val-1, by omega⟩,?_⟩
      change own i e = own i (act i ((up^[H-(j.val-1+1)]) y.val))
      rw [show H-(j.val-1+1) = H-(j.val+1)+1 by omega, Function.iterate_succ_apply',
          Option.some.inj he]
  refine ⟨closed,?_⟩
  have stored (i : Bool) (y : Z) (e : D i) (k : ℕ) (a : D i)
      (hk : dep i (own i a) < k) (ha : own i a ∈ seen i y) (he : L i a = some e) :
      own i e ∈ seen i y := by
    induction k generalizing a with
    | zero => omega
    | succ k ih =>
      rw [rules i a] at he
      split at he
      · rwa [← Option.some.inj he]
      · cases hp : par i (own i a) with
        | none => rw [hp] at he; contradiction
        | some b =>
          rw [hp] at he
          exact ih b (lt_of_lt_of_le (hpar i _ _ hp) (Nat.le_of_lt_succ hk))
            (closed i y _ ha _ hp) he
  intro i y h e he
  unfold key at he
  split at he
  · exact stored (i==1) y e H _ (hdep _ _) ⟨active i h,rfl⟩ he
  · exact ⟨active i h, congrArg (own (i==1)) (Option.some.inj he).symm⟩

end AdaptiveFTRL.Foundations.MenuPath
