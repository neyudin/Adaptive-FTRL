import Mathlib

namespace AdaptiveFTRL.Foundations.QueryPath
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
open Finset
open scoped Classical

/- The query for an action exposes its name, its displayed menu and
   the same information for its preceding actions. Equality of queries
   defines a parent-preserving relation on the two trees. -/
theorem result (D X : Bool → Type) [∀ r, Fintype (D r)]
    (own : ∀ r, D r → X r) (par : ∀ r, X r → Option (D r))
    (name : ∀ r, D r → ℕ × ℕ) (hinj : ∀ r, Function.Injective (name r)) :
    let menu := fun r x => univ.filter (fun e => own r e = x)
    let ancestors := fun i => Nat.rec (motive := fun _ => D i → Option (D i))
      (fun e => some e) (fun _ prev e => (prev e).bind (fun a => par i (own i a)))
    let query := fun i e n => (ancestors i n e).map
      (fun a => ((menu i (own i a)).image (name i),name i a))
    let matchPath := fun pairs : D false → D true → Prop =>
      ∀ e f, pairs e f → name false e = name true f ∧
        (menu false (own false e)).card = (menu true (own true f)).card ∧
        ((par false (own false e) = none ∧ par true (own true f) = none) ∨
          ∃ l r, par false (own false e) = some l ∧ par true (own true f) = some r ∧ pairs l r)
    ∀ e f, query false e = query true f → ∃ pairs, matchPath pairs ∧ pairs e f := by
  intro menu ancestors query matchPath e f agreement
  have shift (i) (a b : D i) (hp : par i (own i a) = some b) (n) :
      ancestors i (n+1) a = ancestors i n b := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      change (ancestors i (n+1) a).bind (fun x => par i (own i x)) =
        (ancestors i n b).bind (fun x => par i (own i x))
      rw [ih]
  refine ⟨fun a b => query false a = query true b,?_,agreement⟩
  intro a b eq
  have head := congrFun eq 0
  change some ((menu false (own false a)).image (name false),name false a) =
      some ((menu true (own true b)).image (name true),name true b) at head
  obtain ⟨menus,names⟩ := Prod.mk.inj (Option.some.inj head)
  refine ⟨names,?_,?_⟩
  · rw [← card_image_of_injective _ (hinj false),← card_image_of_injective _ (hinj true),menus]
  · have next := congrFun eq 1
    change (par false (own false a)).map
      (fun d => ((menu false (own false d)).image (name false),name false d)) =
      (par true (own true b)).map
      (fun d => ((menu true (own true d)).image (name true),name true d)) at next
    cases ha : par false (own false a) with
    | none =>
      cases hb : par true (own true b) with
      | none => exact Or.inl ⟨rfl,rfl⟩
      | some r => simp [ha,hb] at next
    | some l =>
      cases hb : par true (own true b) with
      | none => simp [ha,hb] at next
      | some r =>
        refine Or.inr ⟨l,r,rfl,rfl,?_⟩
        funext n
        have rest := congrFun eq (n+1)
        unfold query at rest
        rw [shift false a l ha n,shift true b r hb n] at rest
        exact rest

end AdaptiveFTRL.Foundations.QueryPath
