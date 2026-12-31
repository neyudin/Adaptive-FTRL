import Mathlib

namespace AdaptiveFTRL.Foundations.ObservedForest
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open Finset
open scoped Classical

/- A common one-step decision rule for all completions of a recorded forest.
   D is a common finite action alphabet. X can differ across completions.
   A visible plan is padded by zero outside the recorded menus. The selector
   has only the visible feasible set and the function restricted to it as
   inputs. Its value is therefore identical across completions with identical
   visible data, including in the presence of ties. The selected plan lifts
   to a full minimizer with uniform play at every unobserved menu. -/
theorem result {D : Type} [Fintype D] :
    let P := D → ℝ
    ∃ select : Set P → (P → ℝ) → P,
    ∀ {X : Type} (H : ℕ) (own : D → X) (par : X → Option D) (dep : X → ℕ)
      (_hmenu : ∀ x, ∃ e, own e = x) (_hdep : ∀ x, dep x < H)
      (_hpar : ∀ x e, par x = some e → dep (own e) < dep x)
      (R : Set X) (_closed : ∀ x ∈ R, ∀ e, par x = some e → own e ∈ R),
    let menu := fun x => univ.filter (fun e => own e = x)
    let base := fun (q : P) x => (par x).elim (1:ℝ) q
    let mask := fun (q : P) e => if own e ∈ R then q e else 0
    let U : Set P := {q | (∀ e, 0 ≤ q e) ∧ ∀ x, ∑ e ∈ menu x, q e = base q x}
    let V : Set P := {q | (∀ e, 0 ≤ q e) ∧ (∀ e, own e ∉ R → q e = 0) ∧
                        ∀ x ∈ R, ∑ e ∈ menu x, q e = base q x}
    V = mask '' U ∧
    ∀ f : P → ℝ, ContinuousOn f U →
      (∀ u v : P, (∀ e, own e ∈ R → u e = v e) → f u = f v) →
      let visible := fun u => if u ∈ V then f u else 0
      let v := select V visible
      v ∈ V ∧ IsMinOn f V v ∧
      (∀ u ∈ U, mask u = v → IsMinOn f U u) ∧
      ∃ u ∈ U, mask u = v ∧ IsMinOn f U u ∧
        ∀ e, own e ∉ R → u e = base u (own e) / (menu (own e)).card := by
  intro P
  have choice (S : Set P) (f : P → ℝ) :
      ∃ x : P, (∃ u ∈ S, IsMinOn f S u) → x ∈ S ∧ IsMinOn f S x := by
    by_cases h : ∃ u ∈ S, IsMinOn f S u
    · obtain ⟨u,hu,ho⟩ := h
      exact ⟨u,fun _ => ⟨hu,ho⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose select works using choice
  refine ⟨select,?_⟩
  intro X H own par dep hmenu hdep hpar R closed menu base mask U V
  have mem (x e) : e ∈ menu x ↔ own e = x := by simp [menu]
  have size (x) : 0 < ((menu x).card:ℝ) := by
    obtain ⟨e,he⟩ := hmenu x
    exact_mod_cast card_pos.mpr (show (menu x).Nonempty from ⟨e,(mem x e).mpr he⟩)
  have visible (u) (hu : u ∈ U) : mask u ∈ V := by
    refine ⟨fun e => ?_,fun e he => if_neg he,?_⟩
    · unfold mask
      split
      · exact hu.1 e
      · exact le_rfl
    intro x hx
    have eq : base (mask u) x = base u x := by
      unfold base
      cases h : par x with
      | none => rfl
      | some e => exact if_pos (closed x hx e h)
    rw [eq,← hu.2 x]
    exact sum_congr rfl fun e he => if_pos ((mem x e).mp he ▸ hx : own e ∈ R)
  have lift (S : Set X) (cl : ∀ x ∈ S, ∀ e, par x = some e → own e ∈ S)
      (v : P) (nv : ∀ e, 0 ≤ v e) (hv : ∀ x ∈ S, ∑ e ∈ menu x, v e = base v x) :
      ∃ u ∈ U, (∀ e, own e ∈ S → u e = v e) ∧
         ∀ e, own e ∉ S → u e = base u (own e) / (menu (own e)).card := by
    have build (n : ℕ) : ∃ u : P, (∀ e, 0 ≤ u e) ∧ (∀ e, own e ∈ S → u e = v e) ∧
        ∀ x, dep x < n → (∑ e ∈ menu x, u e) = base u x ∧
          (x ∉ S → ∀ e ∈ menu x, u e = base u x / (menu x).card) := by
      induction n with
      | zero => exact ⟨v,nv,fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ n ih =>
        obtain ⟨u,nu,agree,old⟩ := ih
        let w := fun e => if dep (own e) = n ∧ own e ∉ S then
          base u (own e) / (menu (own e)).card else u e
        have prior (x) (hx : dep x ≤ n) : base w x = base u x := by
          unfold base
          cases h : par x with
          | none => rfl
          | some e => exact if_neg (fun eq => ((hpar x e h).trans_le hx).ne eq.1)
        have keep (e) (he : own e ∈ S) : w e = v e := by simp only [w,he,not_true_eq_false,
          and_false,if_false,agree e he]
        refine ⟨w,?_,keep,?_⟩
        · intro e
          unfold w
          split
          · apply div_nonneg _ (size _).le
            unfold base
            cases par (own e) with
            | none => exact zero_le_one
            | some a => exact nu a
          · exact nu e
        intro x hx
        have le := Nat.le_of_lt_succ hx
        by_cases xs : x ∈ S
        · have eq : base w x = base v x := by
            unfold base
            cases h : par x with
            | none => rfl
            | some e => exact keep e (cl x xs e h)
          refine ⟨?_,fun no => (no xs).elim⟩
          rw [eq,← hv x xs]
          exact sum_congr rfl fun e he => keep e (by rwa [(mem x e).mp he])
        rw [prior x le]
        have eq (e) (he : e ∈ menu x) : w e = base u x / (menu x).card := by
          rcases le.eq_or_lt with hn | lt
          · simp only [w,(mem x e).mp he,hn,xs,not_false_eq_true,and_self,if_true]
          · have pr : w e = u e := if_neg fun h => lt.ne ((mem x e).mp he ▸ h.1)
            rw [pr]
            exact (old x lt).2 xs e he
        refine ⟨?_,fun _ => eq⟩
        rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size x).ne']
    obtain ⟨u,nu,agree,flow⟩ := build H
    exact ⟨u,⟨nu,fun x => (flow x (hdep x)).1⟩,agree,fun e he =>
      (flow (own e) (hdep _)).2 he e ((mem _ _).mpr rfl)⟩
  have extend (v) (hv : v ∈ V) :
      ∃ u ∈ U, mask u = v ∧ ∀ e, own e ∉ R → u e = base u (own e) / (menu (own e)).card := by
    obtain ⟨u,hu,eq,rest⟩ := lift R closed v hv.1 hv.2.2
    refine ⟨u,hu,?_,rest⟩
    funext e
    by_cases he : own e ∈ R
    · exact (if_pos he).trans (eq e he)
    · exact (if_neg he).trans (hv.2.1 e he).symm
  constructor
  · apply Set.Subset.antisymm
    · intro v hv
      obtain ⟨u,hu,eq,_⟩ := extend v hv
      exact ⟨u,hu,eq⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact visible u hu
  intro f cont support obs v
  have compact : IsCompact U := by
    have bounded (e : D) : ∀ u ∈ U, u e ≤ 1 := by
      induction e using WellFounded.induction (measure (fun a => dep (own a))).wf with
      | h e ih =>
        intro u hu
        have le : u e ≤ ∑ j ∈ menu (own e), u j :=
          single_le_sum (fun a _ => hu.1 a) ((mem _ _).mpr rfl)
        rw [hu.2] at le
        refine le.trans ?_
        unfold base
        cases h : par (own e) with
        | none => exact le_rfl
        | some a => exact ih a (hpar _ _ h) u hu
    have cb (x) : Continuous (fun u => base u x) := by
      unfold base
      cases par x with
      | none => exact continuous_const
      | some e => exact continuous_apply e
    have cu : IsClosed U := by
      unfold U
      simp only [Set.ofPred_and,Set.ofPred_forall]
      exact (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
        (isClosed_iInter fun x => isClosed_eq
          (continuous_finsetSum _ (fun e _ => continuous_apply e)) (cb x))
    exact (isCompact_Icc (a := (0 : D → ℝ)) (b := (1 : D → ℝ))).of_isClosed_subset
      cu (fun u hu => ⟨hu.1,fun e => bounded e u hu⟩)
  obtain ⟨u,hu,_⟩ := lift ∅ (by simp) 0 (fun _ => le_rfl) (by simp)
  obtain ⟨y,hy,minY⟩ := compact.exists_isMinOn ⟨u,hu⟩ cont
  have eq (x) : f (mask x) = f x := support _ _ (fun _ he => if_pos he)
  have best : IsMinOn obs V (mask y) := by
    intro b hb
    obtain ⟨w,hw,rfl,_⟩ := extend b hb
    change obs (mask y) ≤ obs (mask w)
    simp only [obs,if_pos (visible y hy),if_pos (visible w hw),eq]
    exact minY hw
  obtain ⟨hv,ho⟩ := works V obs ⟨_,visible y hy,best⟩
  have opt : IsMinOn f V v := by
    intro b hb
    have k : obs v ≤ obs b := ho hb
    change f v ≤ f b
    simpa only [obs,if_pos (show v ∈ V from hv),if_pos hb] using k
  have full (w) (hw : w ∈ U) (same : mask w = v) : IsMinOn f U w := by
    intro b hb
    change f w ≤ f b
    rw [← eq w,← eq b,same]
    exact opt (visible b hb)
  obtain ⟨w,hw,same,rest⟩ := extend v hv
  exact ⟨hv,opt,full,w,hw,same,full w hw same,rest⟩

end AdaptiveFTRL.Foundations.ObservedForest
