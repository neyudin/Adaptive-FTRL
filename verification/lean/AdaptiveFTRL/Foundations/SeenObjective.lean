import Mathlib

namespace AdaptiveFTRL.Foundations.SeenObjective
set_option autoImplicit false
set_option maxHeartbeats 3700000
open Finset Real
open scoped Classical

/- Support of Algorithm 1. The projection retains sampled coordinates
   and sets all others to zero. At an episode that discovers a label,
   the scale changes on the whole depth. The proximal term can then use
   the current masses on earlier labels as well as the new mass.
   Agreement at just the sampled label suffices for the count update. -/
theorem result {E Ω : Type} [Fintype E] [DecidableEq E] (K T : ℕ) (I m κ : ℝ)
    (Q : Set (Fin K × E → ℝ)) (a : Ω → ℕ → Fin K → E) (z : Ω → ℕ → Fin K → ℝ)
    (q n : Ω → ℕ → Fin K × E → ℝ) (init : ∀ ω e, n ω 0 e = 0) :
    let P := Fin K × E → ℝ
    let k := fun ω h t => ((range t).image fun s => a ω s h).card
    let scale := fun ω t h => √((1+(k ω h t:ℝ))/T)
    let shift : ℝ := m / (3*m+2*T)
    let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
    let g := fun ω t (e : Fin K × E) =>
      (4*I + κ / scale ω t e.1) / (m + n ω t e)
    let inc := fun ω t (e : Fin K × E) =>
      if a ω t e.1 = e.2 then 1/(q ω t e + g ω t e) else 0
    let est := fun ω t (e : Fin K × E) =>
      if e.2 = a ω t e.1 then z ω t e.1/(q ω t e + g ω t e) else 0
    let weight := fun ω t (e : Fin K × E) =>
      scale ω t e.1 * ((if 0 < n ω t e then m else 0) + n ω t e)
    let term := fun ω s (x : P) e =>
      x e * est ω s e + (weight ω (s+1) e-weight ω s e)*B (x e) (q ω s e)
    let F := fun ω t (x : P) => ∑ s ∈ range t, ∑ e, term ω s x e
    let seen := fun ω t (e : Fin K × E) => ∃ j < t, a ω j e.1 = e.2
    let project := fun ω t (x : P) (e : Fin K × E) => if seen ω t e then x e else 0
    let visible := fun ω t (x : P) =>
      ∑ s ∈ range t, ∑ e with seen ω t e, term ω s x e
    (∀ ω t, t < T → ∀ e, n ω (t+1) e = n ω t e + inc ω t e) →
    ∀ t ≤ T,
      (∀ ω e, ¬ seen ω t e → n ω t e = 0 ∧ weight ω t e = 0 ∧
        ∀ s < t, ∀ x, term ω s x e = 0) ∧
      (∀ ω x, F ω t x = visible ω t (project ω t x)) ∧
      (∀ ω x y, (∀ e, seen ω t e → x e = y e) → F ω t x = F ω t y) ∧
      (∀ ω x, x ∈ Q → (IsMinOn (F ω t) Q x ↔
        IsMinOn (visible ω t) (project ω t '' Q) (project ω t x))) ∧
      (∀ ω τ, (∀ s < t, a ω s = a τ s) →
        (∀ s < t, ∀ h, q ω s (h,a ω s h) = q τ s (h,a ω s h)) →
        ∀ j ≤ t, n ω j = n τ j) ∧
      (∀ ω τ, (∀ s < t, a ω s = a τ s ∧ z ω s = z τ s) →
        (∀ s < t, ∀ e, seen ω (s+1) e → q ω s e = q τ s e) →
        ∀ j ≤ t, n ω j = n τ j ∧ F ω j = F τ j) := by
  intro P k scale shift B g inc est weight term F seen project visible update t ht
  have zero (ω : Ω) (j : ℕ) (hj : j ≤ T) (e) (off : ¬seen ω j e) :
      n ω j e = 0 := by
    induction j with
    | zero => exact init ω e
    | succ j ih =>
      have miss : a ω j e.1 ≠ e.2 := fun h => off ⟨j,lt_add_one j,h⟩
      have prior : ¬ seen ω j e := by
        rintro ⟨s,hs,eq⟩
        exact off ⟨s,Nat.lt_succ_of_lt hs,eq⟩
      rw [update ω j hj e,ih (Nat.le_of_succ_le hj) prior]
      simp [inc,miss]
  have noWeight (ω : Ω) (j : ℕ) (hj : j ≤ T) (e) (off : ¬seen ω j e) :
      weight ω j e = 0 := by simp [weight,zero ω j hj e off]
  have noTerm (ω : Ω) (s : ℕ) (hs : s < T) (e) (off : ¬seen ω (s+1) e) (x : P) :
      term ω s x e = 0 := by
    have miss : e.2 ≠ a ω s e.1 := fun h => off ⟨s,lt_add_one s,h.symm⟩
    have prior : ¬ seen ω s e := by
      rintro ⟨j,hj,eq⟩
      exact off ⟨j,Nat.lt_succ_of_lt hj,eq⟩
    simp [term,est,miss,noWeight ω (s+1) hs e off,noWeight ω s hs.le e prior]
  have support (ω : Ω) (e) (off : ¬seen ω t e) (s : ℕ) (hs : s < t) (x : P) :
      term ω s x e = 0 := by
    apply noTerm ω s (hs.trans_le ht) e _ x
    rintro ⟨j,hj,eq⟩
    exact off ⟨j,hj.trans_le hs,eq⟩
  have restrictF (ω : Ω) (x : P) : F ω t x = visible ω t (project ω t x) := by
    apply sum_congr rfl
    intro s hs
    rw [← sum_subset (filter_subset (seen ω t) univ)
      (fun e _ h => support ω e (fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)) s
        (mem_range.mp hs) x)]
    apply sum_congr rfl
    intro e he
    simp only [term,project,if_pos (mem_filter.mp he).2]
  have scales (ω τ : Ω) (ha : ∀ s < t, a ω s = a τ s) (j) (hj : j ≤ t) (h) :
      scale ω j h = scale τ j h := by
    have eq : k ω h j = k τ h j := by
      apply congrArg Finset.card
      apply image_congr
      intro s hs
      simp only [ha s ((mem_range.mp hs).trans_le hj)]
    unfold scale
    rw [eq]
  have counts (ω τ : Ω) (ha : ∀ s < t, a ω s = a τ s)
      (hq : ∀ s < t, ∀ h, q ω s (h,a ω s h) = q τ s (h,a ω s h))
      (j) (hj : j ≤ t) : n ω j = n τ j := by
    induction j with
    | zero => funext e; rw [init,init]
    | succ j ih =>
      have lt : j < t := hj
      funext e
      rw [update ω j (lt.trans_le ht),update τ j (lt.trans_le ht)]
      unfold inc g
      rw [← ha j lt,ih lt.le,scales ω τ ha j lt.le]
      by_cases hit : a ω j e.1 = e.2
      · have he := hq j lt e.1
        rw [hit,Prod.mk.eta] at he
        rw [he]
      · simp [hit]
  refine ⟨fun ω e h => ⟨zero ω t ht e h,noWeight ω t ht e h,support ω e h⟩,
    restrictF,?_,?_,counts,?_⟩
  · intro ω x y agree
    have eq : project ω t x = project ω t y := by
      funext e
      by_cases h : seen ω t e
      · simp [project,h,agree e h]
      · simp [project,h]
    rw [restrictF,restrictF,eq]
  · intro ω x _
    constructor
    · intro opt y hy
      obtain ⟨u,hu,rfl⟩ := hy
      change visible ω t (project ω t x) ≤ visible ω t (project ω t u)
      rw [← restrictF,← restrictF]
      exact opt hu
    · intro opt y hy
      change F ω t x ≤ F ω t y
      rw [restrictF,restrictF]
      exact opt (Set.mem_image_of_mem _ hy)
  · intro ω τ obs agree j hj
    have ha : ∀ s < t, a ω s = a τ s := fun s hs => (obs s hs).1
    have cn := counts ω τ ha (fun s hs h =>
      agree s hs (h,a ω s h) ⟨s,lt_add_one s,rfl⟩)
    refine ⟨cn j hj,?_⟩
    funext x
    apply sum_congr rfl
    intro s hs
    have st := (mem_range.mp hs).trans_le hj
    apply sum_congr rfl
    intro e _
    by_cases h : seen ω (s+1) e
    · unfold term est weight g
      rw [ha s st,(obs s st).2,agree s st e h,cn s st.le,cn (s+1) st,
        scales ω τ ha s st.le,scales ω τ ha (s+1) st]
    · have off : ¬seen τ (s+1) e := by
        rintro ⟨l,hl,eql⟩
        exact h ⟨l,hl,by rw [ha l (hl.trans_le st)]; exact eql⟩
      rw [noTerm ω s (st.trans_le ht) e h,noTerm τ s (st.trans_le ht) e off]

end AdaptiveFTRL.Foundations.SeenObjective
