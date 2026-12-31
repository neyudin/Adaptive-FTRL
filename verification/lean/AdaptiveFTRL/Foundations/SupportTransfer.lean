import Mathlib

namespace AdaptiveFTRL.Foundations.SupportTransfer
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 9800
open Finset
open scoped Classical

/- A record specifies conditional probabilities only at queries that can
   occur under a reference family of policies. A query contains the
   current menu and action at index zero, followed by its predecessors.
   If a record occurs in two hidden trees, the prescribed probabilities
   must agree on matching queries. Off the support, the construction
   checks the entire displayed menu and defaults to uniform play when
   necessary. The resulting rule also returns realization masses. -/
theorem result {R : Type} (H : ℕ)
    (P : R → (ℕ → Option (Finset (ℕ × ℕ) × (ℕ × ℕ))) → ℝ → Prop)
    (single : ∀ r p x y, P r p x → P r p y → x = y) :
    let Name := ℕ × ℕ
    let Path := ℕ → Option (Finset Name × Name)
    ∃ move mass : R → Path → ℝ,
      ∀ {D X : Type} [Fintype D] (own : D → X) (par : X → Option D) (dep : X → ℕ)
      (name : D → Name)
      (_hmenu : ∀ x, ∃ e, own e = x) (_hdep : ∀ x, dep x < H)
      (_hpar : ∀ x e, par x = some e → dep (own e) < dep x)
      (_hinj : Function.Injective name) (r : R),
      let menu := fun x => univ.filter (fun e => own e = x)
      let base := fun (u : D → ℝ) x => (par x).elim (1:ℝ) u
      let U := {u : D → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu x, u e) = base u x}
      let ancestors := Nat.rec (motive := fun _ => D → Option D)
        (fun e => some e) (fun _ prev e => (prev e).bind (fun a => par (own a)))
      let query := fun e n => (ancestors n e).map
        (fun a => ((menu (own a)).image name,name a))
      let play := fun (u : D → ℝ) e =>
        if base u (own e) = 0 then 1 / ((menu (own e)).card:ℝ) else u e / base u (own e)
      (∀ e, 0 ≤ move r (query e)) ∧
      (∀ x, ∑ e ∈ menu x, move r (query e) = 1) ∧
      (fun e => mass r (query e)) ∈ U ∧
      ∀ u ∈ U, (∀ e, P r (query e) (play u e)) →
        ∀ e, move r (query e) = play u e ∧ mass r (query e) = u e := by
  intro Name Path
  let raw := fun r p => if h : ∃ x, P r p x then h.choose else 0
  let tryMenu := fun r (p : Path) (A : Finset Name) a =>
    raw r (Function.update p 0 (some (A,a)))
  let ok := fun (A : Finset Name) (v : Name → ℝ) =>
    (∀ a ∈ A, 0 ≤ v a) ∧ ∑ a ∈ A, v a = 1
  let move := fun r (p : Path) => (p 0).elim (0:ℝ) (fun info =>
    if ok info.1 (tryMenu r p info.1) then tryMenu r p info.1 info.2
    else 1 / (info.1.card:ℝ))
  let weight := fun r => Nat.rec (motive := fun _ => Path → ℝ)
    (fun _ => 1) (fun _ prev p =>
      if p 0 = none then 1 else move r p * prev (fun n => p (n+1)))
  refine ⟨move,fun r => weight r H,?_⟩
  intro D X ft own par dep name hmenu hdep hpar hinj r menu base U ancestors query play
  have pos (x) : 0 < (menu x).card := by
    obtain ⟨e,he⟩ := hmenu x
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have invsum (x) : ∑ _e ∈ menu x, 1 / ((menu x).card:ℝ) = 1 := by
    rw [sum_const,nsmul_eq_mul,one_div,mul_inv_cancel₀]
    exact_mod_cast (pos x).ne'
  let A := fun x => (menu x).image name
  have zero (e) : query e 0 = some (A (own e),name e) := rfl
  have anc (e : D) (n) : ancestors (n+1) e =
      (par (own e)).bind (ancestors n) := by
    induction n with
    | zero => change par (own e) = (par (own e)).bind (fun a => some a)
              cases par (own e) <;> rfl
    | succ n ih =>
      change (ancestors (n+1) e).bind _ = _
      rw [ih]
      cases par (own e) <;> rfl
  have alter (e f : D) (he : own f = own e) :
      Function.update (query e) 0 (some (A (own e),name f)) = query f := by
    funext j
    cases j with
    | zero => rw [Function.update_self,zero,he]
    | succ j =>
      rw [Function.update_of_ne (Nat.succ_ne_zero _)]
      unfold query
      rw [anc,anc,he]
  let init := fun e => raw r (query e)
  let valid := fun x => (∀ e ∈ menu x, 0 ≤ init e) ∧ ∑ e ∈ menu x, init e = 1
  have checked (e : D) : ok (A (own e)) (tryMenu r (query e) (A (own e))) ↔ valid (own e) := by
    let x := own e
    let v := tryMenu r (query e) (A x)
    have alt (f) (hf : f ∈ menu x) : v (name f) = init f := by
      unfold v tryMenu init x
      rw [alter e f (mem_filter.mp hf).2]
    have sums : ∑ a ∈ A x, v a = ∑ f ∈ menu x, init f := by
      unfold A
      rw [sum_image hinj.injOn]
      exact sum_congr rfl alt
    change ((∀ a ∈ A x, 0 ≤ v a) ∧ ∑ a ∈ A x, v a = 1) ↔ _
    rw [sums]
    refine and_congr_left' ?_
    constructor
    · intro h f hf
      rw [← alt f hf]
      exact h (name f) (mem_image_of_mem name hf)
    · intro h a ha
      obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
      exact (alt f hf).symm ▸ h f hf
  let b := fun e => move r (query e)
  have cond (e : D) : b e = if valid (own e) then init e else
      1 / ((menu (own e)).card:ℝ) := by
    unfold b move
    rw [zero]
    change (if ok (A (own e)) (tryMenu r (query e) (A (own e))) then
      tryMenu r (query e) (A (own e)) (name e) else 1 / ((A (own e)).card:ℝ)) = _
    by_cases v : valid (own e)
    · rw [if_pos ((checked e).mpr v),if_pos v]
      unfold tryMenu init
      rw [alter e e rfl]
    · rw [if_neg (mt (checked e).mp v),if_neg v,
        show (A (own e)).card = (menu (own e)).card from card_image_of_injective _ hinj]
  have nn (e) : 0 ≤ b e := by
    rw [cond]
    split
    · rename_i h
      exact h.1 _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    · positivity
  have total (x) : ∑ e ∈ menu x, b e = 1 := by
    by_cases v : valid x
    · refine (sum_congr rfl ?_).trans v.2
      intro e he
      rw [cond,(mem_filter.mp he).2,if_pos v]
    · refine (sum_congr rfl ?_).trans (invsum x)
      intro e he
      rw [cond,(mem_filter.mp he).2,if_neg v]
  let q := fun e => weight r H (query e)
  have noneweight (p : Path) (hn : p 0 = none) (n : ℕ) : weight r n p = 1 := by
    cases n with
    | zero => rfl
    | succ n =>
      change (if p 0 = none then 1 else _) = _
      rw [if_pos hn]
  have recEq (e : D) (n) : weight r (n+1) (query e) =
      b e * base (fun f => weight r n (query f)) (own e) := by
    change (if query e 0 = none then 1 else move r (query e) *
      weight r n (fun j => query e (j+1))) = _
    rw [if_neg (by rw [zero]; simp)]
    unfold b base
    congr 1
    cases he : par (own e) with
    | none =>
      apply noneweight
      unfold query
      rw [anc,he]
      rfl
    | some a =>
      have tails : (fun j => query e (j+1)) = query a := by
        funext j
        unfold query
        rw [anc,he]
        rfl
      rw [tails]
      rfl
  have stable (n) (e : D) (lt : dep (own e) < n) :
      ∀ k, dep (own e) < k → weight r n (query e) = weight r k (query e) := by
    induction n generalizing e with
    | zero => omega
    | succ n ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        rw [recEq,recEq]
        unfold base
        cases hh : par (own e) with
        | none => rfl
        | some a =>
          have ha := hpar _ _ hh
          exact congrArg (b e * ·) (ih a (by omega) k (by omega))
  have recur (e) : q e = b e * base q (own e) := by
    exact (stable H e (hdep _) (H+1) (by have := hdep (own e); omega)).trans (recEq e H)
  have qpos (n) (e : D) (lt : dep (own e) < n) : 0 ≤ q e := by
    induction n generalizing e with
    | zero => omega
    | succ n ih =>
      rw [recur]
      refine mul_nonneg (nn e) ?_
      unfold base
      cases he : par (own e) with
      | none => exact zero_le_one
      | some a => exact ih a (lt_of_lt_of_le (hpar _ _ he) (Nat.le_of_lt_succ lt))
  have qok : q ∈ U := by
    refine ⟨fun e => qpos H e (hdep _),?_⟩
    intro x
    calc
      ∑ e ∈ menu x, q e = ∑ e ∈ menu x, b e * base q x := by
        apply sum_congr rfl
        intro e he
        rw [recur,(mem_filter.mp he).2]
      _ = base q x := by rw [← sum_mul,total,one_mul]
  refine ⟨nn,total,qok,?_⟩
  intro u hu req
  have prescribed (e) : init e = play u e := by
    have hex : ∃ a, P r (query e) a := ⟨_,req e⟩
    unfold init raw
    rw [dif_pos hex]
    exact single _ _ _ _ hex.choose_spec (req e)
  have bn (x) : 0 ≤ base u x := by
    rw [← hu.2 x]
    exact sum_nonneg (fun e _ => hu.1 e)
  have isValid (x) : valid x := by
    constructor
    · intro e _
      rw [prescribed]
      unfold play
      split
      · positivity
      · exact div_nonneg (hu.1 _) (bn _)
    · by_cases eq : base u x = 0
      · refine (sum_congr rfl ?_).trans (invsum x)
        intro e he
        rw [prescribed]
        unfold play
        rw [(mem_filter.mp he).2,if_pos eq]
      · calc
          ∑ e ∈ menu x, init e = ∑ e ∈ menu x, u e / base u x := by
            refine sum_congr rfl ?_
            intro e he
            rw [prescribed]
            unfold play
            rw [(mem_filter.mp he).2,if_neg eq]
          _ = 1 := by rw [← sum_div,hu.2 x,div_self eq]
  have beh (e) : b e = play u e := by rw [cond,if_pos (isValid _),prescribed]
  have urec (e) : u e = b e * base u (own e) := by
    rw [beh]
    unfold play
    by_cases eq : base u (own e) = 0
    · rw [if_pos eq,eq,mul_zero]
      have h := single_le_sum (f:=u) (fun f _ => hu.1 f)
        (show e ∈ menu (own e) from mem_filter.mpr ⟨mem_univ _,rfl⟩)
      exact le_antisymm (h.trans (hu.2 _ ▸ eq.le : (∑ f ∈ menu (own e), u f) ≤ 0)) (hu.1 e)
    · rw [if_neg eq,div_mul_cancel₀ _ eq]
  have agree (n) (e : D) (lt : dep (own e) < n) : q e = u e := by
    induction n generalizing e with
    | zero => omega
    | succ n ih =>
      rw [recur,urec]
      unfold base
      cases he : par (own e) with
      | none => rfl
      | some a =>
        exact congrArg (b e * ·) (ih a (lt_of_lt_of_le (hpar _ _ he) (Nat.le_of_lt_succ lt)))
  exact fun e => ⟨beh e,agree H e (hdep _)⟩

end AdaptiveFTRL.Foundations.SupportTransfer
