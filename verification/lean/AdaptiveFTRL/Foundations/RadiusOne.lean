import Mathlib

namespace AdaptiveFTRL.Foundations.RadiusOne
set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 19000
open Finset MeasureTheory
open scoped Classical

/- Theorem 24. A single-player history tree with one distinguished path.
   The path can be followed with certainty by a feasible realization plan.
   For an arbitrary rule the probability of hitting each prefix is the
   product of its probabilities on the displayed sequence of menus. -/
theorem result (H : ℕ) (_hH : 0 < H) :
    let Record := ℕ × (Fin H → ℕ × ℕ)
    let B := fun k : Fin H → ℕ => ∑ j, (H-j.val)*k j
    let P := fun k : Fin H → ℕ => (j : Fin H) → Fin (k j + 1)
    let cut := fun (u : Fin H → ℕ) (n : ℕ) (x : P u) (j : Fin H) =>
      if j.val < n then x j else 0
    let record := fun (u : Fin H → ℕ) (j : Fin H) (z : P u) =>
      ((0:ℕ), fun i : Fin H => if i.val < j.val then (u i+1, (z i).val) else (0,0))
    let PathData := fun (k : Fin H → ℕ) (s : P k)
        (O E : Type) (ft : Fintype E) (own : E → O) (par : O → Option E)
        (dep : O → ℕ) (level : ℕ → Finset E) (prev : E → E) (next : ℕ → E → O)
        (live : ℕ → E) (code : O → Record) (num : E → ℕ) =>
      letI : Fintype E := ft
      let menu := fun x => univ.filter (fun e => own e = x)
      (∀ x, ∃ e, own e = x) ∧
      (∀ x, dep x < H) ∧
      (∀ x e, par x = some e → dep (own e) < dep x) ∧
      level 0 = {live 0} ∧
      (∀ t ≤ H, live t ∈ level t) ∧
      (∀ t < H, prev (live (t+1)) = live t) ∧
      (∀ t < H, ∀ e ∈ level (t+1), prev e ∈ level t ∧ own e = next t (prev e)) ∧
      (∀ t < H, ∀ e ∈ level t, par (next t e) = if t=0 then none else some e) ∧
      (∀ t < H, ∀ e ∈ level t, ∀ a, own a = next t e → a ∈ level (t+1) ∧ prev a = e) ∧
      (∑ j : Fin H, (level (j.val+1)).card) ≤ H + B k ∧
      (∀ x, Set.BijOn num (menu x : Set E) (Set.Iio (menu x).card)) ∧
      (∀ j : Fin H, (menu (own (live (j.val+1)))).card = k j + 1 ∧
        code (own (live (j.val+1))) = record k j (cut k j.val s) ∧
        num (live (j.val+1)) = (s j).val)
    ∀ (k : Fin H → ℕ) (s : P k)
        (O E : Type) (ft : Fintype E) (own : E → O) (par : O → Option E)
        (dep : O → ℕ) (level : ℕ → Finset E) (prev : E → E) (next : ℕ → E → O)
        (live : ℕ → E) (code : O → Record) (num : E → ℕ),
      PathData k s O E ft own par dep level prev next live code num →
      letI : Fintype E := ft
      let menu := fun x => univ.filter (fun e => own e = x)
      let m := fun (u : E → ℝ) x => (par x).elim (1:ℝ) u
      let Q := {u : E → ℝ | (∀ e, 0 ≤ u e) ∧ ∀ x, (∑ e ∈ menu x, u e) = m u x}
      let π := fun (u : E → ℝ) e =>
        if m u (own e) = 0 then 1 / ((menu (own e)).card:ℝ)
        else u e / m u (own e)
      let law := fun (f : E → ℝ) => Nat.rec (motive := fun _ => E → ℝ)
        (fun _ => 1) (fun _ prevLaw e => prevLaw (prev e) * f e)
      let ok := fun f => ∀ j : Fin H, (∑ e ∈ level (j.val+1), law f (j.val+1) e) = 1 ∧
        law f (j.val+1) (live (j.val+1)) ∈ Set.Icc (0:ℝ) 1
      (∀ u ∈ Q, ok (π u)) ∧
      (∃ u ∈ Q, ∀ j : Fin H, law (π u) (j.val+1) (live (j.val+1)) = 1) ∧
      (∀ d : Record → ℕ → ℕ → ℝ, (∀ h n, (∀ a : Fin (n+1), 0 ≤ d h (n+1) a.val) ∧
          (∑ a : Fin (n+1), d h (n+1) a.val) = 1) →
        let f := fun e => d (code (own e)) (menu (own e)).card (num e)
        ok f ∧ ∀ j : Fin H, law f (j.val+1) (live (j.val+1)) =
          ∏ i : Fin H, if i ≤ j then d (record k i (cut k i.val s)) (k i+1) (s i).val else 1) := by
  intro Record B P cut record PathData k s O E ft own par dep level prev next live code num hp
  let : Fintype E := ft
  intro menu m Q π law ok
  obtain ⟨hmenu,hdep,hpar,init,alive,back,ancestor,recallAt,extend,_,number,display⟩ := hp
  have mem (x e) : e ∈ menu x ↔ own e = x := by simp [menu]
  have size (x) : 0 < (menu x).card := by
    obtain ⟨e,he⟩ := hmenu x
    exact card_pos.mpr ⟨e,(mem x e).mpr he⟩
  have legal (t) (ht : t < H) : own (live (t+1)) = next t (live t) := by
    have eq := (ancestor t ht _ (alive (t+1) ht)).2
    rwa [back t ht] at eq
  have parent (t) (ht : t < H) : par (own (live (t+1))) =
      if t = 0 then none else some (live t) := by
    rw [legal t ht,recallAt t ht _ (alive t ht.le)]
  have normalize (f : E → ℝ) (nn : ∀ e, 0 ≤ f e)
      (total : ∀ x, (∑ e ∈ menu x, f e) = 1) : ok f := by
    have pn (t e) : 0 ≤ law f t e := by
      induction t generalizing e with
      | zero => exact zero_le_one
      | succ t ih => exact mul_nonneg (ih (prev e)) (nn e)
    have norm (t) (ht : t ≤ H) : (∑ e ∈ level t, law f t e) = 1 := by
      induction t with
      | zero => rw [init, sum_singleton]; rfl
      | succ t ih =>
        have projects : ∀ a ∈ level (t+1), prev a ∈ level t :=
          fun a ha => (ancestor t ht a ha).1
        rw [← sum_fiberwise_of_maps_to projects]
        refine (sum_congr rfl ?_).trans (ih (by omega))
        intro e he
        have fiber : (level (t+1)).filter (fun a => prev a = e) = menu (next t e) := by
          ext a
          rw [mem_filter,mem]
          constructor
          · rintro ⟨ha,rfl⟩
            exact (ancestor t ht a ha).2
          · exact extend t ht e he a
        rw [fiber]
        calc
          _ = ∑ a ∈ menu (next t e), law f t e * f a := by
            refine sum_congr rfl fun a ha => ?_
            change law f t (prev a) * f a = _
            rw [(extend t ht e he a ((mem _ _).mp ha)).2]
          _ = _ := by rw [← mul_sum,total,mul_one]
    intro j
    have sum := norm (j.val+1) j.isLt
    refine ⟨sum,pn (j.val+1) (live (j.val+1)),?_⟩
    exact (single_le_sum (f:=law f (j.val+1)) (fun e _ => pn (j.val+1) e)
      (alive (j.val+1) j.isLt)).trans_eq sum
  have mpos (u : E → ℝ) (hu : ∀ e, 0 ≤ u e) (x) : 0 ≤ m u x := by
    unfold m
    cases par x with
    | none => exact zero_le_one
    | some e => exact hu e
  constructor
  · intro u hu
    apply normalize
    · intro e
      unfold π
      split
      · exact one_div_nonneg.mpr (Nat.cast_nonneg _)
      · exact div_nonneg (hu.1 _) (mpos u hu.1 _)
    · intro x
      by_cases h : m u x = 0
      · calc
          _ = ∑ _e ∈ menu x, 1 / ((menu x).card:ℝ) := by
            refine sum_congr rfl fun a ha => ?_
            simp [π,(mem _ _).mp ha,h]
          _ = _ := by
            rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast (size x).ne')]
      · calc
          _ = ∑ e ∈ menu x, u e / m u x := by
            refine sum_congr rfl fun a ha => ?_
            simp [π,(mem _ _).mp ha,h]
          _ = _ := by rw [← sum_div,hu.2,div_self h]
  constructor
  · have increasing (i j : ℕ) (hij : i < j) (hj : j < H) :
        dep (own (live (i+1))) < dep (own (live (j+1))) := by
      induction j with
      | zero => omega
      | succ j ih =>
        have step := hpar _ (live (j+1)) ((parent (j+1) hj).trans (if_neg (by omega)))
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with lt | eq
        · exact (ih lt (by omega)).trans step
        · exact eq.symm ▸ step
    have pickExists (x) : ∃ e, own e = x ∧ ∀ t < H, own (live (t+1)) = x → e = live (t+1) := by
      by_cases has : ∃ j < H, own (live (j+1)) = x
      · obtain ⟨j,hj,hx⟩ := has
        refine ⟨_,hx,?_⟩
        intro t ht eq
        rcases lt_trichotomy j t with lt | same | gt
        · have bad := increasing j t lt ht
          rw [hx,eq] at bad
          exact (lt_irrefl _ bad).elim
        · exact same ▸ rfl
        · have bad := increasing t j gt hj
          rw [hx,eq] at bad
          exact (lt_irrefl _ bad).elim
      · obtain ⟨e,he⟩ := hmenu x
        exact ⟨e,he,fun t ht eq => (has ⟨t,ht,eq⟩).elim⟩
    choose pick chosen follows using pickExists
    have compat (u v : E → ℝ) (x) (agree : ∀ a, dep (own a) < dep x → u a = v a) :
        m u x = m v x := by
      unfold m
      cases eq : par x with
      | none => rfl
      | some a => exact agree a (hpar x a eq)
    have grow (n : ℕ) : ∃ u : E → ℝ, (∀ e, 0 ≤ u e) ∧ ∀ e, dep (own e) < n →
        u e = if e = pick (own e) then m u (own e) else 0 := by
      induction n with
      | zero => exact ⟨fun _ => 0,fun _ => le_rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
      | succ n ih =>
        obtain ⟨u,nn,eq⟩ := ih
        let v := fun e => if dep (own e) < n then u e
          else if e = pick (own e) then m u (own e) else 0
        have old (e) (he : dep (own e) < n) : v e = u e := if_pos he
        refine ⟨v,?_,?_⟩
        · intro e
          unfold v
          split
          · exact nn _
          · split
            · exact mpos _ nn _
            · exact le_rfl
        · intro e he
          rw [compat v u _ (fun b hb => old b (hb.trans_le (Nat.le_of_lt_succ he)))]
          by_cases h : dep (own e) < n
          · exact (old _ h).trans (eq _ h)
          · exact if_neg h
    obtain ⟨u,nn,eq⟩ := grow H
    have feasible : u ∈ Q := by
      refine ⟨nn,?_⟩
      intro x
      calc
        _ = ∑ e ∈ menu x, if e = pick x then m u x else 0 := by
          refine sum_congr rfl fun e he => ?_
          rw [eq e (hdep _),(mem _ _).mp he]
        _ = _ := by simp [mem,chosen]
    have full (t) (ht : t < H) : m u (own (live (t+1))) = 1 ∧ u (live (t+1)) = 1 := by
      suffices h : m u (own (live (t+1))) = 1 by
        refine ⟨h,?_⟩
        rw [eq _ (hdep _),if_pos (follows _ t ht rfl).symm,h]
      induction t with
      | zero => unfold m; rw [parent 0 ht,if_pos rfl]; rfl
      | succ t ih =>
        unfold m
        rw [parent (t+1) ht,if_neg (Nat.succ_ne_zero _)]
        change u (live (t+1)) = 1
        rw [eq _ (hdep _),if_pos (follows _ t (by omega) rfl).symm,ih (by omega)]
    have hit (t) (ht : t ≤ H) : law (π u) t (live t) = 1 := by
      induction t with
      | zero => rfl
      | succ t ih =>
        change law (π u) t (prev (live (t+1))) * π u (live (t+1)) = 1
        rw [back t ht,ih (by omega)]
        simp [π,(full t ht).1,(full t ht).2]
    exact ⟨u,feasible,fun j => hit _ j.isLt⟩
  intro d hd f
  have legalD (x) : (∀ e ∈ menu x, 0 ≤ f e) ∧ ∑ e ∈ menu x, f e = 1 := by
    have valid : ∀ n : ℕ, 0 < n → (∀ a : Fin n, 0 ≤ d (code x) n a.val) ∧
        (∑ a : Fin n, d (code x) n a.val) = 1 := by
      rintro (_|n) h
      · omega
      · exact hd (code x) n
    obtain ⟨pos,tot⟩ := valid (menu x).card (size x)
    have inside (e) (he : e ∈ menu x) : num e < (menu x).card := (number x).1 he
    have name (e) (he : e ∈ menu x) : f e = d (code x) (menu x).card (num e) := by
      unfold f
      rw [(mem x e).mp he]
    refine ⟨fun e he => (name e he).symm ▸ pos ⟨_,inside e he⟩,?_⟩
    refine Eq.trans ?_ tot
    refine sum_bij (fun e he => ⟨num e,inside e he⟩) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro a ha b hb eq
      exact (number x).2.1 ha hb (congrArg Fin.val eq)
    · intro a _
      obtain ⟨e,he,eq⟩ := (number x).2.2 a.isLt
      exact ⟨e,he,Fin.ext eq⟩
    · exact name
  refine ⟨normalize f (fun e => (legalD _).1 e ((mem _ _).mpr rfl)) (fun x => (legalD x).2),?_⟩
  let factor := fun i : Fin H => d (record k i (cut k i.val s)) (k i+1) (s i).val
  have hitProb (t) (ht : t ≤ H) : law f t (live t) =
      ∏ i : Fin H, if i.val < t then factor i else 1 := by
    induction t with
    | zero => simp [show law f 0 (live 0) = 1 from rfl]
    | succ t ih =>
      let j : Fin H := ⟨t,ht⟩
      have step (i : Fin H) :
          (if i.val < t+1 then factor i else 1) =
            (if i.val < t then factor i else 1) * (if j = i then factor i else 1) := by
        by_cases eq : j = i
        · subst i
          simp [j]
        · have ne : i.val ≠ t := fun v => eq (Fin.ext v.symm)
          simp only [if_neg eq,mul_one,show i.val < t+1 ↔ i.val < t by omega]
      have eval : f (live (t+1)) = factor j := by
        obtain ⟨width,info,index⟩ := display j
        change f (live (j.val+1)) = factor j
        unfold f factor
        rw [width,info,index]
      change law f t (prev (live (t+1))) * f (live (t+1)) = _
      rw [back t ht,ih (by omega),eval]
      simp only [step,prod_mul_distrib,Finset.prod_ite_eq,mem_univ,if_true]
  intro j
  simpa only [Nat.lt_succ_iff,Fin.le_def,factor] using hitProb (j.val+1) j.isLt

end AdaptiveFTRL.Foundations.RadiusOne
