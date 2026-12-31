import Mathlib

namespace AdaptiveFTRL.Foundations.Forest
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Finset

/- Sections 2.2 and 3 and Appendix G. A finite perfect-recall forest is
   presented by its information sets X, their menu sizes n, and one
   preceding action (or none) per information set. Depth strictly increases
   along each edge. R contains the recorded menus and all their ancestors.
   A partial plan is a table with arbitrary entries outside R. Feasibility
   there depends only on the recorded entries. The objective includes any
   coordinate terms that vanish identically off R. It may also vanish at
   any recorded coordinates, in particular at all nonterminal depths.

   The extension is built one level at a time. It preserves all recorded
   entries, obeys flow and induces a behavioral strategy uniform at every
   unseen or zero-parent menu. The feasible objective values coincide, and
   the extension is a full minimizer exactly when the partial plan minimizes
   on R. The full feasible set is nonempty, compact and convex, and every
   continuous objective on it attains its minimum. This is specialized
   to the shifted entropy objective in its compressed form. -/
theorem part1 {X : Type} [Fintype X] (n : X → ℕ) (hn : ∀ x, 0 < n x)
    (parent : X → Option ((x : X) × Fin (n x)))
    (depth : X → ℕ)
    (hdepth : ∀ x e, parent x = some e → depth e.1 < depth x)
    (R : Finset X)
    (hR : ∀ x ∈ R, ∀ e, parent x = some e → e.1 ∈ R)
    (φ : ∀ x, Fin (n x) → ℝ → ℝ)
    (hoff : ∀ x ∉ R, ∀ a u, φ x a u = 0) :
    let P := (x : X) → Fin (n x) → ℝ
    let m := fun (q : P) x => (parent x).elim (1:ℝ) (fun e => q e.1 e.2)
    let flow := fun (q : P) x =>
      (∀ a, 0 ≤ q x a) ∧ (∑ a, q x a) = m q x
    let feasible := fun (S : Finset X) (q : P) => ∀ x ∈ S, flow q x
    let F := fun (S : Finset X) (q : P) => ∑ x ∈ S, ∑ a, φ x a (q x a)
    let optimal := fun (S : Finset X) (q : P) =>
      feasible S q ∧ ∀ v, feasible S v → F S q ≤ F S v
    (∀ v, feasible univ v → feasible R v ∧ F R v = F univ v) ∧
    (∀ u, feasible R u → ∃ q π : P,
       feasible univ q ∧ (∀ x ∈ R, q x = u x) ∧
       (∀ x, (∀ a, 0 ≤ π x a ∧ q x a = m q x * π x a) ∧
          (∑ a, π x a) = 1 ∧
          (x ∉ R ∨ m q x = 0 → ∀ a, π x a = 1/(n x:ℝ))) ∧
       F univ q = F R u ∧ (optimal univ q ↔ optimal R u)) ∧
    (F univ '' {q | feasible univ q}) = (F R '' {u | feasible R u}) ∧
    (let Q := {q | feasible univ q}
     Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧
      (∀ f : P → ℝ, ContinuousOn f Q → ∃ q ∈ Q, IsMinOn f Q q) ∧
      ∀ c : ℝ, 0 < c → ∀ G W : P, ∃ q ∈ Q, IsMinOn
       (fun u : P => ∑ x, ∑ a, (G x a * u x a +
         W x a * (u x a + c) * (Real.log (u x a + c) - 1))) Q q) := by
  classical
  intro P m flow feasible F optimal
  have pn (x : X) : 0 < (n x : ℝ) := by exact_mod_cast hn x
  have restr (v : P) (hv : feasible univ v) : feasible R v ∧ F R v = F univ v := by
    refine ⟨fun x _ => hv x (mem_univ _), ?_⟩
    unfold F
    exact sum_subset (subset_univ R) (fun x _ hx => sum_eq_zero fun a _ => hoff x hx a _)
  have realize (S : Finset X)
      (closed : ∀ x ∈ S, ∀ e, parent x = some e → e.1 ∈ S)
      (u : P) (hu : feasible S u) :
      ∃ q : P, feasible univ q ∧ (∀ x ∈ S, q x = u x) ∧
        (∀ x ∉ S, ∀ a, q x a = m q x / (n x:ℝ)) := by
    have aux (t : ℕ) : ∃ v : P, (∀ x ∈ S, v x = u x) ∧
        ∀ x, depth x < t → flow v x ∧ (x ∉ S → ∀ a, v x a = m v x / (n x:ℝ)) := by
      induction t with
      | zero => exact ⟨u,fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ t ih =>
        obtain ⟨v,hv,done⟩ := ih
        let z : P := fun x a =>
          if depth x = t ∧ x ∉ S then m v x / (n x:ℝ) else v x a
        have keep (x : X) (hx : x ∈ S) : z x = u x := by
          funext a
          simp [z,hx,hv x hx]
        have old (x : X) (hx : depth x < t) : z x = v x := by
          funext a
          simp [z,hx.ne]
        have prior (x : X) (hx : depth x ≤ t) : m z x = m v x ∧ 0 ≤ m v x := by
          unfold m
          cases h : parent x with
          | none => simp
          | some e =>
            have he := (hdepth x e h).trans_le hx
            rw [Option.elim_some,Option.elim_some,old e.1 he]
            exact ⟨rfl,(done e.1 he).1.1 e.2⟩
        refine ⟨z,keep,?_⟩
        intro x hx
        obtain ⟨hm,hpos⟩ := prior x (Nat.le_of_lt_succ hx)
        by_cases k : x ∈ S
        · have mp : m z x = m u x := by
            unfold m
            cases h : parent x with
            | none => rfl
            | some e => simp [keep e.1 (closed x k e h)]
          refine ⟨?_,fun h => (h k).elim⟩
          unfold flow
          rw [keep x k,mp]
          exact hu x k
        rcases (Nat.le_of_lt_succ hx).eq_or_lt with he | he
        · have uniform (a : Fin (n x)) : z x a = m v x / (n x:ℝ) := by
            simp [z,he,k]
          refine ⟨⟨fun a => ?_,?_⟩,fun _ a => ?_⟩
          · rw [uniform]; exact div_nonneg hpos (pn x).le
          · simp_rw [uniform]
            rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
              mul_div_cancel₀ _ (pn x).ne',hm]
          · rw [uniform,hm]
        · unfold flow
          rw [old x he,hm]
          exact done x he
    obtain ⟨q,hq,allx⟩ := aux (univ.sup depth + 1)
    have all (x : X) := allx x (Nat.lt_succ_of_le (le_sup (f := depth) (mem_univ x)))
    have feas : feasible univ q := fun x _ => (all x).1
    exact ⟨q,feas,hq,fun x k => (all x).2 k⟩
  have extend (u : P) (hu : feasible R u) :
      ∃ q : P, feasible univ q ∧ (∀ x ∈ R, q x = u x) ∧
        (∀ x ∉ R, ∀ a, q x a = m q x / (n x:ℝ)) ∧ F univ q = F R u := by
    obtain ⟨q,feas,hq,uniform⟩ := realize R hR u hu
    refine ⟨q,feas,hq,uniform,?_⟩
    rw [← (restr _ feas).2]
    exact sum_congr rfl fun x hx => by rw [hq x hx]
  refine ⟨restr,?_,?_,?_⟩
  · intro u hu
    obtain ⟨q,hq,same,uniform,eq⟩ := extend u hu
    let π : P := fun x a => if m q x = 0 then 1/(n x:ℝ) else q x a / m q x
    refine ⟨q,π,hq,same,?_,eq,?_⟩
    · intro x
      obtain ⟨nn,sm⟩ := hq x (mem_univ x)
      have mp : 0 ≤ m q x := sm ▸ sum_nonneg (fun a _ => nn a)
      by_cases null : m q x = 0
      · have zero (a : Fin (n x)) : q x a = 0 := by
          apply le_antisymm _ (nn a)
          exact (single_le_sum (f := q x) (fun b _ => nn b) (mem_univ a)).trans_eq (sm.trans null)
        refine ⟨fun a => ⟨?_,?_⟩,?_,fun _ a => ?_⟩
        · simp only [π,if_pos null]; positivity
        · rw [zero,null,zero_mul]
        · simp only [π,if_pos null,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          exact mul_div_cancel₀ _ (pn x).ne'
        · simp [π,null]
      · simp only [π,if_neg null]
        refine ⟨fun a => ⟨div_nonneg (nn a) mp,(mul_div_cancel₀ _ null).symm⟩,?_,?_⟩
        · rw [← sum_div,sm,div_self null]
        · intro h a
          rw [uniform x (h.resolve_right null) a,div_right_comm,div_self null]
    · constructor
      · intro h
        refine ⟨hu,?_⟩
        intro v hv
        obtain ⟨z,hz,_,_,ez⟩ := extend v hv
        rw [← eq,← ez]
        exact h.2 z hz
      · intro h
        refine ⟨hq,?_⟩
        intro v hv
        rw [eq,← (restr _ hv).2]
        exact h.2 v (restr _ hv).1
  · apply Set.Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨v,(restr _ hv).1,(restr _ hv).2⟩
    · rintro _ ⟨v,hv,rfl⟩
      obtain ⟨q,hq,_,_,eq⟩ := extend v hv
      exact ⟨q,hq,eq⟩

  · intro Q
    have nonempty : Q.Nonempty := by
      obtain ⟨q,hq,_,_⟩ := realize ∅ (by simp) 0 (by simp [feasible])
      exact ⟨q,hq⟩
    have closed : IsClosed Q := by
      unfold Q feasible flow
      simp only [Set.ofPred_forall,Set.ofPred_and]
      apply isClosed_iInter
      intro x
      apply isClosed_iInter
      intro _
      apply IsClosed.inter
      · apply isClosed_iInter
        intro a
        exact isClosed_le continuous_const (by fun_prop)
      · apply isClosed_eq (by fun_prop)
        unfold m
        cases parent x with
        | none => exact continuous_const
        | some e => simp only [Option.elim_some]; fun_prop
    have bounded : Q ⊆ Set.Icc (0 : P) 1 := by
      intro q hq
      refine ⟨fun x a => (hq x (mem_univ x)).1 a,?_⟩
      have aux (t : ℕ) : ∀ x, depth x < t → ∀ a, q x a ≤ 1 := by
        induction t with
        | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
        | succ t ih =>
          intro x hx a
          obtain ⟨nn,sm⟩ := hq x (mem_univ x)
          refine (single_le_sum (f := q x) (fun b _ => nn b) (mem_univ a)).trans
            (sm.le.trans ?_)
          unfold m
          cases h : parent x with
          | none => exact le_rfl
          | some e => exact ih e.1 ((hdepth x e h).trans_le (Nat.le_of_lt_succ hx)) e.2
      exact fun x a => aux (depth x + 1) x (Nat.lt_succ_self _) a
    have cp : IsCompact Q := isCompact_Icc.of_isClosed_subset closed bounded
    refine ⟨nonempty,cp,?_,fun f hf => cp.exists_isMinOn nonempty hf,?_⟩
    case refine_2 =>
      intro c hc G W
      apply cp.exists_isMinOn nonempty
      apply continuousOn_finsetSum
      intro x _
      apply continuousOn_finsetSum
      intro a _
      have log : ContinuousOn (fun u : P => Real.log (u x a + c)) Q := by
        apply ContinuousOn.log (by fun_prop)
        exact fun u hu => (add_pos_of_nonneg_of_pos ((bounded hu).1 x a) hc).ne'
      exact ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop)
        (log.sub continuousOn_const))
    intro q hq z hz a b ha hb hab x hx
    obtain ⟨nn,sm⟩ := hq x hx
    obtain ⟨pn,pm⟩ := hz x hx
    refine ⟨fun e => add_nonneg (mul_nonneg ha (nn e)) (mul_nonneg hb (pn e)),?_⟩
    change (∑ e, (a * q x e + b * z x e)) = m (a • q + b • z) x
    rw [sum_add_distrib,← mul_sum,← mul_sum,sm,pm]
    unfold m
    cases parent x with
    | none => simpa using hab
    | some e => rfl

/- At one coordinate, t counts completed episodes. The stored count is
   updated from the sampling indicator Y, posted mass q and offset
   numerator b. The scale r can change without a visit. The first
   conclusion supplies the support condition above. The second gives
   the exact additive constant in the stored objective. -/
theorem part2 (T : ℕ) (c : ℝ) (hc : 0 < c)
    (Y q b z r N : ℕ → ℝ)
    (hq : ∀ t < T, 0 ≤ q t) (hN : N 0 = 0)
    (upd : ∀ t < T, N (t+1) = N t + Y t / (q t + b t / (1 + N t))) :
    let w := fun t => r t * (if 0 < N t then 1 + N t else 0)
    let d := fun t => w (t+1) - w t
    let G := ∑ t ∈ range T, z t * (Y t / (q t + b t / (1 + N t)))
    let ξ := ∑ t ∈ range T, d t * Real.log (q t + c)
    let B := fun u v => (u + c) * Real.log ((u + c)/(v + c)) - u + v
    let F := fun u => G * u + ∑ t ∈ range T, d t * B u (q t)
    ((∀ t < T, Y t = 0) →
      (∀ t ≤ T, N t = 0 ∧ w t = 0) ∧ G = 0 ∧ ∀ u, F u = 0) ∧
    ∀ u, 0 ≤ u → F u =
      (G - ξ)*u + w T*(u + c)*(Real.log (u + c) - 1) +
        ((∑ t ∈ range T, d t * (q t + c)) - c * ξ) := by
  intro w d G ξ B F
  constructor
  · intro nohit
    have counts (t : ℕ) (ht : t ≤ T) : N t = 0 := by
      induction t with
      | zero => exact hN
      | succ t ih =>
        rw [upd t ht,nohit t ht,zero_div,add_zero]
        exact ih (by omega)
    have wt (t : ℕ) (ht : t ≤ T) : w t = 0 := by simp [w,counts t ht]
    have loss : G = 0 := sum_eq_zero fun t ht => by simp [nohit t (mem_range.mp ht)]
    refine ⟨fun t ht => ⟨counts t ht,wt t ht⟩,loss,?_⟩
    intro u
    unfold F
    rw [loss,zero_mul,zero_add]
    refine sum_eq_zero fun t ht => ?_
    have h := mem_range.mp ht
    simp [d,wt (t + 1) h,wt t h.le]
  · intro u hu
    have total : ∑ t ∈ range T, d t = w T := by
      unfold d
      rw [sum_range_sub w,show w 0 = 0 by simp [w,hN],sub_zero]
    have expand : (∑ t ∈ range T, d t * B u (q t)) =
        w T * ((u + c) * (Real.log (u + c) - 1)) -
        ξ * (u + c) + ∑ t ∈ range T, d t * (q t + c) := by
      rw [← total]
      unfold ξ
      rw [sum_mul,sum_mul,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      unfold B
      rw [Real.log_div (add_pos_of_nonneg_of_pos hu hc).ne'
        (add_pos_of_nonneg_of_pos (hq t (mem_range.mp ht)) hc).ne']
      ring
    unfold F
    rw [expand]
    ring

/- Running sums at a menu of size n. p is its incoming mass, with
   p = 1 at roots. At first discovery the cumulative outgoing masses
   can be initialized from the single cumulative incoming mass. The
   distribution obtained by normalizing the final sums implements
   the averaged realization plan, including at a zero parent. -/
theorem result (n T : ℕ) (hn : 0 < n) (hT : 0 < T)
    (p : ℕ → ℝ) (q : ℕ → Fin n → ℝ)
    (hq : ∀ t < T, ∀ a, 0 ≤ q t a)
    (flow : ∀ t < T, ∑ a, q t a = p t) :
    let M := fun t => ∑ i ∈ range t, p i
    let S := fun t a => ∑ i ∈ range t, q i a
    let π := fun a => if M T = 0 then 1/(n:ℝ) else S T a / M T
    (∀ t ≤ T, (∑ a, S t a) = M t ∧
       ((∀ i < t, p i = 1) → M t = t) ∧
       ((∀ i < t, ∀ a, q i a = p i * (1/(n:ℝ))) → ∀ a, S t a = M t / n)) ∧
    (∀ t < T, ∀ a, S (t+1) a = S t a + q t a) ∧
    (∀ a, 0 ≤ π a ∧ S T a / T = (M T / T) * π a) ∧
    (∑ a, π a) = 1 ∧ (∑ a, S T a / T) = M T / T ∧
    (0 ≤ M T / T) := by
  intro M S π
  have sm (t : ℕ) (ht : t ≤ T) : (∑ a, S t a) = M t := by
    unfold S
    rw [sum_comm]
    exact sum_congr rfl fun i hi => flow i ((mem_range.mp hi).trans_le ht)
  have nn (a : Fin n) : 0 ≤ S T a :=
    sum_nonneg fun i hi => hq i (mem_range.mp hi) a
  have mp : 0 ≤ M T := by
    rw [← sm T le_rfl]
    exact sum_nonneg fun a _ => nn a
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have tp : 0 < (T : ℝ) := by exact_mod_cast hT
  refine ⟨?_,fun t _ a => sum_range_succ _ _,?_,?_,?_,div_nonneg mp tp.le⟩
  · intro t ht
    refine ⟨sm t ht,?_,?_⟩
    · intro root
      unfold M
      rw [sum_congr rfl (fun i hi => root i (mem_range.mp hi))]
      simp
    · intro uniform a
      unfold S M
      rw [sum_div]
      exact sum_congr rfl fun i hi => by rw [uniform i (mem_range.mp hi),mul_one_div]
  · intro a
    by_cases h : M T = 0
    · have ha : S T a = 0 :=
        le_antisymm ((single_le_sum (f := S T) (fun b _ => nn b) (mem_univ a)).trans_eq
          ((sm T le_rfl).trans h)) (nn a)
      simp [π,h,ha]
    · simp only [π,if_neg h]
      refine ⟨div_nonneg (nn a) mp,?_⟩
      field_simp
  · by_cases h : M T = 0
    · simp only [π,if_pos h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_div_cancel₀ _ np.ne'
    · simp only [π,if_neg h,← sum_div,sm T le_rfl,div_self h]
  · rw [← sum_div,sm T le_rfl]

end AdaptiveFTRL.Foundations.Forest
