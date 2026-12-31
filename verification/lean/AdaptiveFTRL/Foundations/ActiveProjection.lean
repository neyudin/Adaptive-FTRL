import Mathlib

namespace AdaptiveFTRL.Foundations.ActiveProjection
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500
open Finset Real

/- Active suffix for the depth and total budget bounds.
   A full trajectory has S initial stages at which the player's feasible
   realization plans coincide, followed by K retained stages. Coordinates
   that are never used can be padded with zero. Every terminal coordinate
   appearing in a leaf is attainable with own mass one. For K = 0 the
   terminal mass on every such leaf is one, represented by none.

   This proves projection of the actual FTRL objective, updates, counts,
   averaged plans and all linear loss differences. In particular K can be
   zero. No resulting equality of objectives or minimizers is assumed.
   The terminal-only formulation allowing arbitrary earlier choices is
   treated separately below. -/
theorem part1 {E Z : Type} [Fintype E] [DecidableEq E] (T S K : ℕ) (I κ m : ℝ)
    (Q : Set (Fin (S+K) × E → ℝ)) (hcv : Convex ℝ Q) (hcp : IsCompact Q)
    (hbox : ∀ x ∈ Q, ∀ e, x e ∈ Set.Icc (0:ℝ) 1)
    (fixed : ∀ x ∈ Q, ∀ y ∈ Q, ∀ h : Fin S, ∀ e,
      x (Fin.castAdd K h,e) = y (Fin.castAdd K h,e))
    (leaf : Z → Fin (S+K) × E) (last : ∀ o, (leaf o).1.val + 1 = S+K)
    (reach : ∀ o, ∃ x ∈ Q, x (leaf o) = 1)
    (q n : ℕ → Fin (S+K) × E → ℝ) (pick : ℕ → Fin (S+K) → E)
    (z : ℕ → Fin (S+K) → ℝ) (feas : ∀ t ≤ T, q t ∈ Q) :
    let keep := fun a : Fin K × E => (Fin.natAdd S a.1, a.2)
    let project := LinearMap.funLeft ℝ ℝ keep
    let P := project '' Q
    let q' := fun t => project (q t)
    let n' := fun t => project (n t)
    let a' := fun t (h : Fin K) => pick t (Fin.natAdd S h)
    let z' := fun t (h : Fin K) => z t (Fin.natAdd S h)
    let c := m/(3*m+2*(T:ℝ))
    let B := fun x v : ℝ => (x+c)*(log (x+c) - log (v+c)) - x+v
    let r := fun (H : ℕ) (a : ℕ → Fin H → E) (h : Fin H) t =>
      √((1+(((range t).image fun s => a s h).card:ℝ))/T)
    let g := fun (H : ℕ) a (v : ℕ → Fin H × E → ℝ) t (i : Fin H × E) =>
      (4*I + κ / r H a i.1 t) / (m + v t i)
    let d := fun (H : ℕ) (a : ℕ → Fin H → E) (v x : ℕ → Fin H × E → ℝ)
        t (i : Fin H × E) =>
      if a t i.1 = i.2 then 1/(x t i + g H a v t i) else 0
    let lam := fun (H : ℕ) a (v : ℕ → Fin H × E → ℝ) t (i : Fin H × E) =>
      r H a i.1 t * ((if 0 < v t i then m else 0) + v t i)
    let F := fun (H : ℕ) (a : ℕ → Fin H → E) (v x : ℕ → Fin H × E → ℝ)
        (y : ℕ → Fin H → ℝ) (t : ℕ) (u : Fin H × E → ℝ) =>
      ∑ s ∈ range t, ∑ i, (u i * (if i.2 = a s i.1 then y s i.1/(x s i + g H a v s i) else 0) +
        (lam H a v (s+1) i - lam H a v s i) * B (u i) (x s i))
    let full := F (S+K) pick n q z
    let small := F K a' n' q' z'
    let loss := fun (H : ℕ) (u l : Fin H × E → ℝ) => ∑ h, ∑ e, u (h,e) * l (h,e)
    (∀ i, n 0 i = 0) →
    (∀ t < T, ∀ i, n (t+1) i = n t i + d (S+K) pick n q t i) →
    Convex ℝ P ∧ IsCompact P ∧ (∀ x ∈ P, ∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ t ≤ T, q' t ∈ P) ∧
    (∀ i, n' 0 i = 0) ∧
    (∀ t < T, ∀ i, n' (t+1) i = n' t i + d K a' n' q' t i) ∧
    (∀ t ≤ T, (∀ u ∈ Q, full t (q t) ≤ full t u) ↔
      (∀ u ∈ P, small t (q' t) ≤ small t u)) ∧
    project (∑ t : Fin T, (T:ℝ)⁻¹ • q t.val) = ∑ t : Fin T, (T:ℝ)⁻¹ • q' t.val ∧
    (∀ p : Fin (S+K) × E → ℝ, (∀ u ∈ Q, ∀ h, ∑ e, u (h,e)*p (h,e) = 1) →
      ∀ v ∈ P, ∀ h, ∑ e, v (h,e)*project p (h,e) = 1) ∧
    (∀ u ∈ Q, ∀ v ∈ Q, ∀ l, loss K (project u) (project l) - loss K (project v) (project l) =
      loss (S+K) u l - loss (S+K) v l) ∧
    (K = 0 → ∀ u ∈ Q, ∀ v ∈ Q, ∀ l, loss (S+K) u l = loss (S+K) v l) ∧
    (∃ ix : Z → Option (Fin K × E), ∀ u ∈ Q, ∀ o,
      (ix o).elim (1:ℝ) (project u) = u (leaf o)) := by
  intro keep project P q' n' a' z' c B r g d lam F full small loss hn0 step
  have restrictCost (u v) (hu : u ∈ Q) (hv : v ∈ Q)
      (f : Fin (S+K) × E → ℝ → ℝ) :
      (∑ i, f i (u i)) - ∑ i, f i (v i) =
      (∑ j, f (keep j) (project u j)) - ∑ j, f (keep j) (project v j) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, Fintype.sum_prod_type, Fin.sum_univ_add,
        Fintype.sum_prod_type (fun j => f (keep j) (project u j) - f (keep j) (project v j))]
    have zero : ∑ h : Fin S, ∑ e, (f (Fin.castAdd K h,e) (u (Fin.castAdd K h,e)) -
        f (Fin.castAdd K h,e) (v (Fin.castAdd K h,e))) = 0 := by
      exact sum_eq_zero fun h _ => sum_eq_zero fun e _ => by rw [fixed u hu v hv h e, sub_self]
    rw [zero,zero_add]
    rfl
  have objectives (t : ℕ) (u v) (hu : u ∈ Q) (hv : v ∈ Q) :
      full t u - full t v = small t (project u) - small t (project v) := by
    unfold full small F
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    exact restrictCost u v hu hv (fun i x =>
      x * (if i.2 = pick s i.1 then z s i.1/(q s i + g (S+K) pick n s i) else 0) +
        (lam (S+K) pick n (s+1) i - lam (S+K) pick n s i) * B x (q s i))
  have gap (u) (hu : u ∈ Q) (v) (hv : v ∈ Q) (l) :
      loss K (project u) (project l) - loss K (project v) (project l) = loss (S+K) u l - loss (S+K) v l := by
    have eq := restrictCost u v hu hv (fun i x => x * l i)
    simp only [Fintype.sum_prod_type] at eq
    exact eq.symm
  have cont : Continuous project := by
    exact continuous_pi fun i => continuous_apply (keep i)
  refine ⟨hcv.linear_image project, hcp.image cont, ?_, fun t ht => ⟨q t,feas t ht,rfl⟩,
    fun i => hn0 (keep i),fun t ht i => step t ht (keep i),?_,?_,?_,gap,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ i
    exact hbox x hx (keep i)
  · intro t ht
    have opt (u) (hu : u ∈ Q) :
        full t (q t) ≤ full t u ↔ small t (q' t) ≤ small t (project u) := by
      rw [← sub_nonpos, objectives t _ _ (feas t ht) hu, sub_nonpos]
    constructor
    · rintro good _ ⟨u,hu,rfl⟩
      exact (opt u hu).mp (good u hu)
    · intro good u hu
      exact (opt u hu).mpr (good _ ⟨u,hu,rfl⟩)
  · simp only [map_sum,map_smul,q']
  · rintro p hp _ ⟨u,hu,rfl⟩ h
    exact hp u hu (Fin.natAdd S h)
  · intro h u hu v hv l
    have eq := gap u hu v hv l
    subst K
    apply sub_eq_zero.mp
    rw [← eq]
    simp [loss]
  · by_cases hk : K = 0
    · refine ⟨fun _ => none, ?_⟩
      intro u hu o
      obtain ⟨v,hv,one⟩ := reach o
      let h : Fin S := ⟨(leaf o).1.val, by have := last o; omega⟩
      have hh : (Fin.castAdd K h, (leaf o).2) = leaf o := by
        exact Prod.ext (Fin.ext rfl) rfl
      have eq := fixed v hv u hu h (leaf o).2
      rw [hh,one] at eq
      exact eq
    · let j : Fin K := ⟨K-1, by omega⟩
      refine ⟨fun o => some (j,(leaf o).2), ?_⟩
      intro u _ o
      have h : keep (j,(leaf o).2) = leaf o := by
        refine Prod.ext ?_ rfl
        apply Fin.ext
        change S+(K-1) = (leaf o).1.val
        have := last o
        omega
      exact congrArg u h

/- Corollary 4. The projection of a feasible plan must retain the
   constraints that link its terminal masses to earlier choices. The
   ambient domain can contain arbitrary earlier-stage variables. In
   particular no identification of these variables across plans is
   needed. A (Fin 1 × E) vector records all terminal coordinates. The
   objective f below can be any terminal FTRL objective. A loss ℓ may
   also carry known offsets c t in addition to the terminal coefficients.
   The final statement transfers all loss differences, and the actual
   gap of the averaged recommended plans via equality of payoff ranges. -/
theorem part2 {X Y E D : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype D]
    (T : ℕ) (Q : Set (X → ℝ)) (P : Set (Y → ℝ))
    (hQ : Convex ℝ Q) (hP : Convex ℝ P) (cQ : IsCompact Q) (cP : IsCompact P)
    (ix : E → X) (iy : D → Y)
    (q : Fin T → X → ℝ) (p : Fin T → Y → ℝ)
    (J : (E → ℝ) → (D → ℝ) → ℝ)
    (L : Fin T → E → ℝ) (c : Fin T → ℝ) :
    let V := Fin 1 × E → ℝ
    let W := Fin 1 × D → ℝ
    let a := LinearMap.funLeft ℝ ℝ (fun i : Fin 1 × E => ix i.2)
    let b := LinearMap.funLeft ℝ ℝ (fun i : Fin 1 × D => iy i.2)
    let Q' := a '' Q
    let P' := b '' P
    let U := fun x y => J (fun i => x (ix i)) (fun j => y (iy j))
    let U' := fun (x : V) (y : W) => J (fun i => x (0,i)) (fun j => y (0,j))
    let qbar := ∑ t, (T:ℝ)⁻¹ • q t
    let pbar := ∑ t, (T:ℝ)⁻¹ • p t
    let qbar' := ∑ t, (T:ℝ)⁻¹ • a (q t)
    let pbar' := ∑ t, (T:ℝ)⁻¹ • b (p t)
    let loss := fun t (x : X → ℝ) => c t + ∑ i, x (ix i) * L t i
    let loss' := fun t (x : V) => ∑ h : Fin 1, ∑ i, x (h,i) * L t i
    Convex ℝ Q' ∧ IsCompact Q' ∧ Convex ℝ P' ∧ IsCompact P' ∧
    (∀ (f : V → ℝ) (u : X → ℝ), IsMinOn (fun x => f (a x)) Q u ↔ IsMinOn f Q' (a u)) ∧
    (∀ (f : W → ℝ) (v : Y → ℝ), IsMinOn (fun y => f (b y)) P v ↔ IsMinOn f P' (b v)) ∧
    (∀ x ∈ Q', ∃ u ∈ Q, a u = x) ∧ (∀ y ∈ P', ∃ v ∈ P, b v = y) ∧
    (∀ t x y, loss t x - loss t y = loss' t (a x) - loss' t (a y)) ∧
    qbar' = a qbar ∧ pbar' = b pbar ∧
    (sSup ((fun x => U' x pbar') '' Q') - sInf (U' qbar' '' P') =
      sSup ((fun x => U x pbar) '' Q) - sInf (U qbar '' P)) := by
  intro V W a b Q' P' U U' qbar pbar qbar' pbar' loss loss'
  have qa : qbar' = a qbar := by simp only [qbar,qbar',map_sum,map_smul]
  have pb : pbar' = b pbar := by simp only [pbar,pbar',map_sum,map_smul]
  have ac : Continuous a := continuous_pi fun i => continuous_apply (ix i.2)
  have bc : Continuous b := continuous_pi fun i => continuous_apply (iy i.2)
  refine ⟨hQ.linear_image a,cQ.image ac,hP.linear_image b,cP.image bc,?_,?_,
    fun _ h => h, fun _ h => h, ?_,qa,pb,?_⟩
  · intro f u
    constructor
    · rintro h _ ⟨x,hx,rfl⟩
      exact h hx
    · intro h x hx
      exact h ⟨x,hx,rfl⟩
  · intro f v
    constructor
    · rintro h _ ⟨x,hx,rfl⟩
      exact h hx
    · intro h x hx
      exact h ⟨x,hx,rfl⟩
  · intro t x y
    simp only [loss,loss',add_sub_add_left_eq_sub,Fin.sum_univ_one]
    rfl
  · rw [qa,pb]
    unfold Q' P'
    rw [Set.image_image,Set.image_image]
    rfl

/- From the perfect-recall forest of PlayLaw to the coordinate arrays
   used for the estimates. The padding map puts each action in its own
   depth block and is zero elsewhere. Every linear cost and each
   individual reach mass survive padding. The flow equations imply the
   box bound and force unit realization mass in any initial segment of
   singleton menus. A unit-mass witness, as constructed in PlayLaw, maps
   to the corresponding witness in the padded polytope. -/
open scoped Classical in
theorem result {X E : Type} [Fintype E] (S K : ℕ)
    (own : E → X) (par : X → Option E) (dep : X → ℕ)
    (depth : ∀ x, dep x < S+K)
    (parent : ∀ x e, par x = some e → dep (own e) < dep x) :
    let menu := fun x => univ.filter (fun e => own e = x)
    let Q := {q : E → ℝ | (∀ e, 0 ≤ q e) ∧
                  ∀ x, (∑ e ∈ menu x, q e) = (par x).elim (1:ℝ) q}
    let block := fun e => (⟨dep (own e),depth (own e)⟩ : Fin (S+K))
    let pad := fun (q : E → ℝ) (i : Fin (S+K) × E) =>
      if i.1 = block i.2 then q i.2 else 0
    let P := pad '' Q
    (∀ x, dep x < S → (menu x).card = 1) →
    (∀ e, ∃ q ∈ Q, q e = 1) →
    Convex ℝ P ∧ IsCompact P ∧ (∀ u ∈ P, ∀ i, u i ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ q e, pad q (block e,e) = q e) ∧
    (∀ e, ∃ u ∈ P, u (block e,e) = 1) ∧
    (∀ u ∈ P, ∀ v ∈ P, ∀ h : Fin S, ∀ e,
      u (Fin.castAdd K h,e) = v (Fin.castAdd K h,e)) ∧
    (∀ q p h, ∑ e, pad q (h,e)*pad p (h,e) = ∑ e with block e = h, q e*p e) ∧
    (∀ q p, ∑ h, ∑ e, pad q (h,e)*pad p (h,e) = ∑ e, q e*p e) := by
  intro menu Q block pad P singleton witness
  have limits (u) (hu : u ∈ Q) (e) : u e ≤ 1 ∧ (dep (own e) < S → u e = 1) := by
    induction e using WellFounded.induction (measure (fun e => dep (own e))).wf with
    | h e ih =>
      have mem : e ∈ menu (own e) := by simp [menu]
      have prev : (par (own e)).elim (1:ℝ) u ≤ 1 ∧
          (dep (own e) < S → (par (own e)).elim (1:ℝ) u = 1) := by
        cases hh : par (own e) with
        | none => exact ⟨le_rfl,fun _ => rfl⟩
        | some a =>
          have lt := parent _ _ hh
          exact ⟨(ih a lt).1,fun hl => (ih a lt).2 (lt.trans hl)⟩
      have le : u e ≤ ∑ j ∈ menu (own e), u j :=
        single_le_sum (fun j _ => hu.1 j) mem
      refine ⟨le.trans ((hu.2 _).le.trans prev.1),?_⟩
      intro hl
      obtain ⟨a,ha⟩ := card_eq_one.mp (singleton _ hl)
      rw [ha,mem_singleton] at mem
      have eq := hu.2 (own e)
      rw [ha,sum_singleton,prev.2 hl] at eq
      exact (congrArg u mem).trans eq
  have closed : IsClosed Q := by
    unfold Q
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
      (isClosed_iInter fun x => isClosed_eq
        (continuous_finsetSum _ (fun e _ => continuous_apply e)) ?_)
    cases par x with
    | none => exact continuous_const
    | some e => exact continuous_apply e
  have compact : IsCompact Q := by
    apply (isCompact_Icc (a := (0 : E → ℝ)) (b := (1 : E → ℝ))).of_isClosed_subset closed
    exact fun u hu => ⟨hu.1,fun i => (limits u hu i).1⟩
  have cv : Convex ℝ Q := by
    intro u hu v hv a b ha hb ht
    refine ⟨fun e => add_nonneg (mul_nonneg ha (hu.1 e)) (mul_nonneg hb (hv.1 e)),?_⟩
    intro x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      hu.2 x,hv.2 x]
    cases par x with
    | none => simpa using ht
    | some e => rfl
  let A : (E → ℝ) →ₗ[ℝ] (Fin (S+K) × E → ℝ) := {
    toFun := pad
    map_add' := by intro x y; ext i; simp [pad]; split <;> simp
    map_smul' := by intro a x; ext i; simp [pad] }
  have ident (u e) : pad u (block e,e) = u e := by simp [pad]
  have dot (q p : E → ℝ) (h : Fin (S+K)) :
      ∑ e, pad q (h,e)*pad p (h,e) = ∑ e with block e = h, q e*p e := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : h = block e
    · simp [pad, he]
    · simp [pad,he,Ne.symm he]
  refine ⟨cv.linear_image A,compact.image A.continuous_of_finiteDimensional,
    ?_,ident,?_,?_,dot,?_⟩
  · rintro _ ⟨q,hq,rfl⟩ i
    unfold pad
    split
    · exact ⟨hq.1 _, (limits _ hq _).1⟩
    · exact ⟨le_rfl,zero_le_one⟩
  · intro e
    obtain ⟨q,hq,eq⟩ := witness e
    exact ⟨pad q,⟨q,hq,rfl⟩,(ident q e).trans eq⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ h e
    unfold pad
    split
    · rename_i he
      have lt : dep (own e) < S := by
        have eq : h.val = dep (own e) := congrArg Fin.val he
        rw [← eq]
        exact h.isLt
      rw [(limits _ hu e).2 lt,(limits _ hv e).2 lt]
    · rfl
  · intro q p
    simp_rw [dot]
    exact sum_fiberwise univ block (fun e => q e * p e)

end AdaptiveFTRL.Foundations.ActiveProjection
