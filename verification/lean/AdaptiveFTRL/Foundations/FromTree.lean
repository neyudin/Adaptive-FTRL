import Mathlib

namespace AdaptiveFTRL.Foundations.FromTree
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
open Finset
open scoped Classical

/- A single proof of the game and sampling laws used in the regret bound.
   The full finite game has Boolean player indices and arbitrary private
   information. The retained coordinates are indexed by Fin 2, with
   false = 0 and true = 1. Active levels can differ between players.
   project may pad levels or pool forced moves. The only requirements on
   the representation are box constraints, preservation of mass on
   retained actions and the terminal factor (one if absent). leaf₀ is a
   dummy terminal history used only to make out-of-range observations
   total. plans may be any feasible decision rule on past episodes.

   The proof takes just initial and per-move chance kernels. It constructs
   all game probabilities, then the joint probability of T adaptive plays
   on its positive support. The conclusions include the normalized leaf
   law for every pair of projected plans, feasibility, bounds on the
   observations and their coefficients, counterfactual mass, history
   consistency, predictability, and both conditional moment equations.
   The two local proofs repeat the general tree and tape arguments so Lean
   checks the instantiation and every change of indices in this file. -/
theorem result {N E : Type} [Fintype E] [DecidableEq E] (T H : ℕ) (hH : 0 < H) (nodes : ℕ → Finset N) (up : N → N)
    (X D : Bool → Type) [∀ i, Fintype (D i)]
    (own : ∀ i, D i → X i) (obs : ∀ i, N → X i) (act : ∀ i, N → D i)
    (par : ∀ i, X i → Option (D i)) (dep : ∀ i, X i → ℕ)
    (hmenu : ∀ i x, ∃ e, own i e = x)
    (hdep : ∀ i x, dep i x < H)
    (hpar : ∀ i x e, par i x = some e → dep i (own i e) < dep i x)
    (hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
    (hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z))
    (hrec : ∀ t < H, ∀ z ∈ nodes t, ∀ i,
        par i (obs i z) = if t=0 then none else some (act i z))
    (c : N → ℝ) (hc : ∀ z, 0 ≤ c z) (init : ∑ z ∈ nodes 0, c z = 1)
    (kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
    (cost : Bool → N → ℝ) (hloss : ∀ i z, cost i z ∈ Set.Icc (0:ℝ) 1)
    (K : Fin 2 → ℕ) (active : (i : Fin 2) → Fin (K i) → Fin H)
    (complement : ∀ x, cost false x = 1 - cost true x) (inj : ∀ i, Function.Injective (active i))
    (project : (i : Fin 2) → (D (i == 1) → ℝ) → Fin (K i) × E → ℝ)
    (label : (i : Fin 2) → Fin (K i) → N → E)
    (ix : (i : Fin 2) → ↥(nodes H) → Option (Fin (K i) × E))
    (leaf₀ : ↥(nodes H))
    (plans : (i : Bool) → ℕ → (Fin T → Option ↥(nodes H)) → D i → ℝ) :
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
    let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
    let π := fun i (u : D i → ℝ) e =>
      if base i u (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ)
      else u e / base i u (own i e)
    let χ : ℕ → N → ℝ := Nat.rec (motive := fun _ => N → ℝ) c
      (fun _ prev z => prev (up z) * c z)
    let _law := fun (q : ∀ i, D i → ℝ) =>
      Nat.rec (motive := fun _ => N → ℝ) c (fun _ prev z =>
        prev (up z) * π false (q false) (act false z) * π true (q true) (act true z) * c z)
    let _ownmass := fun i (u : D i → ℝ) (t : ℕ) z => if t=0 then 1 else u (act i z)
    let Z := ↥(nodes H)
    let S := Fin T → Option Z
    let Q := fun i => project i '' U (i == 1)
    let chance := fun y : Z => χ H y.val
    let d := fun i h => (active i h).val + 1
    let path := fun i h (y : Z) => (up^[H-d i h]) y.val
    let pick := fun i h y => label i h (path i h y)
    let loss := fun i h y => cost (i == 1) (path i h y)
    (∀ i u, u ∈ U (i == 1) → ∀ e, project i u e ∈ Set.Icc (0:ℝ) 1) →
    (∀ i u, u ∈ U (i == 1) → ∀ h, ∀ x ∈ nodes (d i h),
       project i u (h,label i h x) = u (act (i == 1) x)) →
    (∀ i u, u ∈ U (i == 1) → ∀ y : Z,
       (ix i y).elim (1:ℝ) (project i u) = u (act (i == 1) y.val)) →
    (∀ i (j : Fin H), (∀ h, active i h ≠ j) →
       (∃ cst, ∀ x ∈ nodes (j.val+1), cost (i==1) x = cst) ∨
       (∀ u ∈ U (i==1), ∀ b ∈ U (i==1), ∀ x ∈ nodes (j.val+1), u (act (i==1) x) = b (act (i==1) x))) →
    (∀ i t, t ≤ T → ∀ σ, plans i t σ ∈ U i) →
    let q₀ := fun i t σ => project i (plans (i == 1) t σ)
    let r := fun i h t σ x => χ (d i h) x *
      plans (!(i == 1)) t σ (act (!(i == 1)) x)
    let v₀ := fun (k : Bool) (i : Fin 2) t σ (e : Fin (K i) × E) =>
      ∑ x ∈ nodes (d i e.1) with label i e.1 x = e.2,
        r i e.1 t σ x * (if k then (1:ℝ) else cost (i == 1) x)
    let P := fun t (σ : S) y =>
      chance y * (ix 0 y).elim (1:ℝ) (q₀ 0 t σ) * (ix 1 y).elim (1:ℝ) (q₀ 1 t σ)
    let Tape := Fin T → Z
    let past := fun t (x : Tape) j => if j.val < t then some (x j) else none
    let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else leaf₀
    let wt := fun n (x : Tape) => ∏ t ∈ range n, P t (past t x) (draw t x)
    let Ω := {x : Tape // 0 < wt T x}
    let w := fun ω : Ω => wt T ω.val
    let hist := fun t (ω : Ω) => past t ω.val
    let a := fun i (ω : Ω) t h => pick i h (draw t ω.val)
    let z := fun i (ω : Ω) t h => loss i h (draw t ω.val)
    let q := fun i (ω : Ω) t => q₀ i t (hist t ω)
    let v := fun k i (ω : Ω) t => v₀ k i t (hist t ω)
    let reward := fun y : Z => ∑ j : Fin H, cost true ((up^[H-(j.val+1)]) y.val)
    let J := fun (u : Fin (K 0) × E → ℝ) (b : Fin (K 1) × E → ℝ) =>
      ∑ y, chance y * (ix 0 y).elim (1:ℝ) u * (ix 1 y).elim (1:ℝ) b * reward y
    let lossTot := fun i ω t (u : Fin (K i) × E → ℝ) => ∑ h, ∑ e, u (h,e) * v false i ω t (h,e)
    (∀ u ∈ Q 0, ∀ b ∈ Q 1,
      ∑ y, chance y * (ix 0 y).elim (1:ℝ) u * (ix 1 y).elim (1:ℝ) b = 1) ∧
    (∀ i, ∀ x ∈ Q i, ∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    (∀ i ω t, t ≤ T → q i ω t ∈ Q i) ∧
    (∀ i ω t, t < T → ∀ h, 0 ≤ z i ω t h ∧ z i ω t h ≤ 1) ∧
    (∀ i ω t, t < T → ∀ e,
       0 ≤ v false i ω t e ∧ v false i ω t e ≤ v true i ω t e ∧ v true i ω t e ≤ 1) ∧
    (∀ i ω t, t < T → ∀ x ∈ Q i, ∀ h, ∑ e, x (h,e)*v true i ω t (h,e) = 1) ∧
    (∀ ω, 0 < w ω) ∧ (∑ ω, w ω = 1) ∧
    (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ r < t, hist r ω = hist r η ∧
       ∀ i, ∀ h, a i ω r h = a i η r h ∧ z i ω r h = z i η r h) ∧
    (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ i k e,
       q i ω t e = q i η t e ∧ v k i ω t e = v k i η t e) ∧
    (∀ t < T, ∀ σ : S, ∀ F : Z → ℝ,
       (∑ ω with hist t ω = σ, w ω * F (draw t ω.val)) =
       (∑ ω with hist t ω = σ, w ω) * ∑ y, P t σ y * F y) ∧
    (∀ i k h e t, t < T → ∀ σ,
       (∑ ω with hist t ω = σ, w ω * (if a i ω t h = e then (if k then (1:ℝ) else z i ω t h) else 0)) =
       ∑ ω with hist t ω = σ, w ω * (q i ω t (h,e) * v k i ω t (h,e))) ∧
    (∀ ω t, t < T → ∀ u ∈ Q 0, lossTot 0 ω t (q 0 ω t) - lossTot 0 ω t u =
      J u (q 1 ω t) - J (q 0 ω t) (q 1 ω t)) ∧
    (∀ ω t, t < T → ∀ u ∈ Q 1, lossTot 1 ω t (q 1 ω t) - lossTot 1 ω t u =
      J (q 0 ω t) (q 1 ω t) - J (q 0 ω t) u) := by
  intro menu base U π χ law ownmass Z S Q chance d path pick loss box rep terminal inactive feasible
  have tree :
    (∀ i e, ∃ u ∈ U i, u e = 1) ∧
        (∀ i u, u ∈ U i → (∀ e, 0 ≤ π i u e ∧ u e = base i u (own i e) * π i u e) ∧
           (∀ x, (∑ e ∈ menu i x, π i u e) = 1)) ∧
        ∀ q : ∀ i, D i → ℝ, (∀ i, q i ∈ U i) →
        (∀ t ≤ H, (∑ z ∈ nodes t, law q t z) = 1 ∧
           ∀ z ∈ nodes t, 0 ≤ law q t z ∧ law q t z =
             χ t z * ownmass false (q false) t z * ownmass true (q true) t z) ∧
        (∀ t ≤ H, ∀ z ∈ nodes t,
           (∑ ω ∈ nodes H with (up^[H-t]) ω = z, law q H ω) = law q t z) ∧
        (∀ t ≤ H, ∀ f : N → ℝ,
           (∑ ω ∈ nodes H, law q H ω * f ((up^[H-t]) ω)) =
           ∑ z ∈ nodes t, law q t z * f z) ∧
        ∀ t < H, ∀ i,
          let r := fun z => χ (t+1) z * q (!i) (act (!i) z)
          let p := fun e => ∑ z ∈ nodes (t+1) with act i z = e, r z
          let ℓ := fun e => ∑ z ∈ nodes (t+1) with act i z = e, r z * cost i z
          (∀ e, 0 ≤ ℓ e ∧ ℓ e ≤ p e ∧ p e ≤ 1) ∧
          (∀ u ∈ U i, (∑ z ∈ nodes (t+1), u (act i z) * r z) = 1 ∧
                       (∑ e, u e * p e) = 1 ∧
              ∀ z ∈ nodes (t+1), (∑ ω ∈ nodes H with (up^[H-(t+1)]) ω = z,
                law (Function.update q i u) H ω) = u (act i z) * r z) ∧
          (∀ e, (∑ z ∈ nodes (t+1) with act i z = e, law q (t+1) z) = q i e * p e ∧
                (∑ z ∈ nodes (t+1) with act i z = e, law q (t+1) z * cost i z) = q i e * ℓ e) ∧
          (∀ z ∈ nodes (t+1),
             (∑ ω ∈ nodes H with (up^[H-(t+1)]) ω = z, law q H ω) = q i (act i z) * r z) := by

      have mem (i x e) : e ∈ menu i x ↔ own i e = x := by simp [menu]
      have size (i x) : 0 < ((menu i x).card:ℝ) := by
        obtain ⟨e,he⟩ := hmenu i x
        exact_mod_cast card_pos.mpr (show (menu i x).Nonempty from ⟨e,(mem i x e).mpr he⟩)
      have mpos (i) (u : D i → ℝ) (hu : ∀ e, 0 ≤ u e) (x) : 0 ≤ base i u x := by
        unfold base
        cases par i x with
        | none => exact zero_le_one
        | some e => exact hu e
      have compat (i) (u v : D i → ℝ) (x)
          (agree : ∀ a, dep i (own i a) < dep i x → u a = v a) : base i u x = base i v x := by
        unfold base
        cases hp : par i x with
        | none => rfl
        | some a => exact agree a (hpar i x a hp)
      have extend (i n) (hn : n ≤ H) (u : D i → ℝ) (hu : ∀ a, 0 ≤ u a)
          (flow : ∀ x, dep i x < n → (∑ a ∈ menu i x, u a) = base i u x) :
          ∃ v ∈ U i, ∀ e, dep i (own i e) < n → v e = u e := by
        have grow (k : ℕ) (hk : n ≤ k) :
            ∃ v : D i → ℝ, (∀ a, 0 ≤ v a) ∧
              (∀ x, dep i x < k → (∑ a ∈ menu i x, v a) = base i v x) ∧
              (∀ e, dep i (own i e) < n → v e = u e) := by
          induction k, hk using Nat.le_induction with
          | base => exact ⟨u,hu,flow,fun _ _ => rfl⟩
          | succ k hk ih =>
            obtain ⟨v,hv,fv,eq⟩ := ih
            let w := fun a => if dep i (own i a) < k then v a
                else base i v (own i a) / (menu i (own i a)).card
            have old (a) (ha : dep i (own i a) < k) : w a = v a := if_pos ha
            refine ⟨w,?_,?_,fun a ha => (old a (ha.trans_le hk)).trans (eq a ha)⟩
            · intro a
              unfold w
              split
              · exact hv a
              · exact div_nonneg (mpos i v hv _) (size i _).le
            · intro x hx
              rw [compat i w v x (fun a ha => old a (ha.trans_le (Nat.lt_succ_iff.mp hx)))]
              by_cases h : dep i x < k
              · rw [← fv x h]
                apply sum_congr rfl
                intro a ha
                exact old a (by rwa [(mem i x a).mp ha])
              · calc
                  _ = ∑ _a ∈ menu i x, base i v x / (menu i x).card := by
                    refine sum_congr rfl fun a ha => ?_
                    simp only [w,(mem i x a).mp ha,if_neg h]
                  _ = _ := by
                    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size i x).ne']
        obtain ⟨v,hv,fv,ev⟩ := grow H hn
        exact ⟨v, ⟨hv,fun x => fv x (hdep i x)⟩, ev⟩
      have witness (i) (e : D i) : ∃ u ∈ U i, u e = 1 := by
        have aux (n : ℕ) : ∀ a : D i, dep i (own i a) = n → ∃ u ∈ U i, u a = 1 := by
          induction n using Nat.strong_induction_on with
          | h n ih =>
            intro a ha
            let x := own i a
            have dx : dep i x = n := ha
            have prev : ∃ v ∈ U i, base i v x = 1 := by
              unfold base
              cases px : par i x with
              | none =>
                obtain ⟨v,hv,_⟩ := extend i 0 (Nat.zero_le H) (fun _ => 0)
                  (fun _ => le_rfl) (fun _ h => False.elim (Nat.not_lt_zero _ h))
                exact ⟨v,hv,rfl⟩
              | some b =>
                obtain ⟨v,hv,eb⟩ := ih _ ((hpar i x b px).trans_eq dx) b rfl
                exact ⟨v,hv,eb⟩
            obtain ⟨v,hv,ef⟩ := prev
            let w := fun b => if own i b = x then (if b = a then (1:ℝ) else 0) else v b
            have nn (b) : 0 ≤ w b := by
              unfold w
              split_ifs <;> first | exact hv.1 b | norm_num
            have old (b) (h : dep i (own i b) < n) : w b = v b := by
              have ne : own i b ≠ x := fun eq => by rw [eq,dx] at h; exact lt_irrefl _ h
              exact if_neg ne
            have fw (y) (hy : dep i y < n+1) : ∑ b ∈ menu i y, w b = base i w y := by
              rw [compat i w v y (fun b hb => old b (hb.trans_le (Nat.lt_succ_iff.mp hy)))]
              by_cases ey : y = x
              · subst y
                rw [ef]
                have ma : a ∈ menu i x := (mem i x a).mpr rfl
                rw [sum_eq_single_of_mem a ma]
                · simp [w,x]
                · intro b hb ne
                  simp [w,(mem i x b).mp hb,ne]
              · rw [← hv.2 y]
                exact sum_congr rfl fun b hb => if_neg (by rwa [(mem i y b).mp hb])
            obtain ⟨u,hu,eq⟩ := extend i (n+1) (by exact Nat.succ_le_of_lt (ha ▸ hdep i (own i a))) w nn fw
            exact ⟨u,hu,by rw [eq a (by omega)]; simp [w,x]⟩
        exact aux _ e rfl
      have realize (i) (u : D i → ℝ) (hu : u ∈ U i) :
          (∀ e, 0 ≤ π i u e ∧ u e = base i u (own i e) * π i u e) ∧
          (∀ x, (∑ e ∈ menu i x, π i u e) = 1) := by
        constructor
        · intro a
          unfold π
          by_cases h : base i u (own i a) = 0
          · rw [if_pos h,h,zero_mul]
            have le := single_le_sum (f:=u) (fun b _ => hu.1 b) ((mem i (own i a) a).mpr rfl)
            rw [hu.2,h] at le
            exact ⟨one_div_nonneg.mpr (size i _).le,le_antisymm le (hu.1 a)⟩
          · rw [if_neg h,mul_div_cancel₀ _ h]
            exact ⟨div_nonneg (hu.1 a) (mpos i u hu.1 _),rfl⟩
        · intro x
          by_cases h : base i u x = 0
          · calc
              _ = ∑ _e ∈ menu i x, 1 / ((menu i x).card:ℝ) := by
                refine sum_congr rfl fun a ha => ?_
                simp [π,(mem i x a).mp ha,h]
              _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size i x).ne']
          · calc
              _ = ∑ e ∈ menu i x, u e / base i u x := by
                refine sum_congr rfl fun a ha => ?_
                simp [π,(mem i x a).mp ha,h]
              _ = _ := by rw [← sum_div,hu.2,div_self h]
      refine ⟨witness,realize,?_⟩
      have factor (q : ∀ i, D i → ℝ) (hq : ∀ i, q i ∈ U i)
          (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
          law q t z = χ t z * ownmass false (q false) t z * ownmass true (q true) t z := by
        induction t generalizing z with
        | zero =>
          change c z = c z * _ * _
          simp [ownmass]
        | succ t ih =>
          have hy := hprev t ht z hz
          have step (i) :
              q i (act i z) = ownmass i (q i) t (up z) * π i (q i) (act i z) := by
            have eq := ((realize i (q i) (hq i)).1 (act i z)).2
            rw [hlegal t ht z hz i] at eq
            have prev : base i (q i) (obs i (up z)) = ownmass i (q i) t (up z) := by
              unfold base ownmass
              rw [hrec t ht _ hy i]
              split <;> rfl
            rwa [prev] at eq
          change law q t (up z) * π false (q false) (act false z) *
            π true (q true) (act true z) * c z =
            χ t (up z) * c z * q false (act false z) * q true (act true z)
          rw [ih (by omega) _ hy, step false, step true]
          ring
      have one (q : ∀ i, D i → ℝ) (hq : ∀ i, q i ∈ U i)
          (t : ℕ) (ht : t < H) (y) (hy : y ∈ nodes t) :
          ∑ z ∈ nodes (t+1) with up z = y, law q (t+1) z = law q t y := by
        let B := (nodes (t+1)).filter fun z => up z = y
        have memA (i) (z) (hz : z ∈ B) : act i z ∈ menu i (obs i y) := by
          obtain ⟨hz',eq⟩ := mem_filter.mp hz
          exact (mem i _ _).mpr ((hlegal t ht _ hz' i).trans (congrArg (obs i) eq))
        let S := (menu false (obs false y)) ×ˢ (menu true (obs true y))
        let pair := fun z => (act false z,act true z)
        have projects (z) (hz : z ∈ B) : pair z ∈ S :=
          mem_product.mpr ⟨memA false z hz,memA true z hz⟩
        let f := fun p : D false × D true =>
          law q t y * π false (q false) p.1 * π true (q true) p.2
        have group (p) (hp : p ∈ S) : (∑ z ∈ B with pair z = p, law q (t+1) z) = f p := by
          obtain ⟨a,b⟩ := p
          obtain ⟨ha,hb⟩ := mem_product.mp hp
          have cp : (∑ z ∈ B with pair z = (a,b), c z) = 1 := by
            simpa only [B,pair,filter_filter,Prod.mk.injEq] using
              kernel t ht y hy a b ((mem false _ _).mp ha) ((mem true _ _).mp hb)
          calc
            _ = f (a,b) * ∑ z ∈ B with pair z = (a,b), c z := by
              rw [mul_sum]
              apply sum_congr rfl
              intro z hz
              have yz := (mem_filter.mp (mem_filter.mp hz).1).2
              obtain ⟨az,bz⟩ := Prod.mk.inj (mem_filter.mp hz).2
              change law q t (up z) * π false (q false) (act false z) *
                π true (q true) (act true z) * c z = _
              rw [yz,az,bz]
            _ = f (a,b) := by rw [cp,mul_one]
        rw [← sum_fiberwise_of_maps_to projects]
        refine (sum_congr rfl group).trans ?_
        unfold S
        rw [sum_product]
        simp only [← mul_sum,(realize true _ (hq true)).2, (realize false _ (hq false)).2,
          mul_one]
      have pull (q : ∀ i, D i → ℝ) (hq : ∀ i, q i ∈ U i)
          (t : ℕ) (ht : t < H) (f : N → ℝ) :
          ∑ z ∈ nodes (t+1), law q (t+1) z * f (up z) = ∑ y ∈ nodes t, law q t y * f y := by
        rw [← sum_fiberwise_of_maps_to (hprev t ht)]
        apply sum_congr rfl
        intro y hy
        rw [← one q hq t ht y hy, sum_mul]
        refine sum_congr rfl fun z hz => ?_
        rw [(mem_filter.mp hz).2]
      have norm (q : ∀ i, D i → ℝ) (hq : ∀ i, q i ∈ U i)
          (t : ℕ) (ht : t ≤ H) : ∑ z ∈ nodes t, law q t z = 1 := by
        induction t with
        | zero => exact init
        | succ t ih =>
          simpa only [mul_one] using (pull q hq t ht (fun _ => 1)).trans
            (by simpa only [mul_one] using ih (by omega))
      have prefixLaw (q : ∀ i, D i → ℝ) (hq : ∀ i, q i ∈ U i) (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
          ∑ ω ∈ nodes H with (up^[H-t]) ω = z, law q H ω = law q t z := by
        have aux (k : ℕ) (hk : t ≤ k) (le : k ≤ H) :
            ∑ ω ∈ nodes k, law q k ω * (if (up^[k-t]) ω = z then 1 else 0) = law q t z := by
          induction k, hk using Nat.le_induction with
          | base => simp [hz]
          | succ k hk ih =>
            rw [show k+1-t=(k-t)+1 by omega]
            simp only [Function.iterate_succ_apply]
            exact (pull q hq k le (fun y => if (up^[k-t]) y = z then 1 else 0)).trans
              (ih (by omega))
        simpa only [sum_filter,mul_ite,mul_one,mul_zero] using aux H ht le_rfl
      intro q hq
      have mapPrefix (t : ℕ) (ht : t ≤ H) (f : N → ℝ) :
          ∑ ω ∈ nodes H, law q H ω * f ((up^[H-t]) ω) = ∑ z ∈ nodes t, law q t z * f z := by
        have memAt (k : ℕ) (hk : t ≤ k) (le : k ≤ H) (w) (hw : w ∈ nodes k) :
            (up^[k-t]) w ∈ nodes t := by
          induction k, hk using Nat.le_induction generalizing w with
          | base => simpa using hw
          | succ k hk ih =>
            rw [show k+1-t=(k-t)+1 by omega,Function.iterate_succ_apply]
            exact ih (by omega) _ (hprev k le w hw)
        rw [← sum_fiberwise_of_maps_to (memAt H ht le_rfl)]
        apply sum_congr rfl
        intro z hz
        rw [← prefixLaw q hq t ht z hz,sum_mul]
        refine sum_congr rfl fun ω hw => ?_
        rw [(mem_filter.mp hw).2]
      have cn (t z) : 0 ≤ χ t z := by
        induction t generalizing z with
        | zero => exact hc z
        | succ t ih => exact mul_nonneg (ih (up z)) (hc z)
      have mn (i t z) : 0 ≤ ownmass i (q i) t z := by
        unfold ownmass
        split
        · exact zero_le_one
        · exact (hq i).1 _
      refine ⟨fun t ht => ⟨norm q hq t ht, fun z hz => ⟨?_,factor q hq t ht z hz⟩⟩,prefixLaw q hq,mapPrefix,?_⟩
      · rw [factor q hq t ht z hz]
        exact mul_nonneg (mul_nonneg (cn t z) (mn false _ _)) (mn true _ _)
      intro t ht i r p ℓ
      have rn (z : N) : 0 ≤ r z := mul_nonneg (cn (t+1) z) ((hq (!i)).1 _)
      have cond (z : N) (hz : z ∈ nodes (t+1)) :
          law q (t+1) z = q i (act i z) * r z := by
        rw [factor q hq (t+1) ht z hz]
        unfold r
        cases i
        · change χ (t+1) z * q false (act false z) * q true (act true z) =
            q false (act false z) * (χ (t+1) z * q true (act true z))
          ring
        · change χ (t+1) z * q false (act false z) * q true (act true z) =
            q true (act true z) * (χ (t+1) z * q false (act false z))
          ring
      have feasible (u : D i → ℝ) (hu : u ∈ U i) :
          ∀ j, (Function.update q i u) j ∈ U j := by
        intro j
        by_cases ji : j = i
        · subst j
          simpa using hu
        · simpa [ji] using hq j
      have dev (u : D i → ℝ) (hu : u ∈ U i) (z) (hz : z ∈ nodes (t+1)) :
          u (act i z) * r z = law (Function.update q i u) (t+1) z := by
        rw [factor _ (feasible u hu) (t+1) ht z hz]
        unfold r
        cases i
        · simp [ownmass]
          change u (act false z) * (χ (t+1) z * q true (act true z)) = _
          ring
        · simp [ownmass]
          change u (act true z) * (χ (t+1) z * q false (act false z)) = _
          ring
      have plan (u : D i → ℝ) (hu : u ∈ U i) :
          ∑ z ∈ nodes (t+1), u (act i z) * r z = 1 :=
        (sum_congr rfl (dev u hu)).trans (norm _ (feasible u hu) (t+1) ht)
      have grouped (u : D i → ℝ) (hu : u ∈ U i) : ∑ e, u e * p e = 1 := by
        rw [← plan u hu, ← sum_fiberwise (nodes (t+1)) (act i) (fun z => u (act i z) * r z)]
        apply sum_congr rfl
        intro a _
        unfold p
        rw [mul_sum]
        refine sum_congr rfl fun z hz => ?_
        rw [(mem_filter.mp hz).2]
      refine ⟨?_,fun u hu => ⟨plan u hu,grouped u hu,fun z hz =>
        (prefixLaw _ (feasible u hu) _ ht z hz).trans (dev u hu z hz).symm⟩,?_,fun z hz =>
        (prefixLaw q hq _ ht z hz).trans (cond z hz)⟩
      · intro a
        obtain ⟨u,hu,ua⟩ := witness i a
        refine ⟨sum_nonneg fun z _ => mul_nonneg (rn z) (hloss i z).1,
          sum_le_sum (fun z _ => mul_le_of_le_one_right (rn z) (hloss i z).2),?_⟩
        have le := single_le_sum (f := fun b => u b * p b)
          (fun b _ => mul_nonneg (hu.1 b) (sum_nonneg (fun z _ => rn z))) (mem_univ a)
        rwa [grouped u hu,ua,one_mul] at le
      · intro a
        unfold p ℓ
        rw [mul_sum,mul_sum]
        constructor
        · refine sum_congr rfl fun z hz => ?_
          rw [cond z (mem_filter.mp hz).1,(mem_filter.mp hz).2]
        · refine sum_congr rfl fun z hz => ?_
          rw [cond z (mem_filter.mp hz).1,(mem_filter.mp hz).2,mul_assoc]
  have applyTape (leaf₀ : Z)
      (T : ℕ) (K : Fin 2 → ℕ)
      (Q : (i : Fin 2) → Set (Fin (K i) × E → ℝ))
      (ix : (i : Fin 2) → Z → Option (Fin (K i) × E)) (chance : Z → ℝ)
      (pick : (i : Fin 2) → Fin (K i) → Z → E)
      (loss : (i : Fin 2) → Fin (K i) → Z → ℝ)
      (q₀ : (i : Fin 2) → ℕ → (Fin T → Option Z) → Fin (K i) × E → ℝ)
      (v₀ : Bool → (i : Fin 2) → ℕ → (Fin T → Option Z) → Fin (K i) × E → ℝ)
      (feas : ∀ i t, t ≤ T → ∀ σ, q₀ i t σ ∈ Q i)
      (box : ∀ i u, u ∈ Q i → ∀ e, 0 ≤ u e)
      (cn : ∀ z, 0 ≤ chance z)
      (norm : ∀ u ∈ Q 0, ∀ v ∈ Q 1,
        ∑ z, chance z * (ix 0 z).elim (1:ℝ) u * (ix 1 z).elim (1:ℝ) v = 1) :
      let S := Fin T → Option Z
      let P := fun t (σ : S) z =>
        chance z * (ix 0 z).elim (1:ℝ) (q₀ 0 t σ) * (ix 1 z).elim (1:ℝ) (q₀ 1 t σ)
      (∀ i (k : Bool) h e t, t < T → ∀ σ,
         (∑ z, P t σ z * (if pick i h z = e then (if k then (1:ℝ) else loss i h z) else 0)) =
           q₀ i t σ (h,e) * v₀ k i t σ (h,e)) →
      let Tape := Fin T → Z
      let past := fun t (x : Tape) j => if j.val < t then some (x j) else none
      let draw := fun t (x : Tape) => if h : t < T then x ⟨t,h⟩ else leaf₀
      let wt := fun n (x : Tape) => ∏ t ∈ range n, P t (past t x) (draw t x)
      let Ω := {x : Tape // 0 < wt T x}
      let w := fun ω : Ω => wt T ω.val
      let hist := fun t (ω : Ω) => past t ω.val
      let a := fun i (ω : Ω) t h => pick i h (draw t ω.val)
      let z := fun i (ω : Ω) t h => loss i h (draw t ω.val)
      let q := fun i (ω : Ω) t => q₀ i t (hist t ω)
      let v := fun k i (ω : Ω) t => v₀ k i t (hist t ω)
      (∀ ω, 0 < w ω) ∧ (∑ ω, w ω = 1) ∧
      (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ r < t, hist r ω = hist r η ∧
         ∀ i, ∀ h, a i ω r h = a i η r h ∧ z i ω r h = z i η r h) ∧
      (∀ t < T, ∀ ω η, hist t ω = hist t η → ∀ i k e,
         q i ω t e = q i η t e ∧ v k i ω t e = v k i η t e) ∧
      (∀ t < T, ∀ σ : S, ∀ F : Z → ℝ,
         (∑ ω with hist t ω = σ, w ω * F (draw t ω.val)) =
         (∑ ω with hist t ω = σ, w ω) * ∑ y, P t σ y * F y) ∧
      (∀ i k h e t, t < T → ∀ σ,
         (∑ ω with hist t ω = σ, w ω * (if a i ω t h = e then (if k then (1:ℝ) else z i ω t h) else 0)) =
         ∑ ω with hist t ω = σ, w ω * (q i ω t (h,e) * v k i ω t (h,e))) := by
    intro S P moment Tape past draw wt Ω w hist a z q v
    have pn (t) (ht : t < T) (σ y) : 0 ≤ P t σ y := by
      have nonneg (i) : 0 ≤ (ix i y).elim (1:ℝ) (q₀ i t σ) := by
        cases ix i y with
        | none => exact zero_le_one
        | some e => exact box i _ (feas i t ht.le σ) e
      exact mul_nonneg (mul_nonneg (cn y) (nonneg 0)) (nonneg 1)
    have ps (t) (ht : t < T) (σ) : (∑ y, P t σ y) = 1 :=
      norm _ (feas 0 t ht.le σ) _ (feas 1 t ht.le σ)
    have pos (x : Tape) : 0 ≤ wt T x :=
      prod_nonneg (fun t ht => pn t (mem_range.mp ht) _ _)
    let C := (Fintype.card Z : ℝ)
    have cp : 0 < C := by have : Nonempty Z := ⟨leaf₀⟩; unfold C; exact_mod_cast (Fintype.card_pos (α:=Z))
    let rep := fun (t : Fin T) (x : Tape) (y : Z) => Function.update x t y
    have old (t : Fin T) (x : Tape) (y) (r : ℕ) (le : r ≤ t.val) :
        past r (rep t x y) = past r x := by
      funext j
      by_cases h : j.val < r
      · have ne : j ≠ t := fun jt => by rw [jt] at h; omega
        simp only [past,rep,Function.update_apply,ne,if_false]
      · simp [past,h]
    have before (t : Fin T) (x : Tape) (y) (r : ℕ) (lt : r < t.val) :
        draw r (rep t x y) = draw r x := by
      have hr : r < T := lt.trans t.isLt
      have ne : (⟨r,hr⟩:Fin T) ≠ t := fun eq => by
        have e : r = t.val := congrArg Fin.val eq
        omega
      simp [draw,hr,rep,ne]
    have frozen (t : Fin T) (x : Tape) (y) :
        wt t.val (rep t x y) = wt t.val x := by
      apply prod_congr rfl
      intro r hr
      rw [old t x y r (mem_range.mp hr).le,before t x y r (mem_range.mp hr)]
    have now (t : Fin T) (x : Tape) (y) : draw t.val (rep t x y) = y := by
      simp [draw,t.isLt,rep]
    have exchange (t : Fin T) (f : Tape → ℝ) :
        C * ∑ x, f x = ∑ x, ∑ y : Z, f (rep t x y) := by
      let g := fun p : Tape × Z => (rep t p.1 p.2, p.1 t)
      have inv : Function.Involutive g := by
        rintro ⟨x,y⟩
        simp [g,rep]
      have eq := Fintype.sum_equiv (inv.toPerm g) (fun p => f (rep t p.1 p.2))
        (fun p => f p.1) (fun _ => rfl)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
      simpa only [C,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using eq.symm
    have one (t : Fin T) (f : Tape → ℝ) :
        C * ∑ x, wt (t.val+1) x * f x =
          ∑ x, wt t.val x * ∑ y, P t.val (past t.val x) y * f (rep t x y) := by
      rw [exchange t]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      have upd (u : Tape) : wt (t.val+1) u = wt t.val u * P t.val (past t.val u) (draw t.val u) :=
        prod_range_succ _ _
      rw [upd,frozen,old t x y _ le_rfl,now,mul_assoc]
    have projection (s : ℕ) (hs : s ≤ T) (f : Tape → ℝ)
        (hp : ∀ j : Fin T, s ≤ j.val → ∀ x y, f (rep j x y) = f x) :
        C^(T-s) * ∑ x, wt T x * f x = ∑ x, wt s x * f x := by
      have pastOnly (t : Fin T) (le : s ≤ t.val) :
          C * ∑ x, wt (t.val+1) x * f x = ∑ x, wt t.val x * f x := by
        rw [one t f]
        refine sum_congr rfl fun x _ => ?_
        simp only [hp t le,← sum_mul,ps _ t.isLt,one_mul]
      have aux (n) (hn : s ≤ n) (hu : n ≤ T) :
          C^(n-s) * ∑ x, wt n x * f x = ∑ x, wt s x * f x := by
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ n le ih =>
          rw [show n+1-s=n-s+1 by omega, pow_succ,mul_assoc]
          exact (congrArg (C^(n-s)*·) (pastOnly ⟨n,hu⟩ le)).trans (ih (by omega))
      exact aux T hs le_rfl
    have full : (∑ x, wt T x) = 1 := by
      have id := projection 0 (Nat.zero_le T) (fun _ => 1) (fun _ _ _ _ => rfl)
      apply mul_left_cancel₀ (pow_pos cp T).ne'
      have raw (x) : wt 0 x = 1 := by simp [wt]
      simpa only [Nat.sub_zero,mul_one,raw,sum_const,card_univ,nsmul_eq_mul,Tape,
         Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,C] using id
    have support (f : Tape → ℝ) :
        ∑ ω, w ω * f ω.val = ∑ x, wt T x * f x := by
      have eq := Fintype.sum_subtype_add_sum_subtype (fun x => 0 < wt T x) (fun x => wt T x * f x)
      have zero : ∑ x : {x : Tape // ¬0 < wt T x}, wt T x.val * f x.val = 0 := by
        refine sum_eq_zero fun x _ => ?_
        exact mul_eq_zero_of_left (le_antisymm (not_lt.mp x.property) (pos x.val)) _
      rw [zero,add_zero] at eq
      exact eq
    have cell (t : ℕ) (lt : t < T) (σ : S) (F : Z → ℝ) :
        (∑ ω with hist t ω = σ, w ω * F (draw t ω.val)) =
         (∑ ω with hist t ω = σ, w ω) * ∑ y, P t σ y * F y := by
      let j : Fin T := ⟨t,lt⟩
      let b := ∑ y, P t σ y * F y
      let f := fun x => if past t x = σ then F (draw t x) else 0
      let g := fun x => if past t x = σ then b else 0
      have localEq (x) :
          ∑ y, P t (past t x) y * f (rep j x y) =
          ∑ y, P t (past t x) y * g (rep j x y) := by
        have stable (y) : past t (rep j x y) = past t x := old j x y t le_rfl
        have present (y) : draw t (rep j x y) = y := now j x y
        simp only [f,g,stable,present]
        by_cases h : past t x = σ
        · simp only [h,if_true,← sum_mul,ps t lt,one_mul]
          rfl
        · simp [h]
      have fixed : ∑ x, wt (t+1) x * f x = ∑ x, wt (t+1) x * g x := by
        apply mul_left_cancel₀ cp.ne'
        refine (one j f).trans (Eq.trans ?_ (one j g).symm)
        refine sum_congr rfl fun x _ => ?_
        exact congrArg (wt t x * ·) (localEq x)
      have first := projection (t+1) lt f (by
        intro r le x y
        unfold f
        rw [old r x y t (by omega),before r x y t le])
      have second := projection (t+1) lt g (by
        intro r le x y
        unfold g
        rw [old r x y t (by omega)])
      have terminal := mul_left_cancel₀ (pow_pos cp (T-(t+1))).ne'
        (first.trans (fixed.trans second.symm))
      have top := (support f).trans (terminal.trans (support g).symm)
      rw [sum_mul]
      simpa only [sum_filter,f,g,hist,b,mul_ite,mul_zero] using top
    refine ⟨fun ω => ω.property,?_,?_,?_,cell,?_⟩
    · simpa only [mul_one] using (support (fun _ => 1)).trans
        (by simpa only [mul_one] using full)
    · intro t lt ω η same r hr
      have earlier (j : Fin T) (hj : j.val < t) : ω.val j = η.val j := by
        have eq := congrFun same j
        simpa only [hist,past,if_pos hj,Option.some.injEq] using eq
      have atR : draw r ω.val = draw r η.val := by
        have le := hr.trans lt
        simp only [draw,dif_pos le, earlier ⟨r,le⟩ hr]
      constructor
      · funext j
        by_cases jh : j.val < r
        · simp only [hist,past,earlier j (jh.trans hr)]
        · simp [hist,past,jh]
      · intro i h
        simp only [a,z,atR,and_self]
    · intro t _ ω η same i k e
      simp only [q,v,same,and_self]
    · intro i k h e t lt σ
      let F := fun y => if pick i h y = e then (if k then (1:ℝ) else loss i h y) else 0
      refine (cell t lt σ F).trans ?_
      unfold F
      rw [moment i k h e t lt σ,sum_mul]
      refine sum_congr rfl fun ω hω => ?_
      rw [← (mem_filter.mp hω).2]
  intro q₀ r v₀ P Tape past draw wt Ω w hist a z q v reward J lossTot
  have leaf (b : ∀ i, D i → ℝ) (hb : ∀ i, b i ∈ U i) (y : Z) :
      law b H y.val = chance y * (ix 0 y).elim (1:ℝ) (project 0 (b false)) *
        (ix 1 y).elim (1:ℝ) (project 1 (b true)) := by
    have X0 := terminal 0 (b false) (hb false) y
    have X1 := terminal 1 (b true) (hb true) y
    rw [((((tree.2.2 b hb).1 H le_rfl).2 _ y.property).2),X0,X1]
    simp only [ownmass,if_neg (Nat.ne_of_gt hH)]
    rfl
  have asLeaves (f : N → ℝ) :
      ∑ y : Z, f y.val = ∑ n ∈ nodes H, f n :=
    (sum_subtype (nodes H) (fun _ => Iff.rfl) f).symm
  have normal (u) (hu : u ∈ Q 0) (b) (hb : b ∈ Q 1) :
      ∑ y, chance y * (ix 0 y).elim (1:ℝ) u * (ix 1 y).elim (1:ℝ) b = 1 := by
    obtain ⟨f,hf,rfl⟩ := hu
    obtain ⟨g,hg,rfl⟩ := hb
    let p : ∀ i, D i → ℝ := fun i => match i with | false => f | true => g
    have hp : ∀ i, p i ∈ U i := by
      intro i
      cases i
      · exact hf
      · exact hg
    refine (sum_congr rfl fun y _ => (leaf p hp y).symm).trans ?_
    rw [asLeaves (law p H)]
    exact ((tree.2.2 p hp).1 H le_rfl).1
  let pair := fun t σ i => plans i t σ
  have fp (t) (ht : t ≤ T) (σ) : ∀ i, pair t σ i ∈ U i := fun i => feasible i t ht σ
  have leafP (t) (ht : t ≤ T) (σ) (y : Z) :
      P t σ y = law (pair t σ) H y.val := (leaf _ (fp t ht σ) y).symm
  have cn (t z) : 0 ≤ χ t z := by
    induction t generalizing z with
    | zero => exact hc z
    | succ t ih => exact mul_nonneg (ih (up z)) (hc z)
  have rn (i h t) (ht : t < T) (σ x) : 0 ≤ r i h t σ x :=
    mul_nonneg (cn (d i h) x) ((feasible (!(i==1)) t ht.le σ).1 (act (!(i==1)) x))
  have boxed (i) (u) (hu : u ∈ Q i) (e) : 0 ≤ u e ∧ u e ≤ 1 := by
    obtain ⟨b,hb,rfl⟩ := hu
    exact box i _ hb e
  have qok (i t) (ht : t ≤ T) (σ) : q₀ i t σ ∈ Q i :=
    ⟨plans (i==1) t σ,feasible (i==1) t ht σ,rfl⟩
  have gapLaw : (∀ ω t, t < T → ∀ u ∈ Q 0, lossTot 0 ω t (q 0 ω t) - lossTot 0 ω t u = J u (q 1 ω t) - J (q 0 ω t) (q 1 ω t)) ∧
      (∀ ω t, t < T → ∀ u ∈ Q 1, lossTot 1 ω t (q 1 ω t) - lossTot 1 ω t u = J (q 0 ω t) (q 1 ω t) - J (q 0 ω t) u) := by
    let stage := fun (i : Bool) (b : ∀ j, D j → ℝ) (j : Fin H) =>
      ∑ x ∈ nodes (j.val+1), law b (j.val+1) x * cost i x
    have payAll (b : ∀ j, D j → ℝ) (hb : ∀ j, b j ∈ U j) :
        (∑ j, stage true b j) = J (project 0 (b false)) (project 1 (b true)) := by
      unfold J reward
      simp_rw [← leaf b hb, mul_sum]
      rw [sum_comm (s := (univ : Finset Z))]
      refine sum_congr rfl fun j _ => ?_
      rw [asLeaves (fun y => law b H y * cost true ((up^[H-(j.val+1)]) y))]
      exact ((tree.2.2 b hb).2.2.1 (j.val+1) j.isLt (cost true)).symm
    have paid (b : ∀ j, D j → ℝ) (hb : ∀ j, b j ∈ U j) :
        (∑ j, stage false b j) = (H:ℝ) - J (project 0 (b false)) (project 1 (b true)) := by
      have sub (j : Fin H) : stage false b j = 1 - stage true b j := by
        unfold stage
        simp_rw [complement, mul_sub, mul_one, sum_sub_distrib]
        rw [((tree.2.2 b hb).1 _ j.isLt).1]
      simp_rw [sub, sum_sub_distrib, payAll b hb]
      simp
    have factor (i : Bool) (b : ∀ j, D j → ℝ) (hb : ∀ j, b j ∈ U j)
        (j : Fin H) x (hx : x ∈ nodes (j.val+1)) :
        law b (j.val+1) x =
          b i (act i x) * (χ (j.val+1) x * b (!i) (act (!i) x)) := by
      rw [(((tree.2.2 b hb).1 _ j.isLt).2 _ hx).2]
      simp only [ownmass,Nat.succ_ne_zero,if_false]
      change χ (j.val+1) x * b false (act false x) * b true (act true x) = _
      cases i
      · exact congrArg (· * b true (act true x)) (mul_comm _ _)
          |>.trans (mul_assoc _ _ _)
      · exact mul_comm _ _
    have compare (i : Fin 2) (ω : Ω) (t) (ht : t < T) (b : ∀ j, D j → ℝ)
        (hb : ∀ j, b j ∈ U j) (same : b (!(i==1)) = pair t (hist t ω) (!(i==1))) :
        lossTot i ω t (q i ω t) - lossTot i ω t (project i (b (i==1))) =
          (∑ j, stage (i==1) (pair t (hist t ω)) j) - ∑ j, stage (i==1) b j := by
      let g := pair t (hist t ω)
      have hg : ∀ j, g j ∈ U j := fp t ht.le (hist t ω)
      have activeLoss (p : ∀ j, D j → ℝ) (hp : ∀ j, p j ∈ U j)
          (eq : p (!(i==1)) = g (!(i==1))) (h : Fin (K i)) :
          (∑ e, project i (p (i==1)) (h,e) * v false i ω t (h,e)) =
            stage (i==1) p (active i h) := by
        unfold stage
        rw [← sum_fiberwise (nodes (d i h)) (label i h)
          (fun x => law p (d i h) x * cost (i==1) x)]
        apply sum_congr rfl
        intro e _
        unfold v v₀
        rw [mul_sum]
        apply sum_congr rfl
        intro x hx
        obtain ⟨mem,lab⟩ := mem_filter.mp hx
        have ver : law p (d i h) x =
            p (i==1) (act (i==1) x) * (χ (d i h) x * p (!(i==1)) (act (!(i==1)) x)) :=
          factor (i==1) p hp (active i h) x mem
        change label i h x = e at lab
        change x ∈ nodes (d i h) at mem
        rw [← lab,rep i _ (hp _) h x mem,ver,eq,← mul_assoc (p (i==1) (act (i==1) x))]
        rfl
      let f := fun j => stage (i==1) g j - stage (i==1) b j
      have dropEq : ∑ j ∈ univ.image (active i), f j = ∑ j, f j := by
        refine sum_subset (subset_univ _) ?_
        intro j _ out
        have off : ∀ h, active i h ≠ j := fun h eq => out (mem_image.mpr ⟨h,mem_univ _,eq⟩)
        apply sub_eq_zero.mpr
        rcases inactive i j off with ⟨cst,cons⟩ | fixed
        · have atConst (p : ∀ j, D j → ℝ) (hp : ∀ j, p j ∈ U j) :
              stage (i==1) p j = cst := by
            refine (sum_congr rfl (fun x hx => congrArg (law p (j.val+1) x * ·) (cons x hx))).trans ?_
            rw [← sum_mul,((tree.2.2 p hp).1 _ j.isLt).1,one_mul]
          exact (atConst g hg).trans (atConst b hb).symm
        · refine sum_congr rfl fun x hx => ?_
          rw [factor (i==1) g hg j x hx,factor (i==1) b hb j x hx,
            fixed _ (hg _) _ (hb _) x hx,same]
      rw [sum_image (inj i).injOn] at dropEq
      change (∑ h, ∑ e, project i (g (i==1)) (h,e) * v false i ω t (h,e)) -
        (∑ h, ∑ e, project i (b (i==1)) (h,e) * v false i ω t (h,e)) = _
      simp_rw [activeLoss g hg rfl,activeLoss b hb same]
      rw [← sum_sub_distrib,← sum_sub_distrib]
      exact dropEq
    constructor
    · intro ω t ht u hu
      obtain ⟨a,ha,rfl⟩ := hu
      let p : ∀ i, D i → ℝ := fun i => match i with
        | false => a
        | true => plans true t (hist t ω)
      have hp : ∀ i, p i ∈ U i := by
        intro i
        cases i
        · exact ha
        · exact feasible _ _ ht.le _
      have hh := compare 0 ω t ht p hp rfl
      change _ = (∑ j, stage false (pair t (hist t ω)) j) - ∑ j, stage false p j at hh
      rw [paid _ (fp t ht.le (hist t ω)),paid p hp] at hh
      exact hh.trans (by rw [sub_sub_sub_cancel_left]; rfl)
    · intro ω t ht u hu
      obtain ⟨a,ha,rfl⟩ := hu
      let p : ∀ i, D i → ℝ := fun i => match i with
        | false => plans false t (hist t ω)
        | true => a
      have hp : ∀ i, p i ∈ U i := by
        intro i
        cases i
        · exact feasible _ _ ht.le _
        · exact ha
      have hh := compare 1 ω t ht p hp rfl
      change _ = (∑ j, stage true (pair t (hist t ω)) j) - ∑ j, stage true p j at hh
      rw [payAll _ (fp t ht.le (hist t ω)),payAll p hp] at hh
      exact hh

  have grouped (i h t) (ht : t < T) (σ) (u) (hu : u ∈ Q i) :
      ∑ e, u (h,e) * v₀ true i t σ (h,e) = 1 := by
    obtain ⟨b,hb,rfl⟩ := hu
    have massAt := (((tree.2.2 _ (fp t ht.le σ)).2.2.2 (active i h).val
      (active i h).isLt (i==1)).2.1 b hb).1
    change (∑ x ∈ nodes (d i h), b (act (i == 1) x)*r i h t σ x) = 1 at massAt
    rw [← massAt,← sum_fiberwise (nodes (d i h)) (label i h) (fun x =>
      b (act (i == 1) x)*r i h t σ x)]
    refine sum_congr rfl fun e _ => ?_
    unfold v₀
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← (mem_filter.mp hx).2,rep i b hb h x (mem_filter.mp hx).1]
    simp
  have bounds (i t) (ht : t < T) (σ) (e) :
      0 ≤ v₀ false i t σ e ∧ v₀ false i t σ e ≤ v₀ true i t σ e ∧ v₀ true i t σ e ≤ 1 := by
    obtain ⟨h,a⟩ := e
    have p (j : E) : 0 ≤ v₀ true i t σ (h,j) := by
      simp only [v₀,if_true,mul_one]
      exact sum_nonneg (fun x _ => rn i h t ht σ x)
    refine ⟨?_,?_,?_⟩
    · simp only [v₀,Bool.false_eq_true,if_false]
      exact sum_nonneg (fun x _ => mul_nonneg (rn i h t ht σ x) (hloss (i==1) x).1)
    · simp only [v₀,Bool.false_eq_true,if_false,if_true,mul_one]
      exact sum_le_sum (fun x _ => mul_le_of_le_one_right (rn i h t ht σ x) (hloss _ x).2)
    · by_cases occurs : ∃ x ∈ nodes (d i h), label i h x = a
      · obtain ⟨x,hx,rfl⟩ := occurs
        obtain ⟨b,hb,eq⟩ := tree.1 (i == 1) (act (i == 1) x)
        have inQ : project i b ∈ Q i := ⟨b,hb,rfl⟩
        have le := single_le_sum (f:=fun a => project i b (h,a) * v₀ true i t σ (h,a))
          (fun a _ => mul_nonneg (box i b hb (h,a)).1 (p a)) (mem_univ (label i h x))
        rw [grouped i h t ht σ _ inQ,rep i b hb h x hx,eq,one_mul] at le
        exact le
      · have empty : (nodes (d i h)).filter (fun x => label i h x = a) = ∅ := by
          ext x
          simp only [mem_filter,notMem_empty,iff_false]
          exact fun ⟨hx,ex⟩ => occurs ⟨x,hx,ex⟩
        simp [v₀,empty]
  have moment (i : Fin 2) (k : Bool) (h : Fin (K i)) e t (ht : t < T) (σ : S) :
      (∑ y, P t σ y * (if pick i h y = e then (if k then (1:ℝ) else loss i h y) else 0)) =
         q₀ i t σ (h,e) * v₀ k i t σ (h,e) := by
    let F := fun x => if label i h x = e then
      (if k then (1:ℝ) else cost (i==1) x) else 0
    have marg := (tree.2.2 _ (fp t ht.le σ)).2.2.1 (d i h) (active i h).isLt F
    have lawAt (x) (hx : x ∈ nodes (d i h)) :
        law (pair t σ) (d i h) x = q₀ i t σ (h,label i h x) * r i h t σ x := by
      have pre := (tree.2.2 _ (fp t ht.le σ)).2.1 (d i h) (active i h).isLt x hx
      have fact := (tree.2.2 _ (fp t ht.le σ)).2.2.2 _ (active i h).isLt (i==1)
      refine pre.symm.trans ((fact.2.2.2 x hx).trans ?_)
      unfold q₀
      rw [rep i _ (feasible _ t ht.le σ) h x hx]
    simp_rw [leafP t ht.le σ]
    refine (asLeaves (fun y => law (pair t σ) H y * F ((up^[H-d i h]) y))).trans (marg.trans ?_)
    unfold v₀
    rw [sum_filter,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [lawAt _ hx]
    by_cases same : label i h x = e
    · simp [F,same,mul_assoc]
    · simp [F,same]
  obtain ⟨positive,total,record,pred,cell,test⟩ :=
    applyTape leaf₀ T K Q ix chance pick loss q₀ v₀ qok (fun i u hu e =>
      (boxed i u hu e).1) (fun y => cn H y.val) normal moment
  refine ⟨normal,boxed,fun i ω t ht => qok i t ht (hist t ω),fun i ω t _ h =>
    hloss (i==1) (path i h (draw t ω.val)),fun i ω t ht e =>
    bounds i t ht (hist t ω) e,fun i ω t ht x hx h => grouped i h t ht (hist t ω) x hx,
    positive,total,record,pred,cell,test,gapLaw⟩

end AdaptiveFTRL.Foundations.FromTree
