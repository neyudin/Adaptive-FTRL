import Mathlib

namespace AdaptiveFTRL.Foundations.TotalLinkFull
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 11000
open Finset Real
open scoped Classical

open MeasureTheory

/- Theorem 18 and the confidence bound. The single menu has K actions
   and d₀ remaining stages. Experiment 0 raises one Bernoulli mean
   above 1/2. Experiment 1 rewards only the hidden action. Experiment
   2 rewards this action with probability 3/4. All three use the same
   displayed menus, training interface, recommendation interface, law of
   one episode and failure criterion. The learner may inspect both past
   private records and use any joint seed distribution. The proof derives
   the realization flows from the actions' local probabilities. Failure
   uses the Nash gap of the terminal payoff against all feasible flows.

   The finite partition records actions on each possible binary transcript
   and the threshold events for every hidden arm. For the deterministic
   family, only the all-zero transcript is needed. The probability assigned
   to it by the same one-step law is one on any cell that never tests the
   hidden arm on that transcript. -/
theorem result (H X Y : ℕ) (hH : 0 < H) (hE : 0 < max X Y) :
    let E : ℕ := max X Y
    let d₀ : ℕ := min E H
    let K : ℕ := E/d₀ + 1
    let D : ℕ := X * min X H + Y * min Y H
    ∃ (i : Fin 2) (h : ℕ) (a : Fin 2 → ℕ → ℕ) (hk : 2 ≤ a i h),
    i = (if Y ≤ X then 0 else 1) ∧ h = H-d₀+1 ∧
    (∀ p t, a p t = if p = i ∧ h ≤ t then K else 1) ∧
    d₀*(K-1) ≤ E ∧ 2 ≤ K ∧ D ≤ 2*K*d₀^2 ∧
    1 ≤ h ∧ h ≤ H ∧ a i h = K ∧
    (∀ p, (∑ t ∈ Icc 1 H, a p t) = H + (if p = i then d₀*(K-1) else 0)) ∧
    (∑ t ∈ Icc 1 H, a 0 t) ≤ H + X ∧ (∑ t ∈ Icc 1 H, a 1 t) ≤ H + Y ∧
    ∀ (experiment : Fin 3) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1/8 →
    let sparse := decide (experiment ≠ 0)
    let randomHit := decide (experiment = 2)
    (randomHit = true → ε ≤ (d₀:ℝ)/3) →
    (sparse = false → ε ≤ (d₀:ℝ)/16) →
    (sparse = true → (d₀:ℝ)/16 ≤ ε ∧ (randomHit = false →
      ε < (1 - 1 / (((K/2 : ℕ) : ℝ) + 1)) * d₀)) →
    let parent := fun (i : Fin 2) (t j : ℕ) => if j < a i t then j else 0
    let menu := fun i t u => (range (a i (t+1))).filter fun j => parent i t j = u
    let legal := fun i (z : ℕ → ℕ) => z 0 = 0 ∧ ∀ t < H, z (t+1) ∈ menu i t (z t)
    let tape := fun i j t => if j < a i t then j else 0
    let last := fun i (z : ℕ → ℕ) (h : ℕ) =>
      Nat.rec (motive := fun _ => Option (ℕ × ℕ)) none
        (fun t prev => if 2 ≤ (menu i t (z t)).card then some (t+1, z (t+1)) else prev) h
    let prefixOf := fun (z : ℕ → ℕ) (h : ℕ) => fun j : Fin (h+1) => z j.val
    let k : ℕ := a i h
    let d : ℝ := ↑(H-h+1:ℕ)
    let _amp : ℝ := if sparse then (if randomHit then 3/4 else 1) else 4*ε/d
    let mean := fun (j : Fin k) (r : ℕ) =>
      if sparse then (if r = j.val then (if randomHit then (3/4:ℝ) else 1) else 0)
      else if r = j.val then 1/2 + 4*ε/d else 1/2
    let U := fun (g : ℕ → ℝ) r => ∑ _s ∈ Icc h H, if i = 0 then g r else 1-g r
    let _gain := fun j (p : ℕ → ℝ) r =>
      let avg := ∑ b ∈ range k, p b * U j b
      if i = 0 then U j r - avg else avg - U j r
    let pay := fun (b : Bool) (s : ℕ) =>
      if h ≤ s ∧ s ≤ H then (if i = 0 then b else !b) else false
    let reward := fun b => ∑ s ∈ Icc 1 H, if pay b s then (1:ℝ) else 0
    let Path := Fin 2 → ℕ → ℕ
    let Record := List (Path × (ℕ → Bool))
    let index := fun b : Bool => if b then (1:Fin 2) else 0
    let _row := fun l => a (index l)
    let side := i == (1:Fin 2)
    let Q := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
      (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
      ∀ t < H, ∀ r < a l t, ∑ u ∈ menu l t r, x (t+1) u = x t r}
    let mass := fun (g : ℕ → ℝ) r s => g (parent i h (if side then s else r))
    let J := fun g (x y : ℕ → ℕ → ℝ) =>
      ∑ r ∈ range (a 0 H), ∑ s ∈ range (a 1 H),
        x H r * y H s * (mass g r s * (if side then 0 else d) +
          (1-mass g r s) * (if side then d else 0))
    let nash := fun g x y => sSup ((fun v => J g v y) '' Q 0) - sInf (J g x '' Q 1)
    let view := fun b (t : ℕ) (u : ℕ) => if u ≤ t then pay b u else false
    let rule := fun (Seed : Type) => Seed → Record → Fin 2 → ℕ → ℕ → Finset ℕ → (ℕ → Bool) → ℕ
    let rollout := fun (Seed : Type) (pick : rule Seed) (s : Seed) (R : Record) b l (t : ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun j r => pick s R l j r (menu l j r) (view b j)) t
    let Trace := List (Finset ℕ × ℕ × Bool)
    let visible := fun (l : Fin 2) (t : ℕ) (r : ℕ) (v : ℕ → Bool) =>
      (List.range t).map fun j => (menu l j (parent l j r), parent l (j+1) r,
        if l = 0 then v (j+1) else !(v (j+1)))
    let past := fun (l : Fin 2) (R : Record) =>
      R.map (fun e => visible l H (e.1 l H) e.2)
    let own := fun (l : Fin 2) (t r : ℕ) =>
      (List.range t).map fun j => (menu l j (parent l j r), parent l (j+1) r)
    let action := fun (Seed : Type) =>
      Seed → Fin 2 → (Fin 2 → List Trace) → Trace → Finset ℕ → ℕ
    let response := fun (Seed : Type) =>
      Seed → Fin 2 → (Fin 2 → List Trace) → List (Finset ℕ × ℕ) → Finset ℕ → ℕ → ℝ
    let restrict := fun (Seed : Type) (f : action Seed) =>
      fun (s : Seed) (R : Record) (l : Fin 2) (t r : ℕ) (m : Finset ℕ) (v : ℕ → Bool) =>
        f s l (fun p => past p R) (visible l t r v) m
    let localProb := fun (Seed : Type) (q : response Seed) (s : Seed) (R : Record)
        (l : Fin 2) (t r : ℕ) => q s l (fun p => past p R) (own l t r) (menu l t r)
    let realize := fun (Seed : Type) (q : response Seed) (s : Seed) (R : Record) (l : Fin 2) =>
      Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 1)
        (fun t w j => w (parent l t j) * localProb Seed q s R l t (parent l t j) j)
    let feasible := fun (G : Set (ℕ → ℝ)) (T : ℕ) =>
      let Ω := Fin T → Bool
      let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
      let cyl := fun (t : ℕ) (ω : Ω) => {v : Ω | ∀ q < t, bit q v = bit q ω}
      ∃ (Seed : Type) (_sm : MeasurableSpace Seed) (ν : Measure Seed)
        (f : action Seed) (q : response Seed),
      let move := rollout Seed (restrict Seed f)
      let out := realize Seed q
      IsProbabilityMeasure ν ∧
      (∀ s l D C (m : Finset ℕ), m.Nonempty → f s l D C m ∈ m) ∧
      (∀ s l D C (m : Finset ℕ), m.Nonempty →
        (∀ j ∈ m, 0 ≤ q s l D C m j) ∧ (∑ j ∈ m, q s l D C m j) = 1) ∧
      let hist := fun s ω t => Nat.rec (motive := fun _ => Record) []
        (fun n R => R ++ [(move s R (bit n ω), pay (bit n ω))]) t
      let arm := fun s t ω =>
        let r := move s (hist s ω t) false i h
        if hr : r < k then (⟨r, hr⟩ : Fin k) else ⟨0,lt_of_lt_of_le (by decide : 0 < 2) hk⟩
      let plan := fun s ω => out s (hist s ω T) i h
      (∀ t ω, Measurable (fun s => arm s t ω)) ∧
      (∀ ω r, Measurable (fun s => plan s ω r)) ∧
      ∀ g ∈ G, ∃ μ : Measure (Seed × Ω),
        IsProbabilityMeasure μ ∧
        (∀ A : Set Seed, MeasurableSet A → μ.real (A ×ˢ Set.univ) = ν.real A) ∧
        (∀ t < T, ∀ (ω : Ω) (A : Set Seed), MeasurableSet A → ∀ r,
          (∀ s ∈ A, ∀ v ∈ cyl t ω, move s (hist s v t) (bit t v) i h = r) →
          μ.real (A ×ˢ cyl (t+1) ω) =
            μ.real (A ×ˢ cyl t ω) * (if bit t ω then g r else 1-g r)) ∧
        μ.real {x : Seed × Ω | ε < nash g (out x.1 (hist x.1 x.2 T) 0)
          (out x.1 (hist x.1 x.2 T) 1)} ≤ δ
    let refined := (D:ℝ) * log (1/(2*δ)) / (1024 * ε^2 * log 4)
    let target := if randomHit then refined else if sparse then 3*(k:ℝ)/8 else ((k:ℝ)-1)*d^2 / (128*ε^2) * log (1/δ)
    let lower := if randomHit then refined else if sparse then 3*(D:ℝ)/(4096*ε^2) else (D:ℝ) / (512*ε^2) * log (1/(4*δ))
    ∀ G : Set (ℕ → ℝ), (∀ j, mean j ∈ G) →
    (∀ i t, t < H → ∀ u < a i t,
       (menu i t u).card = if u = 0 then 1 + (a i (t+1) - a i t) else 1) ∧
    (∀ i j, legal i (tape i j)) ∧
    (∀ i h, h ≤ H → ∀ j < a i h, tape i j h = j) ∧
    (∀ i h, h ≤ H → ∀ z, legal i z →
        z h < a i h ∧ prefixOf z h = prefixOf (tape i (z h)) h ∧
          last i z h = last i (tape i (z h)) h) ∧
    (∀ i h, h ≤ H →
       ((range (a i h)).image (fun j => prefixOf (tape i j) h)).card = a i h ∧
       ((range (a i h)).image (fun j => last i (tape i j) h)).card = a i h) ∧
    (∀ g r, U g r = g r * reward true + (1 - g r) * reward false) ∧
    (∀ j r, mean j r ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ l z, legal l z → ∀ t ≤ H, ∀ v, visible l t (z t) v =
      (List.range t).map (fun j => (menu l j (z j), z (j+1),
        if l = 0 then v (j+1) else !(v (j+1))))) ∧

    lower ≤ target ∧ (∀ T, feasible G T → target ≤ (T:ℝ) ∧ lower ≤ (T:ℝ)) ∧
    (∀ S : Set ℕ, S.Nonempty → (∀ T ∈ S, feasible G T) → lower ≤ (sInf S : ℕ)) := by
  have confidence {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
      (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
      (k d D N : ℕ) (hk : 2 ≤ k) (hd : 0 < d) (hD : D ≤ 2*k*d^2)
      (ε δ : ℝ) (he : (d:ℝ)/16 ≤ ε) (he' : ε ≤ (d:ℝ)/3) (hd0 : 0 < δ) (hd1 : δ ≤ 1/8)
      (n : Ω → Fin k → ℕ) (out fail : Ω → Fin k → ℝ)
      (hn : ∀ i, ∑ j, n i j ≤ N)
      (hpos : ∀ i j, 0 ≤ out i j) (hsum : ∀ i, ∑ j, out i j = 1)
      (hf : ∀ i j, 0 ≤ fail i j)
      (hzero : ∀ i j, ε < (3/4:ℝ)*d*(1-out i j) →
         (1/(4:ℝ))^(n i j) ≤ fail i j)
      (hacc : ∀ j, ∑ i, w i * fail i j ≤ δ) :
      ((k:ℝ)-1) / k * exp (-((N:ℝ) / (k-1:ℝ)) * log 4) ≤ δ ∧
      (D:ℝ) * log (1/(2*δ)) / (1024 * ε^2 * log 4) ≤ N := by
    let m := (k:ℝ)-1
    let b := (N:ℝ)/m
    let L := log 4
    have kk : 2 ≤ (k:ℝ) := by exact_mod_cast hk
    have km : 0 < m := by unfold m; linarith
    have hk0 : 0 < (k:ℝ) := by linarith
    have b0 : 0 ≤ b := by unfold b; positivity
    have bm : b*m = N := div_mul_cancel₀ _ km.ne'
    have l0 : 0 < L := Real.log_pos (by norm_num)
    have dd : 0 < (d:ℝ) := by exact_mod_cast hd
    let bad (i : Ω) := univ.filter (fun j => out i j ≤ 1/2)
    have many (i : Ω) : m ≤ ((bad i).card : ℝ) := by
      let heavy := univ.filter (fun j => 1/2 < out i j)
      have hcard : heavy.card ≤ 1 := by
        by_contra! h
        have ne : heavy.Nonempty := card_pos.mp (by omega)
        have hh : (∑ _j ∈ heavy, (1:ℝ)/2) < ∑ j ∈ heavy, out i j :=
          sum_lt_sum_of_nonempty ne (fun j hj => (mem_filter.mp hj).2)
        have ht : ∑ j ∈ heavy, out i j ≤ 1 :=
          (sum_le_univ_sum_of_nonneg (hpos i)).trans_eq (hsum i)
        rw [sum_const,nsmul_eq_mul] at hh
        have h₂ : (2:ℝ) ≤ heavy.card := by exact_mod_cast h
        linarith
      have hu : univ ⊆ bad i ∪ heavy := by
        intro j _
        rcases le_or_gt (out i j) (1/2) with hj | hj
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
      have kt := (card_le_card hu).trans (card_union_le _ _)
      rw [card_univ,Fintype.card_fin] at kt
      have kt' : (k:ℝ) ≤ (bad i).card + (1:ℝ) := by
        exact_mod_cast kt.trans (Nat.add_le_add_left hcard _)
      unfold m
      linarith
    have one (i : Ω) : m * exp (-b * L) ≤ ∑ j, fail i j := by
      have tot : (∑ j ∈ bad i, (n i j : ℝ)) ≤ N := by
        exact_mod_cast (sum_le_univ_sum_of_nonneg (s := bad i)
          (fun j => Nat.zero_le (n i j))).trans (hn i)
      have cnt : m ≤ ∑ j ∈ bad i, ((1+b*L) - (n i j : ℝ) * L) := by
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul]
        have h₁ := mul_le_mul_of_nonneg_right (many i) (show 0 ≤ 1+b*L by positivity)
        have h₂ := mul_le_mul_of_nonneg_right tot l0.le
        linarith only [h₁,h₂,congrArg (fun r : ℝ => r*L) bm]
      refine le_trans (mul_le_mul_of_nonneg_right cnt (Real.exp_pos _).le) ?_
      rw [sum_mul]
      apply le_trans _ (sum_le_univ_sum_of_nonneg (s := bad i) (hf i))
      apply sum_le_sum
      intro j hj
      have light : out i j ≤ 1/2 := (mem_filter.mp hj).2
      have lose : ε < (3/4:ℝ)*d*(1-out i j) := by
        linarith only [he',dd,mul_le_mul_of_nonneg_left light dd.le]
      refine le_trans ?_ (hzero i j lose)
      have tangent := Real.add_one_le_exp (b*L - (n i j : ℝ)*L)
      rw [show 1+b*L - (n i j:ℝ)*L = (b*L - (n i j:ℝ)*L)+1 by ring]
      refine (mul_le_mul_of_nonneg_right tangent (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,show b*L - (n i j:ℝ)*L + -b*L = -((n i j:ℝ)*L) by ring,
        Real.exp_neg,Real.exp_nat_mul,show exp L = 4 from Real.exp_log (by norm_num),one_div,inv_pow]
    have avg : m * exp (-b*L) ≤ (k:ℝ)*δ := by
      calc
        _ = ∑ i, w i * (m * exp (-b*L)) := by rw [← sum_mul,hs,one_mul]
        _ ≤ ∑ i, w i * ∑ j, fail i j := sum_le_sum
              fun i _ => mul_le_mul_of_nonneg_left (one i) (hw i)
        _ = ∑ j, ∑ i, w i * fail i j := by simp_rw [mul_sum]; rw [sum_comm]
        _ ≤ ∑ _j : Fin k, δ := sum_le_sum fun j _ => hacc j
        _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have frac : m / k * exp (-b*L) ≤ δ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hk0,mul_comm δ]
      exact avg
    refine ⟨frac,?_⟩
    have half : (k:ℝ)/2 ≤ m := by unfold m; linarith
    have small : exp (-b*L) ≤ 2*δ := by
      have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hk0).mpr
        (show (1/2:ℝ)*k ≤ m by linarith)) (exp_pos (-b*L)).le
      linarith only [h,frac]
    have lnum : log (1/(2*δ)) ≤ b*L := by
      rw [one_div,Real.log_inv]
      have hlog := Real.log_le_log (exp_pos _) small
      rw [Real.log_exp] at hlog
      linarith only [hlog]
    have ep : 0 < ε := by linarith only [dd,he]
    have d2 : (d:ℝ)^2 ≤ 256 * ε^2 := by
      nlinarith only [pow_le_pow_left₀ dd.le (show (d:ℝ) ≤ 16 * ε by linarith only [he]) 2]
    have dd' : (D:ℝ) ≤ 2 * (k:ℝ) * (d:ℝ)^2 := by exact_mod_cast hD
    have upper : (D:ℝ) ≤ 1024 * (ε^2 * m) := by
      linarith only [dd',mul_le_mul_of_nonneg_left d2 (Nat.cast_nonneg k),
                     mul_le_mul_of_nonneg_left half (sq_nonneg ε)]
    have lnonneg : 0 ≤ log (1/(2*δ)) :=
      Real.log_nonneg ((one_le_div (by positivity : 0 < 2*δ)).mpr (by linarith only [hd1]))
    apply (div_le_iff₀ (by positivity : 0 < 1024 * ε^2 * L)).mpr
    calc
      _ ≤ 1024 * (ε^2 * m) * (b * L) :=
            mul_le_mul upper lnum lnonneg (by positivity)
      _ = b*m*(1024*ε^2*L) := by ring
      _ = _ := by rw [bm]


  have cut (H h : ℕ) (hh : 1 ≤ h) (le : h ≤ H)
      (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
      (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
      (i : Bool) (g : ℕ → ℝ) :
      let parent := fun l t r => if r < a l t then r else 0
      let menu := fun l t r => (range (a l (t+1))).filter fun u => parent l t u = r
      let U := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
        (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
        ∀ t < H, ∀ r < a l t, ∑ u ∈ menu l t r, x (t+1) u = x t r}
      let purePlan := fun l j t r => if r = parent l t j then (1:ℝ) else 0
      let d := ((H-h+1:ℕ):ℝ)
      let w := fun r s => g (parent i h (if i then s else r))
      let J := fun x y : ℕ → ℕ → ℝ =>
        ∑ r ∈ range (a false H), ∑ s ∈ range (a true H),
          x H r * y H s * (w r s * (if i then 0 else d) + (1-w r s) * (if i then d else 0))
      let price := fun r => ∑ _ ∈ Icc h H, if i then 1-g r else g r
      let value := fun x : ℕ → ℕ → ℝ => ∑ r ∈ range (a i h), x h r * price r
      let gap := fun x y => sSup ((fun v => J v y) '' U false) - sInf (J x '' U true)
      (∀ l j, purePlan l j ∈ U l) ∧
      (∀ l, ∀ x ∈ U l, ∀ t ≤ H, ∑ r ∈ range (a l t), x t r = 1) ∧
      ∀ x ∈ U false, ∀ y ∈ U true,
        J x y = value (if i then y else x) ∧
        ∀ ε : ℝ, ε < gap x y ↔
          ∃ r < a i h, ε < if i then value y - price r else price r - value x := by
    intro parent menu U purePlan d w J price value gap
    have grow (l t s) (ht : t ≤ s) (hs : s ≤ H) : a l t ≤ a l s := by
      induction s,ht using Nat.le_induction with
      | base => exact le_rfl
      | succ s _ ih => exact (ih (by omega)).trans (mono l s hs)
    have size (l t) (ht : t ≤ H) : 0 < a l t := by
      have e := grow l 0 t (Nat.zero_le _) ht
      rw [root l] at e
      exact e
    have valid (l t) (ht : t ≤ H) (r) : parent l t r < a l t := by
      have p := size l t ht
      unfold parent
      split <;> omega
    have link (l t s) (ht : t ≤ s) (hs : s ≤ H) (r) :
        parent l t (parent l s r) = parent l t r := by
      have gl := grow l t s ht hs
      unfold parent
      split_ifs <;> omega
    have pure (l j) : purePlan l j ∈ U l := by
      refine ⟨?_,?_,?_⟩
      · have hj := valid l 0 (Nat.zero_le _) j
        rw [root l] at hj
        exact if_pos (by omega)
      · intro t _ r _
        unfold purePlan
        split <;> norm_num
      · intro t ht r _
        unfold purePlan
        rw [sum_ite_eq']
        have hm : parent l (t+1) j ∈ menu l t r ↔ r = parent l t j := by
          simp only [menu,mem_filter,mem_range,valid l (t+1) ht j,true_and,
            link l t (t+1) (by omega) ht j,eq_comm]
        by_cases e : r = parent l t j
        · rw [if_pos (hm.mpr e),if_pos e]
        · rw [if_neg (fun m => e (hm.mp m)),if_neg e]
    have project (l) (x) (hx : x ∈ U l) (t s) (ts : t ≤ s) (hs : s ≤ H) (f : ℕ → ℝ) :
        (∑ r ∈ range (a l s), x s r * f (parent l t r)) =
          ∑ r ∈ range (a l t), x t r * f r := by
      induction s,ts using Nat.le_induction with
      | base =>
        apply sum_congr rfl
        intro r hr
        rw [show parent l t r = r from if_pos (mem_range.mp hr)]
      | succ s ts ih =>
        have map : ∀ r ∈ range (a l (s+1)), parent l s r ∈ range (a l s) :=
          fun r _ => mem_range.mpr (valid l s (by omega) r)
        refine Eq.trans ?_ (ih (by omega))
        rw [← sum_fiberwise_of_maps_to map (fun r => x (s+1) r * f (parent l t r))]
        refine sum_congr rfl fun r hr => ?_
        rw [← hx.2.2 s hs r (mem_range.mp hr),sum_mul]
        refine sum_congr rfl fun b hb => ?_
        rw [← (mem_filter.mp hb).2,link l t s ts (by omega) b]
    have unit (l) (x) (hx : x ∈ U l) (t) (ht : t ≤ H) :
        (∑ r ∈ range (a l t), x t r) = 1 := by
      simpa [root,hx.1] using project l x hx 0 t (Nat.zero_le _) ht (fun _ => 1)
    have atPure (r) (hr : r < a i h) : value (purePlan i r) = price r := by
      unfold value purePlan
      rw [show parent i h r = r from if_pos hr]
      simp [ite_mul,hr]
    have reaches (x y) (hx : x ∈ U false) (hy : y ∈ U true) :
        J x y = value (if i then y else x) := by
      have pr (r) : price r = d * (if i then 1-g r else g r) := by
        simp only [price,sum_const,Nat.card_Icc,nsmul_eq_mul,d,show H+1-h=H-h+1 by omega]
      have eq (r s) : (w r s * (if i then 0 else d) + (1-w r s) * (if i then d else 0)) =
          price (parent i h (if i then s else r)) := by
        rw [pr]
        unfold w
        split <;> ring
      simp only [J,eq]
      cases i
      · refine Eq.trans ?_ (project false x hx h H le le_rfl price)
        refine sum_congr rfl fun r _ => ?_
        simp only [Bool.false_eq_true,if_false,← sum_mul,← mul_sum,unit true y hy H le_rfl,mul_one]
      · refine Eq.trans ?_ (project true y hy h H le le_rfl price)
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        simp only [if_true,← sum_mul,unit false x hx H le_rfl,one_mul]
    have interval (x) (hx : x ∈ U i) (lo hi : ℝ)
        (hlo : ∀ j ∈ range (a i h), lo ≤ price j)
        (hhi : ∀ j ∈ range (a i h), price j ≤ hi) :
        lo ≤ value x ∧ value x ≤ hi := by
      have same (r : ℝ) : ∑ j ∈ range (a i h), x h j * r = r := by
        rw [← sum_mul,unit i x hx h le,one_mul]
      exact ⟨(same lo).symm.trans_le (sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hlo j hj) (hx.2.1 h le j (mem_range.mp hj))),
        (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hhi j hj)
          (hx.2.1 h le j (mem_range.mp hj))).trans_eq (same hi)⟩
    have ne : (range (a i h)).Nonempty := ⟨0,mem_range.mpr (size i h le)⟩
    obtain ⟨u,hu,low⟩ := Finset.exists_min_image _ price ne
    obtain ⟨v,hv,high⟩ := Finset.exists_max_image _ price ne
    have bound (z) (hz : z ∈ U i) := interval z hz _ _ low high
    refine ⟨pure,unit,?_⟩
    intro x hx y hy
    refine ⟨reaches x y hx hy,?_⟩
    intro ε
    cases i
    · have row : IsGreatest ((fun q => J q y) '' U false) (price v) := by
        refine ⟨⟨purePlan false v,pure false v,(reaches _ _ (pure _ _) hy).trans (atPure v (mem_range.mp hv))⟩,?_⟩
        rintro _ ⟨q,hq,rfl⟩
        exact (reaches _ _ hq hy).trans_le (bound q hq).2
      have col : IsLeast (J x '' U true) (value x) := by
        refine ⟨⟨y,hy,reaches x y hx hy⟩,?_⟩
        rintro _ ⟨q,hq,rfl⟩
        exact (reaches _ _ hx hq).ge
      unfold gap
      rw [row.csSup_eq,col.csInf_eq]
      constructor
      · exact fun e => ⟨v,mem_range.mp hv,e⟩
      · rintro ⟨r,hr,e⟩
        exact e.trans_le (sub_le_sub_right (high r (mem_range.mpr hr)) _)
    · have row : IsGreatest ((fun q => J q y) '' U false) (value y) := by
        refine ⟨⟨x,hx,reaches x y hx hy⟩,?_⟩
        rintro _ ⟨q,hq,rfl⟩
        exact (reaches _ _ hq hy).le
      have col : IsLeast (J x '' U true) (price u) := by
        refine ⟨⟨purePlan true u,pure true u,(reaches _ _ hx (pure _ _)).trans (atPure u (mem_range.mp hu))⟩,?_⟩
        rintro _ ⟨q,hq,rfl⟩
        exact (reaches _ _ hx hq).ge.trans' (bound q hq).1
      unfold gap
      rw [row.csSup_eq,col.csInf_eq]
      constructor
      · exact fun e => ⟨u,mem_range.mp hu,e⟩
      · rintro ⟨r,hr,e⟩
        exact e.trans_le (sub_le_sub_left (low r (mem_range.mpr hr)) _)

  intro E d₀ K D
  let i : Fin 2 := if Y ≤ X then 0 else 1
  let h : ℕ := H-d₀+1
  let a : Fin 2 → ℕ → ℕ := fun p t => if p = i ∧ h ≤ t then K else 1
  have hd0 : 0 < d₀ := lt_min hE hH
  have hdk : d₀ ≤ E := min_le_left _ _
  have hdH : d₀ ≤ H := min_le_right _ _
  have aux : 1 ≤ E/d₀ := Nat.div_pos hdk hd0
  have hK : 2 ≤ K := by unfold K; omega
  have cap : D ≤ 2*E*d₀ := by
    have hx : X ≤ E := le_max_left _ _
    have hy : Y ≤ E := le_max_right _ _
    rw [two_mul,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hx (min_le_min_right _ hx))
      (Nat.mul_le_mul hy (min_le_min_right _ hy))
  have floor : E < K * d₀ := (Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self _)
  have bound : D ≤ 2*K*d₀^2 := by
    refine cap.trans ?_
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right d₀ (by simpa [mul_assoc] using Nat.mul_le_mul_left 2 floor.le)
  have fit : d₀*(K-1) ≤ E := by simpa [K] using Nat.mul_div_le E d₀
  have hh : 1 ≤ h := by unfold h; omega
  have hhH : h ≤ H := by unfold h; omega
  have hdval : H-h+1 = d₀ := by unfold h; omega
  have ha : a i h = K := by simp [a]
  have hk : 2 ≤ a i h := by rwa [ha]
  have root (l) : a l 0 = 1 := by simp [a,show ¬h ≤ 0 by omega]
  have mono (l t) (_ : t < H) : a l t ≤ a l (t+1) := by
    unfold a
    by_cases hl : l = i
    · simp only [hl,true_and]
      split_ifs <;> omega
    · simp [hl]
  have totalSize (p) : (∑ t ∈ Icc 1 H, a p t) = H + if p = i then d₀*(K-1) else 0 := by
    by_cases same : p = i
    · have eq (t) : a p t = 1 + (if h ≤ t then K-1 else 0) := by
        simp only [a,same,true_and]
        split_ifs <;> omega
      have tail : (Icc 1 H).filter (fun t => h ≤ t) = Icc h H := by
        ext t; simp only [mem_filter,mem_Icc]; omega
      simp_rw [eq]
      rw [sum_add_distrib,← sum_filter,tail,sum_const,sum_const,Nat.card_Icc,Nat.card_Icc,if_pos same]
      simp only [smul_eq_mul,mul_one]
      rw [show H+1-h=d₀ by omega]; omega
    · simp [a,same,Nat.card_Icc]
  have tx : ∑ t ∈ Icc 1 H, a 0 t ≤ H + X := by
    rw [totalSize]
    by_cases c : Y ≤ X
    · rw [show i = 0 by exact if_pos c,if_pos rfl]; exact Nat.add_le_add_left (by simpa [E,max_eq_left c] using fit) _
    · simp [i,c]
  have ty : ∑ t ∈ Icc 1 H, a 1 t ≤ H + Y := by
    rw [totalSize]
    by_cases c : Y ≤ X
    · simp [i,c]
    · have le : X ≤ Y := by omega
      rw [show i = 1 by exact if_neg c,if_pos rfl]; exact Nat.add_le_add_left (by simpa [E,max_eq_right le] using fit) _
  refine ⟨i,h,a,hk,rfl,rfl,fun _ _ => rfl,fit,hK,bound,hh,hhH,ha,totalSize,tx,ty,?_⟩
  clear_value i
  intro experiment ε δ he hδ hδ' sparse randomHit hr hs hl parent menu legal tape last prefixOf k d amp mean U gain pay reward Path
    Record index row side Q massJ J nash view rule rollout Trace visible past own action response
    restrict localProb realize feasible refined target lower
  have href : randomHit = true → ε ≤ d/3 := by unfold d; rwa [hdval]
  have submode : randomHit = true → sparse = true := by
    unfold randomHit sparse
    simp only [decide_eq_true_eq]
    intro h2
    rw [h2]
    decide
  have heSmall : sparse = false → ε ≤ d/16 := by unfold d; rwa [hdval]
  have heLarge : sparse = true → d/16 ≤ ε ∧ (randomHit = false → ε < (1 - 1 / (((k/2 : ℕ) : ℝ) + 1)) * d) := by
    unfold k d
    rwa [ha,hdval]
  have emb :
      (∀ i t, t < H → ∀ u < a i t,
         (menu i t u).card = if u = 0 then 1 + (a i (t+1) - a i t) else 1) ∧
      (∀ i j, legal i (tape i j)) ∧
      (∀ i h, h ≤ H → ∀ j < a i h, tape i j h = j) ∧
      (∀ i h, h ≤ H → ∀ z, legal i z →
          z h < a i h ∧ prefixOf z h = prefixOf (tape i (z h)) h ∧
            last i z h = last i (tape i (z h)) h) ∧
      (∀ i h, h ≤ H →
         ((range (a i h)).image (fun j => prefixOf (tape i j) h)).card = a i h ∧
         ((range (a i h)).image (fun j => last i (tape i j) h)).card = a i h) ∧
      (∀ i h, h ≤ H → ∀ j < a i h, ∀ (ρ : ℕ → ℝ),
         (∑ r ∈ range (a i h), ρ r) = 1 →
         ∀ d ε : ℝ, 0 < d → 0 < ε → ε ≤ d/16 →
         let mean := fun r => if r = j then 1/2 + 4*ε/d else 1/2
         (∀ r, mean r ∈ Set.Icc (0:ℝ) (3/4) ∧ mean r ≤ mean j) ∧
         d*mean j - (∑ r ∈ range (a i h), ρ r * (d*mean r)) = 4*ε*(1-ρ j)) := by
    have pos (i : Fin 2) (t : ℕ) (ht : t ≤ H) : 0 < a i t := by
      induction t with
      | zero => rw [root]; decide
      | succ t ih => exact (ih (by omega)).trans_le (mono i t ht)
    have size (i : Fin 2) (t : ℕ) (ht : t < H) (u : ℕ) (hu : u < a i t) :
        (menu i t u).card = if u = 0 then 1 + (a i (t+1) - a i t) else 1 := by
      have grow := mono i t ht
      by_cases h : u = 0
      · subst u
        have eq : menu i t 0 = insert 0 (Ico (a i t) (a i (t+1))) := by
          ext j
          simp only [menu,mem_filter,mem_range,parent,mem_insert,mem_Ico]
          split_ifs <;> omega
        rw [eq,card_insert_of_notMem (by rw [mem_Ico]; omega),Nat.card_Ico,if_pos rfl]
        omega
      · have eq : menu i t u = {u} := by
          ext j
          simp only [menu,mem_filter,mem_range,parent,mem_singleton]
          split_ifs <;> omega
        rw [eq,card_singleton,if_neg h]
    have ok (i : Fin 2) (j : ℕ) : legal i (tape i j) := by
      constructor
      · unfold tape
        rw [root]
        split_ifs <;> omega
      intro t ht
      have := pos i (t+1) ht
      have := mono i t ht
      simp only [menu,tape,mem_filter,mem_range,parent]
      split_ifs <;> omega
    have reach (i : Fin 2) (h : ℕ) (_ : h ≤ H) (j : ℕ) (hj : j < a i h) : tape i j h = j :=
      if_pos hj
    have valid (i : Fin 2) (z : ℕ → ℕ) (hz : legal i z) (t : ℕ) (ht : t ≤ H) :
        z t < a i t := by
      cases t with
      | zero => rw [hz.1,root]; decide
      | succ t => exact mem_range.mp (mem_filter.mp (hz.2 t ht)).1
    have historyEq (i : Fin 2) (z v : ℕ → ℕ) (hz : legal i z) (hv : legal i v)
        (t : ℕ) (ht : t ≤ H) (same : z t = v t) :
        prefixOf z t = prefixOf v t ∧ last i z t = last i v t := by
      induction t with
      | zero =>
        constructor
        · funext j
          have hj : j.val = 0 := by omega
          simpa [prefixOf,hj] using same
        · rfl
      | succ t ih =>
        have sz : parent i t (z (t+1)) = z t := (mem_filter.mp (hz.2 t ht)).2
        have sv : parent i t (v (t+1)) = v t := (mem_filter.mp (hv.2 t ht)).2
        have prev : z t = v t := by rw [← sz, ← sv, same]
        obtain ⟨hp,hl⟩ := ih (by omega) prev
        constructor
        · funext j
          by_cases e : j.val = t+1
          · simpa [prefixOf,e] using same
          · exact congrFun hp (⟨j.val, by omega⟩ : Fin (t+1))
        · change (if 2 ≤ (menu i t (z t)).card then some (t+1,z (t+1)) else last i z t) =
            (if 2 ≤ (menu i t (v t)).card then some (t+1,v (t+1)) else last i v t)
          rw [prev,same,hl]
    let code := fun c : Option (ℕ × ℕ) => (c.map Prod.snd).getD 0
    have decode (i : Fin 2) (z : ℕ → ℕ) (hz : legal i z)
        (t : ℕ) (ht : t ≤ H) : code (last i z t) = z t := by
      induction t with
      | zero => exact hz.1.symm
      | succ t ih =>
        change code (if 2 ≤ (menu i t (z t)).card then some (t+1,z (t+1)) else last i z t) =
          z (t+1)
        split_ifs with h
        · rfl
        rw [ih (by omega)]
        have hm := mem_filter.mp (hz.2 t ht)
        have hp := hm.2
        unfold parent at hp
        split_ifs at hp with he
        · exact hp.symm
        rw [size i t ht _ (valid i z hz t (by omega))] at h
        have lt := mem_range.mp hm.1
        split_ifs at h <;> omega
    refine ⟨size,ok,reach,?_,?_,?_⟩
    · intro i h hh z hz
      have val := valid i z hz h hh
      exact ⟨val,historyEq i z (tape i (z h)) hz (ok i (z h)) h hh (reach i h hh _ val).symm⟩
    · intro i h hh
      constructor
      · refine (card_image_of_injOn ?_).trans (card_range _)
        intro x hx y hy he
        have he' : tape i x h = tape i y h := congrFun he (⟨h,by omega⟩ : Fin (h+1))
        rwa [reach i h hh _ (mem_range.mp hx),reach i h hh _ (mem_range.mp hy)] at he'
      · refine (card_image_of_injOn ?_).trans (card_range _)
        intro x hx y hy he
        have he' := congrArg code he
        change code (last i (tape i x) h) = code (last i (tape i y) h) at he'
        rwa [decode i _ (ok i x) h hh, decode i _ (ok i y) h hh,
          reach i h hh _ (mem_range.mp hx),reach i h hh _ (mem_range.mp hy)] at he'
    · intro i h _ j hj ρ hρ d ε hd he he' mean
      constructor
      · intro r
        have up : 4*ε/d ≤ 1/4 := (div_le_iff₀ hd).mpr (by linarith)
        have lo : 0 ≤ 4*ε/d := by positivity
        simp only [mean,if_pos rfl,Set.mem_Icc]
        split_ifs <;> refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith
      have pay (r : ℕ) : ρ r * (d*mean r) =
          ρ r * (d/2) + (if r = j then ρ r * (4*ε) else 0) := by
        unfold mean
        split_ifs <;> field_simp
        ring
      simp_rw [pay]
      rw [sum_add_distrib,← sum_mul,hρ,sum_ite_eq',if_pos (mem_range.mpr hj)]
      simp only [mean,if_pos rfl]
      field_simp
      ring

  have test {Ω Seed : Type} [Fintype Ω] [DecidableEq Ω] (k T : ℕ) (hk : 2 ≤ k)
      (ε d δ : ℝ) (he : 0 < ε) (hd : 0 < d) (he' : ε ≤ d / 16)
      (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
      (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
      (A : Seed → ℕ → Ω → Fin k) (bit : ℕ → Ω → Bool)
      (flip : ℕ → Ω ≃ Ω)
      (law : ∀ t < T, ∀ ω, w (flip t ω) = w ω)
      (coin : ∀ t < T, ∀ ω, bit t (flip t ω) = !(bit t ω))
      (past : ∀ t < T, ∀ s < t, ∀ ω, bit s (flip t ω) = bit s ω)
      (causal : ∀ a t, t < T → ∀ s ≤ t, ∀ ω, A a s (flip t ω) = A a s ω)
      (recmd : Seed → Ω → Fin k → ℝ) (nonneg : ∀ a ω j, 0 ≤ recmd a ω j)
      (valid : ∀ a ω, ∑ j, recmd a ω j = 1)
      (Pr : Set Seed → ℝ) (empty : Pr ∅ = 0) :
      let z := 8 * ε / d
      let code := fun a : Seed =>
        ((fun (t : Fin T) => A a t.val),
         (fun ω j => decide (ε < d*(4*ε/d)*(1 - recmd a ω j))))
      let mass := fun f => Pr {a | code a = f}
      let risk := fun (f : (Fin T → Ω → Fin k) × (Ω → Fin k → Bool)) (j : Fin k) =>
        ∑ ω, if f.2 ω j then w ω * ∏ t ∈ range T,
           (if h : t < T then
              if f.1 ⟨t,h⟩ ω = j then (if bit t ω then 1+z else 1-z) else 1
            else 1) else 0
      (∀ f, 0 ≤ mass f) → (∑ f, mass f = 1) →
      (∀ j, (∑ f, mass f * risk f j) ≤ δ) →
      ((k:ℝ)-1)*d^2 / (128*ε^2) * log (1/δ) ≤ (T:ℝ) := by
    classical
    intro z code mass risk hmass total accuracy
    have aggregate : ∑ f, mass f * (∑ j, risk f j) ≤ k*δ := by
      simp only [mul_sum]
      rw [sum_comm]
      exact (sum_le_sum (s := univ) (fun j _ => accuracy j)).trans
        (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
    have choose : ∃ a : Seed, (∑ j, risk (code a) j) ≤ k*δ := by
      by_contra! h
      obtain ⟨f₀,hf₀⟩ : ∃ f, 0 < mass f := by
        by_contra! h'
        have p := sum_nonpos (s := univ) (fun f _ => h' f)
        linarith
      have lt f (hf : 0 < mass f) : mass f * (k*δ) < mass f * ∑ j, risk f j := by
        have ex : ∃ a, code a = f := by
          by_contra! n
          have h0 : {a | code a = f} = (∅ : Set Seed) := by
            ext x; simp [n x]
          simp [mass,h0,empty] at hf
        obtain ⟨a,rfl⟩ := ex
        exact mul_lt_mul_of_pos_left (h a) hf
      have s : ∑ f, mass f * (k*δ) < ∑ f, mass f * ∑ j, risk f j := by
        refine sum_lt_sum ?_ ⟨f₀, mem_univ _, lt f₀ hf₀⟩
        intro f _
        rcases (hmass f).eq_or_lt with h0 | hp
        · simp [← h0]
        · exact (lt f hp).le
      rw [← sum_mul, total, one_mul] at s
      exact (not_lt.mpr aggregate) s
    obtain ⟨a₀,havg⟩ := choose
    let arm := A a₀
    let ρ := recmd a₀
    have adapt := causal a₀
    have hn := nonneg a₀
    have hs := valid a₀
    change ∀ t < T, ∀ s ≤ t, ∀ ω, arm s (flip t ω) = arm s ω at adapt
    change ∀ ω j, 0 ≤ ρ ω j at hn
    change ∀ ω, ∑ j, ρ ω j = 1 at hs
    let r := fun j t ω => if arm t ω = j then
        (if bit t ω then 1 + z else 1 - z) else 1
    let L := fun j n ω => ∏ t ∈ range n, r j t ω
    let fail := fun j => ∑ ω, if ε < d*(4*ε/d)*(1 - ρ ω j) then w ω * L j T ω else 0
    have hacc : ∑ j, fail j ≤ k*δ := by
      refine le_trans (le_of_eq ?_) havg
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro ω _
      simp only [code,decide_eq_true_eq,← show recmd a₀ = ρ by rfl]
      split
      · congr 1
        apply prod_congr rfl
        intro t ht
        rw [dif_pos (mem_range.mp ht)]
      · rfl
    have zp : 0 < z := by dsimp [z]; positivity
    have zsmall : z ≤ 1 / 2 := (div_le_iff₀ hd).mpr (by linarith)
    have rp (j : Fin k) (t : ℕ) (ω : Ω) : 0 < r j t ω := by
      unfold r
      split_ifs <;> linarith
    have lp (j : Fin k) (ω : Ω) : 0 < L j T ω :=
      Finset.prod_pos fun i _ => rp j i ω
    have norm (j : Fin k) (n : ℕ) (hnT : n ≤ T) : ∑ ω, w ω * L j n ω = 1 := by
      induction n with
      | zero => simpa [L] using hnorm
      | succ t ih =>
        have ht : t < T := hnT
        have pre (ω : Ω) : L j t (flip t ω) = L j t ω := by
          apply prod_congr rfl
          intro s hs'
          have hst := mem_range.mp hs'
          simp only [r, adapt t ht s hst.le ω, past t ht s hst ω]
        have pair (ω : Ω) : r j t (flip t ω) + r j t ω = 2 := by
          simp only [r, adapt t ht t le_rfl ω, coin t ht ω]
          cases bit t ω <;> by_cases hj : arm t ω = j <;> simp [hj] <;> ring
        have add (ω : Ω) :
            w (flip t ω) * L j (t+1) (flip t ω) + w ω * L j (t+1) ω =
            2 * (w ω * L j t ω) := by
          have step (a : Ω) : L j (t+1) a = L j t a * r j t a := prod_range_succ _ _
          rw [law t ht, step, step, pre, ← mul_add, ← mul_add, pair]
          ring
        have a := sum_congr (s₁ := univ) rfl (fun ω _ => add ω)
        rw [sum_add_distrib, ← mul_sum, ih ht.le,
          Equiv.sum_comp (flip t) (fun ω => w ω * L j (t+1) ω)] at a
        linarith
    -- Sum the log likelihoods over alternatives before averaging over tapes.
    let R := fun t ω => if bit t ω then 1+z else 1-z
    have one (t : ℕ) (ω : Ω) : ∑ j : Fin k, log (r j t ω) = log (R t ω) := by
      have e (j : Fin k) : log (r j t ω) = if arm t ω = j then log (R t ω) else 0 := by
        by_cases hj : arm t ω = j <;> simp [r,R,hj]
      simp only [e, sum_ite_eq, mem_univ, if_true]
    have ltape (ω : Ω) : ∑ j : Fin k, log (L j T ω) = ∑ t ∈ range T, log (R t ω) := by
      have e (j : Fin k) : log (L j T ω) = ∑ t ∈ range T, log (r j t ω) :=
        Real.log_prod fun t _ => (rp j t ω).ne'
      simp only [e]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => one t ω
    have p1 : 0 < 1-z := by linarith
    have p2 : 0 < 1+z := by positivity
    have flog (t : ℕ) (ht : t < T) :
        ∑ ω, w ω * log (R t ω) = log (1-z^2)/2 := by
      have pair (ω : Ω) :
          w (flip t ω) * log (R t (flip t ω)) + w ω * log (R t ω) =
          w ω * log (1-z^2) := by
        rw [law t ht, ← mul_add, show 1-z^2=(1-z)*(1+z) by ring,
          Real.log_mul p1.ne' p2.ne']
        simp only [R, coin t ht ω]
        cases bit t ω <;> simp [add_comm]
      have a := sum_congr (s₁ := univ) rfl (fun ω _ => pair ω)
      rw [sum_add_distrib, ← sum_mul, hnorm,
        Equiv.sum_comp (flip t) (fun ω => w ω * log (R t ω))] at a
      linarith
    let D := fun j => ∑ ω, w ω * log (L j T ω)
    have agg : ∑ j, D j = T * (log (1-z^2)/2) := by
      unfold D
      rw [sum_comm]
      simp only [← mul_sum, ltape]
      simp only [mul_sum]
      rw [sum_comm]
      exact (sum_congr rfl (fun t ht => flog t (mem_range.mp ht))).trans
        (by rw [sum_const,card_range,nsmul_eq_mul])
    -- Variational testing argument, applied to each alternative.
    let M := log (1/δ)
    have plus : 0 < 1 / δ := by positivity
    have high : 8 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
    have hm : 0 ≤ M := Real.log_nonneg (by linarith)
    have h2 : 3 * log 2 ≤ M := by
      have a := Real.log_le_log (x := (2:ℝ)^3) (by norm_num)
        (show (2:ℝ)^3 ≤ 1/δ by rw [show (2:ℝ)^3 = 8 by norm_num]; exact high)
      rw [Real.log_pow] at a
      rw [show ((3:ℕ):ℝ) = 3 by norm_num] at a
      exact a
    let bad := fun j ω => ε < d*(4*ε/d)*(1 - ρ ω j)
    let score := fun j ω => if bad j ω then M else 0
    let B := fun j => ∑ ω, w ω * score j ω
    have test (j : Fin k) : D j + B j ≤ log 2 - 1/2 + fail j / (2*δ) := by
      have point (ω : Ω) :
          w ω * log (L j T ω) + w ω * score j ω ≤
          w ω * log 2 + w ω * L j T ω / 2 +
            (if bad j ω then w ω * L j T ω else 0) / (2*δ) - w ω := by
        have l := lp j ω
        have h := hw ω
        by_cases fail : bad j ω
        · have a := Real.log_le_sub_one_of_pos
            (show 0 < L j T ω*(1/δ)/2 by positivity)
          rw [Real.log_div (by positivity) (by norm_num),Real.log_mul l.ne' plus.ne'] at a
          have aa := mul_le_mul_of_nonneg_left a h
          have b : w ω * (L j T ω*(1/δ)/2 - 1) = w ω * L j T ω / (2*δ) - w ω := by ring
          rw [b] at aa
          simp only [score,fail,if_true,M]
          linarith [mul_nonneg h l.le]
        · have a := Real.log_le_sub_one_of_pos (show 0 < L j T ω/2 by positivity)
          rw [Real.log_div l.ne' (by norm_num)] at a
          simp only [score,fail,if_false,mul_zero,zero_div]
          linarith [mul_le_mul_of_nonneg_left a h]
      have a := sum_le_sum (s := univ) (fun ω _ => point ω)
      simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul,
        hnorm,norm j T le_rfl] at a
      unfold D B fail
      unfold bad at a
      linarith only [a]
    -- At most one coordinate of the recommendation can carry mass ≥ 3/4.
    have count (ω : Ω) : ((k:ℝ)-1) * M ≤ ∑ j, score j ω := by
      have low (j : Fin k) (h : ¬bad j ω) : 3/4 ≤ ρ ω j := by
        unfold bad at h
        rw [mul_div_cancel₀ _ hd.ne'] at h
        apply le_of_mul_le_mul_left _ he
        linarith
      by_cases heavy : ∃ j, ¬bad j ω
      · obtain ⟨i,hi⟩ := heavy
        have eval' (j : Fin k) : score j ω = M - (if i = j then M else 0) := by
          by_cases ij : i = j
          · subst j; simp [score,hi]
          have hj : bad j ω := by
            by_contra n
            have a : ∑ l ∈ ({i,j} : Finset (Fin k)), ρ ω l ≤ ∑ l, ρ ω l :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => hn ω l)
            rw [sum_pair ij, hs] at a
            linarith [low i hi,low j n]
          simp [score,ij,hj]
        simp only [eval',sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
          sum_ite_eq,mem_univ,if_true]
        exact le_of_eq (by ring)
      · have a : ∀ j, bad j ω := by simpa using heavy
        simp only [score,a,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        linarith
    have count' : ((k:ℝ)-1) * M ≤ ∑ j, B j := by
      have a := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (count ω) (hw ω))
      unfold B
      rw [sum_comm]
      simpa only [← sum_mul, hnorm, one_mul, ← mul_sum] using a
    have sumtest := sum_le_sum (s := univ) (fun j _ => test j)
    rw [sum_add_distrib, agg, sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sumtest
    have failB : (∑ j, fail j) / (2*δ) ≤ (k:ℝ)/2 :=
      (div_le_iff₀ (by positivity)).mpr (by rw [show (k:ℝ)/2*(2*δ) = k*δ by ring]; exact hacc)
    -- Exact numerical constants.
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have info : ((k:ℝ)-1) * M ≤ 3 * T * (-log (1-z^2)/2) := by
      linarith only [sumtest, failB, count', mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (sub_nonneg.mpr hk') hm]
    have zsq : z^2 ≤ 1 / 4 := by nlinarith
    have pos : 0 < 1-z^2 := by linarith
    have dkl : -log (1-z^2)/2 ≤ (2/3)*z^2 := by
      have q := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
      rw [Real.log_inv] at q
      have a : (1-z^2)⁻¹ ≤ 1+(4/3)*z^2 := by
        rw [← one_div,div_le_iff₀ pos]
        linarith [mul_nonneg (sub_nonneg.mpr zsq) (sq_nonneg z)]
      linarith
    have tot := info.trans (mul_le_mul_of_nonneg_left dkl (by positivity))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have t := mul_le_mul_of_nonneg_right tot (sq_nonneg d)
    have e : 3 * T * (2/3*z^2) * d^2 = T * (128*ε^2) := by
      unfold z
      field_simp
      ring
    rw [e] at t
    change ((k:ℝ)-1)*d^2 * M ≤ (T:ℝ) * (128*ε^2)
    linarith only [t]

  obtain ⟨size,ok,reach,history,widths,payoffs⟩ := emb
  have hd : 0 < d := by unfold d; positivity
  have expected (g : ℕ → ℝ) (r) : U g r = g r * reward true + (1 - g r) * reward false := by
    have restrict (b : Bool) :
        reward b = ∑ s ∈ Icc h H, if pay b s then (1:ℝ) else 0 := by
      symm
      unfold reward
      apply Finset.sum_subset
      · intro s hs
        obtain ⟨hl,hu⟩ := mem_Icc.mp hs
        exact mem_Icc.mpr ⟨by omega,hu⟩
      · intro s _ hs
        have no : ¬ (h ≤ s ∧ s ≤ H) := fun z => hs (mem_Icc.mpr z)
        simp [pay,no]
    rw [restrict,restrict,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    have yes := mem_Icc.mp hs
    by_cases hi : i = 0 <;> simp [pay,yes,hi]
  have validMean (j : Fin k) (r : ℕ) : mean j r ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hm : sparse = true
    · simp [mean,hm,Set.mem_Icc]; split_ifs <;> norm_num
    · have he' := heSmall (by simpa using hm)
      have small : 4*ε/d ≤ 1/4 := (div_le_iff₀ hd).mpr (by linarith)
      have large : 0 < 4*ε/d := by positivity
      simp only [mean,if_neg hm,Set.mem_Icc]
      split_ifs <;> constructor <;> linarith
  intro G inside
  have standalone (T : ℕ) (ft : feasible G T) : target ≤ (T:ℝ) := by
    let Ω := Fin T → Bool
    let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
    let cyl := fun (t : ℕ) (ω : Ω) => {v : Ω | ∀ q < t, bit q v = bit q ω}
    obtain ⟨Seed,sm,ν,f,q,pν,hf,hq,marm,mplan,success⟩ := ft
    let pick := restrict Seed f
    let out := realize Seed q
    let move := rollout Seed pick
    have ne (l t r) (ht : t < H) (hr : r < a l t) : (menu l t r).Nonempty := by
      refine ⟨r, mem_filter.mpr ⟨mem_range.mpr (hr.trans_le (mono l t ht)),?_⟩⟩
      exact if_pos hr
    have hpick (s R l t r v) (ht : t < H) (hr : r < a l t) :
        pick s R l t r (menu l t r) v ∈ menu l t r :=
      hf s l _ _ _ (ne l t r ht hr)
    have fits (s R l) : out s R l ∈ Q l := by
      have pos (t : ℕ) (ht : t ≤ H) : 0 < a l t := by
        induction t with
        | zero => rw [root]; exact Nat.one_pos
        | succ t ih => exact (ih (by omega)).trans_le (mono l t ht)
      have recStep (t j) : out s R l (t+1) j =
          out s R l t (parent l t j) * localProb Seed q s R l t (parent l t j) j := rfl
      refine ⟨rfl,?_,?_⟩
      · intro t ht
        induction t with
        | zero => intro r hr; exact zero_le_one
        | succ t ih =>
          intro j hj
          have hp : parent l t j < a l t := by
            unfold parent
            split
            · assumption
            · exact pos t (by omega)
          have hm : j ∈ menu l t (parent l t j) := mem_filter.mpr ⟨mem_range.mpr hj,rfl⟩
          rw [recStep]
          exact mul_nonneg (ih (by omega) _ hp)
            ((hq s l (fun p => past p R) (own l t (parent l t j)) _ (ne l t _ ht hp)).1 j hm)
      · intro t ht r hr
        calc
          _ = ∑ j ∈ menu l t r, out s R l t r * localProb Seed q s R l t r j := by
            apply sum_congr rfl
            intro j hj
            rw [recStep,(mem_filter.mp hj).2]
          _ = _ := by
            rw [← mul_sum]
            have norm : (∑ j ∈ menu l t r, localProb Seed q s R l t r j) = 1 :=
              (hq s l _ _ _ (ne l t r ht hr)).2
            rw [norm,mul_one]
    have prior s R b l t (ht : t ≤ H) : move s R b l t < a l t := by
      induction t with
      | zero => change 0 < a l 0; rw [root]; exact Nat.one_pos
      | succ t ih =>
        have legalStep := hpick s R l t _ (view b t) ht (ih (by omega))
        exact mem_range.mp (mem_filter.mp legalStep).1
    have legalPath : ∀ s R b l, legal l (move s R b l) :=
      fun s R b l => ⟨rfl,fun t ht => hpick s R l t _ (view b t) ht (prior s R b l t ht.le)⟩
    have agree : ∀ s R b l t, t ≤ h → move s R b l t = move s R false l t := by
      intro s R b l t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have same : view b t = view false t := by
          funext u
          by_cases le : u ≤ t
          · have no : ¬ (h ≤ u ∧ u ≤ H) := by omega
            simp only [view,if_pos le,pay,if_neg no]
          · simp [view,le]
        change pick s R l t (move s R b l t) (menu l t (move s R b l t)) (view b t) =
          pick s R l t (move s R false l t) (menu l t (move s R false l t)) (view false t)
        rw [ih (by omega),same]

    have hm := legalPath
    have ho := fun s R l => (fits s R l).1
    have hpos := fun s R l => (fits s R l).2.1
    have flow := fun s R l => (fits s R l).2.2
    let hist := fun s ω t => Nat.rec (motive := fun _ => Record) []
      (fun n R => R ++ [(move s R (bit n ω), pay (bit n ω))]) t
    let arm := fun s t ω =>
      let r := move s (hist s ω t) false i h
      if hr : r < k then (⟨r, hr⟩ : Fin k) else ⟨0,by unfold k; omega⟩
    let plan := fun s ω => out s (hist s ω T) i h

    let Table := (Fin T → Ω → Fin k) × (Ω → Fin k → Bool)
    let code : Seed → Table := fun s =>
      ((fun t : Fin T => arm s t.val),
       (fun ω j => decide (∃ z, legal i z ∧ ε < gain (mean j) (plan s ω) (z h))))
    let Pr := ν.real
    let cell := fun f => {s | code s = f}
    let mass := fun f => Pr {s | code s = f}
    let fail := fun (f : Table) j =>
      ∑ ω, if f.2 ω j then ∏ t ∈ range T,
        (if ht : t < T then
           let p := mean j (f.1 ⟨t,ht⟩ ω).val
           if bit t ω then p else 1-p
         else 1) else 0
    -- Every selected coordinate is legal, so the index fallback is unreachable.
    have picked (s) (t : ℕ) (ω) : (arm s t ω).val = move s (hist s ω t) false i h := by
      have valid : move s (hist s ω t) false i h < k :=
        (history i h hhH _ (hm s _ false i)).1
      simp only [arm,dif_pos valid]
    have norm (s) (R) (t : ℕ) (ht : t ≤ H) :
        (∑ u ∈ range (a i t), out s R i t u) = 1 := by
      induction t with
      | zero => simp [root,ho]
      | succ t ih =>
        have map : ∀ v ∈ range (a i (t+1)), parent i t v ∈ range (a i t) := by
          intro v _
          have nv := (history i t (by omega) _ (ok i 0)).1
          simp only [parent,mem_range]
          split_ifs <;> omega
        rw [← sum_fiberwise_of_maps_to map (out s R i (t+1))]
        exact (sum_congr rfl fun u hu => flow s R i t ht u (mem_range.mp hu)).trans (ih (by omega))
    let ρ := fun s ω (j : Fin k) => plan s ω j.val
    have nonneg (s) (ω) (j : Fin k) : 0 ≤ ρ s ω j := hpos s _ i h hhH _ j.isLt
    have valid (s) (ω) : ∑ j, ρ s ω j = 1 := by
      change ∑ j : Fin k, plan s ω j.val = 1
      rw [Fin.sum_univ_eq_sum_range (plan s ω) k]
      exact norm s _ h hhH
    have gap (s) (ω) (j : Fin k) :
        (∃ z, legal i z ∧ ε < gain (mean j) (plan s ω) (z h)) ↔
          ε < d*amp*(1 - ρ s ω j) := by
      have pn : (∑ r ∈ range k, plan s ω r) = 1 := norm s _ h hhH
      have top (r : ℕ) : mean j r ≤ mean j j.val := by
        have hp : 0 < 4*ε/d := by positivity
        simp only [mean,if_true]
        split_ifs <;> linarith
      have score : d*mean j j.val - (∑ r ∈ range k, plan s ω r * (d*mean j r)) =
          d * amp * (1-ρ s ω j) := by
        by_cases hm : sparse = true
        · have e (r : ℕ) : plan s ω r * (d*mean j r) =
              if r = j.val then plan s ω r * (d * (if randomHit then 3/4 else 1)) else 0 := by
            by_cases h : r = j.val <;> simp [h,mean,hm]
          simp_rw [e]
          rw [sum_ite_eq',if_pos (mem_range.mpr j.isLt)]
          simp only [mean,amp,hm,if_true,ρ]
          ring
        · have he' := heSmall (by simpa using hm)
          obtain ⟨_,score⟩ := payoffs i h hhH j.val j.isLt _ pn d ε hd he he'
          simpa only [mean,amp,if_neg hm,if_true,mul_div_cancel₀ _ hd.ne',ρ,k] using score
      have num : ((Icc h H).card : ℝ) = d := by
        rw [Nat.card_Icc,show H+1-h=H-h+1 by omega]
      have val (r : ℕ) : gain (mean j) (plan s ω) r =
          d*mean j r - (∑ b ∈ range k, plan s ω b * (d*mean j b)) := by
        by_cases hi : i = 0
        · simp only [gain,U,hi,if_true,sum_const,nsmul_eq_mul,num]
        · simp only [gain,U,hi,if_false,sum_const,nsmul_eq_mul,num]
          simp only [mul_sub,mul_one]
          rw [sum_sub_distrib,← sum_mul,pn]
          ring
      rw [← score]
      constructor
      · rintro ⟨p,_,gt⟩
        rw [val] at gt
        exact gt.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left (top (p h)) hd.le) le_rfl)
      · intro gt
        exact ⟨tape i j.val,ok i _,by rwa [val,reach i h hhH _ j.isLt]⟩
    -- Either player may be active. A pair of deviations reduces to one path.
    have pair (s) (ω) (j : Fin k) :
        (∃ u v, legal 0 u ∧ legal 1 v ∧
          ε < gain (mean j) (plan s ω) (if i = 0 then u h else v h)) ↔
          (code s).2 ω j = true := by
      change _ ↔ decide (∃ z, legal i z ∧ ε < gain (mean j) (plan s ω) (z h)) = true
      rw [decide_eq_true_eq]
      by_cases hi : i = 0
      · simp only [if_pos hi]
        constructor
        · rintro ⟨u,v,lu,_,gt⟩
          exact ⟨u,hi.symm ▸ lu,gt⟩
        · rintro ⟨z,lz,gt⟩
          exact ⟨z,tape 1 0,hi ▸ lz,ok 1 0,gt⟩
      · have hi' : i = 1 := by omega
        simp only [if_neg hi]
        constructor
        · rintro ⟨u,v,_,lv,gt⟩
          exact ⟨v,hi'.symm ▸ lv,gt⟩
        · rintro ⟨z,lz,gt⟩
          exact ⟨tape 0 0,z,ok 0 0,hi' ▸ lz,gt⟩
    -- The uncountable seed space is partitioned only after fixing the rule.
    have measurableCode : Measurable code := by
      unfold code
      apply Measurable.prodMk
      · exact measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun ω => marm t.val ω
      · refine measurable_pi_lambda _ fun ω => measurable_pi_lambda _ fun j => ?_
        apply measurable_to_bool
        have eq : {s | decide (∃ z, legal i z ∧ ε < gain (mean j) (plan s ω) (z h)) = true} =
            {s | ε < d*amp*(1 - ρ s ω j)} := by
          ext s
          simp only [Set.mem_ofPred_eq,decide_eq_true_eq,gap]
        change MeasurableSet {s | decide (∃ z, legal i z ∧
          ε < gain (mean j) (plan s ω) (z h)) = true}
        rw [eq]
        have mr : Measurable (fun s => ρ s ω j) := mplan ω j.val
        exact measurableSet_lt measurable_const (measurable_const.mul (measurable_const.sub mr))
    have mc (f : Table) : MeasurableSet (cell f) :=
      measurableCode (measurableSet_singleton f)
    have empty : Pr ∅ = 0 := measureReal_empty
    have hposmass (f) : 0 ≤ mass f := measureReal_nonneg
    have total : ∑ f, mass f = 1 := by
      have disj : Pairwise (fun f g => Disjoint (cell f) (cell g)) := by
        intro f g hfg
        exact Set.disjoint_left.mpr fun _ hf hg => hfg (Eq.trans (Eq.symm hf) hg)
      have covered : (⋃ f, cell f) = Set.univ := by
        ext s
        exact iff_of_true (Set.mem_iUnion.mpr ⟨code s,rfl⟩) (Set.mem_univ _)
      change ∑ f, ν.real (cell f) = 1
      rw [← measureReal_iUnion_fintype (μ := ν) (f := cell) disj mc,covered,probReal_univ]
    have acc (j : Fin k) : (∑ f, mass f * fail f j) ≤ δ := by
      obtain ⟨μ,pμ,marginal,step,hacc⟩ := success (mean j) (inside j)
      have good : μ.real {x : Seed × Ω | ∃ u v, legal 0 u ∧ legal 1 v ∧
          ε < gain (mean j) (plan x.1 x.2) (if i = 0 then u h else v h)} ≤ δ := by
        refine le_trans (measureReal_mono ?_) hacc
        rintro ⟨s,ω⟩ ⟨u,v,hu,hv,fail⟩
        let R := hist s ω T
        have cutval := cut H h hh hhH row (fun j => root (index j)) (fun j => mono (index j)) side (mean j)
        have criterion := (cutval.2.2 (out s R 0) (fits s R 0) (out s R 1) (fits s R 1)).2 ε
        change ε < nash (mean j) (out s R 0) (out s R 1)
        have fl : ε < gain (mean j) (out s R i h) (if i = 0 then u h else v h) := fail
        fin_cases i
        · apply criterion.mpr
          exact ⟨u h,(history 0 h hhH u hu).1,fl⟩
        · apply criterion.mpr
          exact ⟨v h,(history 1 h hhH v hv).1,fl⟩
      let prob := fun (f : Table) (ω : Ω) (t : ℕ) =>
        if ht : t < T then
          let p := mean j (f.1 ⟨t,ht⟩ ω).val
          if bit t ω then p else 1-p
        else 1
      have remembered (s) (ω v : Ω) (n : ℕ) (hv : v ∈ cyl n ω) :
          hist s v n = hist s ω n := by
        induction n with
        | zero => rfl
        | succ t ih =>
          have prior : v ∈ cyl t ω := fun q hq => hv q (by omega)
          change hist s v t ++ [(move s (hist s v t) (bit t v),pay (bit t v))] =
            hist s ω t ++ [(move s (hist s ω t) (bit t ω),pay (bit t ω))]
          rw [ih prior,hv t (by omega)]
      -- This induction uses unnormalised cylinder masses, including zero cells.
      have cylinder (f : Table) (ω : Ω) (n : ℕ) (hn : n ≤ T) :
          μ.real (cell f ×ˢ cyl n ω) = mass f * ∏ t ∈ range n, prob f ω t := by
        induction n with
        | zero =>
          have e : cyl 0 ω = Set.univ := by ext v; simp [cyl]
          rw [e,marginal _ (mc f),prod_range_zero,mul_one]
        | succ t ih =>
          have ht : t < T := hn
          have select (s) (hs : s ∈ cell f) (v) (hv : v ∈ cyl t ω) :
              move s (hist s v t) (bit t v) i h = (f.1 ⟨t,ht⟩ ω).val := by
            rw [agree _ _ _ _ _ le_rfl,remembered s ω v t hv,← picked]
            change code s = f at hs
            rw [← hs]
          rw [step t ht ω (cell f) (mc f) _ select,ih ht.le,
            prod_range_succ,← mul_assoc]
          simp only [prob,bit,dif_pos ht]
      have atom (f : Table) (ω : Ω) : μ.real (cell f ×ˢ {ω}) =
          mass f * ∏ t ∈ range T, prob f ω t := by
        have e : cyl T ω = {ω} := by
          ext v
          constructor
          · intro hv
            apply Set.mem_singleton_iff.mpr
            funext r
            simpa [bit,r.isLt] using hv r.val r.isLt
          · rintro (rfl : v = ω)
            exact fun _ _ => rfl
        rw [← e,cylinder _ _ T le_rfl]
      -- Partition the actual failure event into disjoint seed/transcript atoms.
      let piece := fun y : Table × Ω => if y.1.2 y.2 j then
        cell y.1 ×ˢ ({y.2} : Set Ω) else (∅ : Set (Seed × Ω))
      have member (s : Seed) (ω : Ω) (y : Table × Ω) :
          (s,ω) ∈ piece y ↔ code s = y.1 ∧ ω = y.2 ∧ y.1.2 y.2 j = true := by
        by_cases b : y.1.2 y.2 j = true <;> simp [piece,b,cell]
      have mp (y : Table × Ω) : MeasurableSet (piece y) := by
        unfold piece
        split
        · exact (mc _).prod (measurableSet_singleton _)
        · exact MeasurableSet.empty
      have dp : Pairwise (fun y z => Disjoint (piece y) (piece z)) := by
        intro y z h
        apply Set.disjoint_left.mpr
        rintro ⟨s,ω⟩ hy hz
        obtain ⟨a,b,_⟩ := (member s ω y).mp hy
        obtain ⟨c,d',_⟩ := (member s ω z).mp hz
        exact h (Prod.ext (a.symm.trans c) (b.symm.trans d'))
      have event : {x : Seed × Ω | ∃ u v, legal 0 u ∧ legal 1 v ∧
          ε < gain (mean j) (plan x.1 x.2) (if i = 0 then u h else v h)} = ⋃ y, piece y := by
        ext ⟨s,ω⟩
        simp only [Set.mem_ofPred_eq,pair,Set.mem_iUnion,member]
        constructor
        · intro hy
          exact ⟨(code s,ω),rfl,rfl,hy⟩
        · rintro ⟨y,hy,hω,flag⟩
          rwa [hy,hω]
      change μ.real {x : Seed × Ω | ∃ u v, legal 0 u ∧ legal 1 v ∧
          ε < gain (mean j) (plan x.1 x.2) (if i = 0 then u h else v h)} ≤ δ at good
      refine le_trans (le_of_eq ?_) good
      rw [event,measureReal_iUnion_fintype (μ := μ) (f := piece) dp mp,
        Fintype.sum_prod_type (fun y : Table × Ω => μ.real (piece y))]
      apply sum_congr rfl
      intro f _
      unfold fail
      rw [mul_sum]
      apply sum_congr rfl
      intro ω _
      by_cases flag : f.2 ω j = true
      · simp only [piece,if_pos flag]
        exact (atom f ω).symm
      · simp only [piece,if_neg flag,mul_zero,measureReal_empty]
    -- All-zero observations give a lower bound for the deterministic
    -- experiment. No measurability of a new, counterfactual law is needed.
    by_cases hm : sparse = true
    · let z : Ω := fun _ => false
      let m := k / 2
      let tried (s : Seed) := (range T).image (fun t => arm s t z)
      let heavy (s : Seed) := univ.filter (fun j => 1 / ((m:ℝ)+1) < ρ s z j)
      have large (s : Seed) : (heavy s).card ≤ m := by
        by_contra! h
        have ne := card_pos.mp (Nat.zero_lt_of_lt h)
        have one : 1 ≤ ∑ _j ∈ heavy s, 1 / ((m:ℝ)+1) := by
          rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
          apply (one_le_div (by positivity : 0 < (m:ℝ)+1)).mpr
          exact_mod_cast (show m+1 ≤ (heavy s).card from h)
        have lt : (∑ _j ∈ heavy s, 1 / ((m:ℝ)+1)) < ∑ j ∈ heavy s, ρ s z j :=
          sum_lt_sum_of_nonempty ne (fun j hj => (mem_filter.mp hj).2)
        have le : ∑ j ∈ heavy s, ρ s z j ≤ 1 :=
          (sum_le_univ_sum_of_nonneg (nonneg s z)).trans_eq (valid s z)
        exact (one.trans_lt lt).not_ge le
      have posTerm (f : Table) (j : Fin k) (ω : Ω) :
          0 ≤ if f.2 ω j then ∏ t ∈ range T, (if ht : t < T then
            let p := mean j (f.1 ⟨t,ht⟩ ω).val
            if bit t ω then p else 1-p
          else 1) else 0 := by
        split
        · apply prod_nonneg
          intro t ht
          rw [dif_pos (mem_range.mp ht)]
          dsimp only
          split
          · exact (validMean _ _).1
          · exact sub_nonneg.mpr (validMean _ _).2
        · exact le_rfl
      -- The third experiment rewards a hit with probability 3/4. The
      -- all-zero transcript now contributes exactly 4^(-pulls) whenever
      -- the returned mass on the distinguished arm is too small.
      by_cases hrandomHit : randomHit = true
      · have hb := href hrandomHit
        let seed : Table → Seed := fun f =>
          if hp : (cell f).Nonempty then hp.choose
          else Classical.choice (nonempty_of_isProbabilityMeasure ν)
        let pulls (f : Table) (j : Fin k) :=
          ((range T).filter fun t => arm (seed f) t z = j).card
        let recMass (f : Table) (j : Fin k) := ρ (seed f) z j
        let cost (f : Table) (j : Fin k) := fail (code (seed f)) j
        have hsum (f : Table) : ∑ j, pulls f j ≤ T := by
          unfold pulls
          rw [sum_card_fiberwise_eq_card_filter (range T) univ (fun t => arm (seed f) t z)]
          simp
        have hacc (j : Fin k) : ∑ f, mass f * cost f j ≤ δ := by
          refine le_trans (le_of_eq ?_) (acc j)
          refine sum_congr rfl fun f _ => ?_
          by_cases h : (cell f).Nonempty
          · have eq : code (seed f) = f := by
              unfold seed
              rw [dif_pos h]
              exact h.choose_spec
            unfold cost
            rw [eq]
          · have zero : mass f = 0 := by
              change Pr (cell f) = 0
              rw [Set.not_nonempty_iff_eq_empty.mp h,empty]
            simp [zero]
        have hzero (f : Table) (j : Fin k)
            (lose : ε < (3/4:ℝ)*d*(1-recMass f j)) :
            (1/(4:ℝ))^(pulls f j) ≤ cost f j := by
          have bad : (code (seed f)).2 z j = true := by
            apply decide_eq_true
            apply (gap (seed f) z j).mpr
            rw [show amp = 3/4 by simp [amp,hm,hrandomHit],mul_comm d]
            exact lose
          unfold cost fail
          refine le_trans ?_ (single_le_sum (f := _)
            (fun ω _ => posTerm (code (seed f)) j ω) (mem_univ z))
          rw [if_pos bad]
          change (1/(4:ℝ))^((range T).filter fun t => arm (seed f) t z = j).card ≤ _
          rw [← prod_const, prod_filter]
          refine le_of_eq (prod_congr rfl ?_)
          intro t ht
          rw [dif_pos (mem_range.mp ht)]
          have hz : bit t z = false := by simp [bit,z]
          change _ = if bit t z then mean j (arm (seed f) t z).val
            else 1 - mean j (arm (seed f) t z).val
          by_cases e : arm (seed f) t z = j
          · norm_num [hz,mean,hm,hrandomHit,e]
          · have ne : (arm (seed f) t z).val ≠ j.val := fun h => e (Fin.ext h)
            norm_num [hz,mean,hm,hrandomHit,e,ne]
        have hD : D ≤ 2*k*(H-h+1)^2 := by rw [show k = K from ha,hdval]; exact bound
        have hs := confidence mass hposmass total k (H-h+1) D T hk (by omega)
          hD ε δ (heLarge hm).1 hb hδ hδ' pulls recMass cost hsum
          (fun f => nonneg (seed f) z) (fun f => valid (seed f) z)
          (fun f j => sum_nonneg fun ω _ => posTerm _ _ ω) hzero hacc
        unfold target
        rw [if_pos hrandomHit]
        exact hs.2
      have he' := (heLarge hm).2 (by simpa using hrandomHit)
      have miss (s : Seed) (j : Fin k) (hj : j ∉ tried s ∪ heavy s) :
          1 ≤ fail (code s) j := by
        have htest (t : ℕ) (ht : t < T) : (arm s t z).val ≠ j.val := by
          intro eq
          exact hj (mem_union_left _ (mem_image.mpr ⟨t,mem_range.mpr ht,Fin.ext eq⟩))
        have small : ρ s z j ≤ 1 / ((m:ℝ)+1) := by
          by_contra! high
          exact hj (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,high⟩))
        have bad : (code s).2 z j = true := by
          apply decide_eq_true
          apply (gap s z j).mpr
          rw [show amp = 1 by simp [amp,hm,hrandomHit],mul_one]
          have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left small 1) hd.le
          rw [mul_comm] at he'
          exact he'.trans_le hmul
        unfold fail
        refine le_trans ?_ (single_le_sum (f := _) (fun ω _ => posTerm (code s) j ω) (mem_univ z))
        rw [if_pos bad]
        have one : ∀ t ∈ range T, (if ht : t < T then
            let p := mean j ((code s).1 ⟨t,ht⟩ z).val
            if bit t z then p else 1-p
          else 1) = 1 := by
          intro t ht
          have lt := mem_range.mp ht
          rw [dif_pos lt]
          change (if bit t z then mean j (arm s t z).val else 1 - mean j (arm s t z).val) = 1
          have hz : bit t z = false := by simp [bit,z]
          simp [hz,mean,hm,htest t lt]
        rw [prod_eq_one one]
      have per (s : Seed) : (k : ℝ) - T - m ≤ ∑ j, fail (code s) j := by
        let hit := tried s ∪ heavy s
        have ht : (tried s).card ≤ T := card_image_le.trans_eq (card_range T)
        have count : hit.card ≤ T + m := (card_union_le _ _).trans (Nat.add_le_add ht (large s))
        have le : (k : ℝ) ≤ (hit.card:ℝ) + ∑ j, fail (code s) j := by
          calc
            _ = ∑ _ : Fin k, (1:ℝ) := by simp
            _ ≤ ∑ j, ((if j ∈ hit then (1:ℝ) else 0) + fail (code s) j) := by
              refine sum_le_sum fun j _ => ?_
              by_cases hj : j ∈ hit
              · rw [if_pos hj]
                exact le_add_of_nonneg_right (sum_nonneg fun ω _ => posTerm (code s) j ω)
              · rw [if_neg hj,zero_add]
                exact miss s j hj
            _ = _ := by rw [sum_add_distrib,sum_boole]; simp
        have cast : (hit.card : ℝ) ≤ (T : ℝ) + m := by exact_mod_cast count
        linarith only [le,cast]
      have aggregate : (k : ℝ) - T - m ≤ k*δ := by
        calc
          _ = ∑ f, mass f * ((k:ℝ) - T - m) := by rw [← sum_mul,total,one_mul]
          _ ≤ ∑ f, mass f * (∑ j, fail f j) := by
            refine sum_le_sum fun f _ => ?_
            by_cases h : (cell f).Nonempty
            · obtain ⟨s,hs⟩ := h
              apply mul_le_mul_of_nonneg_left _ (hposmass f)
              change code s = f at hs
              rw [← hs]
              exact per s
            · have zero : mass f = 0 := by
                change Pr (cell f) = 0
                rw [Set.not_nonempty_iff_eq_empty.mp h,empty]
              simp [zero]
          _ ≤ _ := by
            simp only [mul_sum]
            rw [sum_comm]
            exact (sum_le_sum (s := univ) (fun j _ => acc j)).trans
              (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
      have mm : 2*(m:ℝ) ≤ k := by exact_mod_cast Nat.mul_div_le k 2
      unfold target
      rw [if_neg hrandomHit,if_pos hm]
      linarith only [aggregate,mm,mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg k)]

    have he' := heSmall (by simpa using hm)
    have hrandomHit : ¬ randomHit = true := mt submode hm
    have hAmp : amp = 4*ε/d := if_neg hm
    have hTarget : target = ((k:ℝ)-1)*d^2 / (128*ε^2) * log (1/δ) := by
      unfold target
      rw [if_neg hrandomHit,if_neg hm]
    rw [hTarget]
    let w := fun (_ : Ω) => 1 / (2:ℝ)^T
    have hw (ω) : 0 ≤ w ω := by unfold w; positivity
    have hnorm : ∑ ω, w ω = 1 := by
      simp only [w,sum_const,card_univ,nsmul_eq_mul,Ω,Fintype.card_fun,
        Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
    let toggle := fun (t : ℕ) (ω : Ω) (r : Fin T) => if r.val = t then !(ω r) else ω r
    have toggle2 (t : ℕ) : Function.Involutive (toggle t) := by
      intro ω
      funext r
      by_cases hr : r.val = t <;> simp [toggle,hr]
    let flip := fun t => Function.Involutive.toPerm (toggle t) (toggle2 t)
    have law (t : ℕ) (_ : t < T) (ω : Ω) : w (flip t ω) = w ω := rfl
    have coin (t : ℕ) (ht : t < T) (ω : Ω) : bit t (flip t ω) = !(bit t ω) := by
      change bit t (toggle t ω) = _
      simp [bit,toggle,ht]
    have past (t : ℕ) (ht : t < T) (r : ℕ) (hr : r < t) (ω : Ω) :
        bit r (flip t ω) = bit r ω := by
      change bit r (toggle t ω) = _
      simp [bit,toggle,hr.trans ht,hr.ne]
    have before (s) (t : ℕ) (ht : t < T) (r : ℕ) (hr : r ≤ t) (ω : Ω) :
        hist s (flip t ω) r = hist s ω r := by
      induction r with
      | zero => rfl
      | succ r ih =>
        change hist s (flip t ω) r ++ [(move s (hist s (flip t ω) r) (bit r (flip t ω)), pay (bit r (flip t ω)))] =
          hist s ω r ++ [(move s (hist s ω r) (bit r ω), pay (bit r ω))]
        rw [ih (by omega),past t ht r hr ω]
    have causal (s) (t : ℕ) (ht : t < T) (r : ℕ) (hr : r ≤ t) (ω : Ω) :
        arm s r (flip t ω) = arm s r ω := by
      apply Fin.ext
      rw [picked,picked,before s t ht r hr ω]
    let z := 8*ε/d
    have same : code = fun s =>
        ((fun t : Fin T => arm s t.val),
         (fun ω j => decide (ε < d*amp*(1-ρ s ω j)))) := by
      funext s
      apply Prod.ext
      · rfl
      · funext ω j
        exact decide_eq_decide.mpr (gap s ω j)
    let risk := fun (f : (Fin T → Ω → Fin k) × (Ω → Fin k → Bool)) (j : Fin k) =>
      ∑ ω, if f.2 ω j then w ω * ∏ t ∈ range T,
         (if ht : t < T then
            if f.1 ⟨t,ht⟩ ω = j then (if bit t ω then 1+z else 1-z) else 1
          else 1) else 0
    have equal : fail = risk := by
      funext f j
      apply sum_congr rfl
      intro ω _
      split
      · have wf : w ω = ∏ _t ∈ range T, (1/2:ℝ) := by
          simp only [w,prod_const,card_range,div_pow,one_pow]
        rw [wf, ← prod_mul_distrib]
        apply prod_congr rfl
        intro t ht
        rw [dif_pos (mem_range.mp ht),dif_pos (mem_range.mp ht)]
        unfold mean z
        simp only [if_neg hm]
        simp only [Fin.val_inj]
        split_ifs <;> ring
      · rfl
    rw [equal] at acc
    unfold mass at hposmass total acc
    rw [same,hAmp] at hposmass total acc
    exact test k T hk ε d δ he hd he' hδ hδ' w hw hnorm arm bit flip law coin past causal
      ρ nonneg valid Pr empty hposmass total acc
  have bridge : lower ≤ target := by
    by_cases hrandomHit : randomHit = true
    · simp [lower,target,hrandomHit]
    by_cases hm : sparse = true
    · have he' := (heLarge hm).1
      unfold lower target
      rw [if_neg hrandomHit,if_neg hrandomHit,if_pos hm,if_pos hm]
      have d2 : d^2 ≤ 256 * ε^2 := by
        nlinarith only [pow_le_pow_left₀ hd.le (show d ≤ 16 * ε by linarith only [he']) 2]
      have dd' : (D:ℝ) ≤ 2 * (k:ℝ) * d^2 := by
        unfold k d
        rw [ha,hdval]
        exact_mod_cast bound
      apply (div_le_iff₀ (by positivity : 0 < 4096 * ε^2)).mpr
      linarith only [dd',mul_le_mul_of_nonneg_left d2 (Nat.cast_nonneg k)]

    have ht : 1 ≤ 1/(4*δ) := (one_le_div (by positivity : 0 < 4*δ)).mpr (by linarith)
    have hlog := Real.log_le_log (x := 1/(4*δ)) (by positivity)
      (show 1/(4*δ) ≤ 1/δ from one_div_le_one_div_of_le hδ (by linarith))
    unfold lower target k d
    rw [if_neg hrandomHit,if_neg hrandomHit,if_neg hm,if_neg hm,ha,hdval]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ ((K:ℝ)-1)*(d₀:ℝ)^2 / (128*ε^2) by
        have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
        have : 0 ≤ (K:ℝ) - 1 := by linarith
        positivity))
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg ht)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hd' : (D : ℝ) ≤ 2*(K:ℝ)*(d₀:ℝ)^2 := by exact_mod_cast bound
    have hk' : (2:ℝ) ≤ K := by exact_mod_cast hK
    nlinarith only [mul_le_mul_of_nonneg_right hd' (sq_nonneg ε),
      mul_le_mul_of_nonneg_right hk' (show 0 ≤ (d₀:ℝ)^2 * ε^2 by positivity)]
  refine ⟨size,ok,reach,history,widths,expected,validMean,?_,bridge,fun T f => ⟨standalone T f,bridge.trans (standalone T f)⟩,?_⟩
  · intro l z hz t ht v
    have eq (j : ℕ) (hj : j ≤ t) : z j = parent l j (z t) := by
      have hh := (history l t ht z hz).2.1
      exact congrFun hh (⟨j,by omega⟩ : Fin (t+1))
    unfold visible
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [← eq j hj'.le,← eq (j+1) hj']
  · intro S hS restriction
    exact bridge.trans (standalone _ (restriction _ (Nat.sInf_mem hS)))

end AdaptiveFTRL.Foundations.TotalLinkFull
