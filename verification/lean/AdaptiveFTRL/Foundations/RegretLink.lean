import Mathlib

namespace AdaptiveFTRL.Foundations.RegretLink
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 9800
open Finset Real MeasureTheory
open scoped Classical

/- Corollary 17 for private behavioral learners at every positive episode
   budget. Each rule receives its own record of displayed menus, chosen
   actions and rewards. The current strategy specifies probabilities on
   each menu. A seed-dependent sampler may depend on the displayed
   vector and all available private information. The proof needs only
   legality of the sampler. This includes sampling from the specified
   probabilities with fresh private randomness encoded in the seed.

   Regret is the supremum over fixed feasible deviations against the
   actual sequence of opposing plans. Each deviation is evaluated at
   both players' leaves, integrating the reward over the two outcomes.
   The proof identifies this regret with the maximum of the cumulative
   prefix gains and with T times the gap of the averaged plans. It also checks the recovery of the private transcript,
   derives the flow and nonanticipation constraints, and obtains a fixed
   alternative on which the strict regret tail exceeds the confidence
   level. Both ordinary and pooled counts are exact. -/
theorem result (H T : ℕ) (hT : 0 < T)
    (a : Fin 2 → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
    (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (i : Fin 2) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/8) :
    let eligible := (Icc 1 H).filter (fun h => 2 ≤ a i h)
    let score := fun h => (1/32:ℝ) * ((H-h+1 : ℕ):ℝ) *
      min (T:ℝ) (√(((a i h:ℝ)-1)*T*log (1/δ)))
    eligible.Nonempty →
    ∃ h : ℕ, ∃ hk : 2 ≤ a i h, h ∈ eligible ∧ (∀ r ∈ eligible, score r ≤ score h) ∧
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
    let ε := d/32 * min 1 (√(((k:ℝ)-1)*log (1/δ)/T))
    let mean := fun (j : Fin k) (r : ℕ) => if r = j.val then 1/2 + 4*ε/d else 1/2
    let U := fun (g : ℕ → ℝ) r => ∑ _s ∈ Icc h H, if i = 0 then g r else 1-g r
    let gain := fun j (p : ℕ → ℝ) r =>
      let avg := ∑ b ∈ range k, p b * U j b
      if i = 0 then U j r - avg else avg - U j r
    let pay := fun (b : Bool) (s : ℕ) =>
      if h ≤ s ∧ s ≤ H then (if i = 0 then b else !b) else false
    let reward := fun b => ∑ s ∈ Icc 1 H, if pay b s then (1:ℝ) else 0
    let Path := Fin 2 → ℕ → ℕ
    let Record := List (Path × (ℕ → Bool))
    let Q := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
      (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
      ∀ t < H, ∀ r < a l t, ∑ u ∈ menu l t r, x (t+1) u = x t r}

    let J := fun (g : ℕ → ℝ) (x y : ℕ → ℕ → ℝ) =>
      ∑ r ∈ range (a 0 H), ∑ s ∈ range (a 1 H),
        let w := g (parent i h (if i = 0 then r else s))
        x H r * y H s * (w * reward true + (1-w) * reward false)
    let avg := fun (X : Fin T → ℕ → ℕ → ℝ) (t r : ℕ) => (∑ j, X j t r) / (T:ℝ)
    let gap := fun g x y => sSup ((fun v => J g v y) '' Q 0) - sInf (J g x '' Q 1)
    let change := fun g x y z =>
      if i = 0 then J g z y - J g x y else J g x y - J g x z
    let regret := fun g (X Y : Fin T → ℕ → ℕ → ℝ) =>
      sSup ((fun z => ∑ t, change g (X t) (Y t) z) '' Q i)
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
      Seed → Fin 2 → List Trace → Trace → Finset ℕ → (ℕ → ℝ) → ℕ
    let response := fun (Seed : Type) =>
      Seed → Fin 2 → List Trace → List (Finset ℕ × ℕ) → Finset ℕ → ℕ → ℝ
    let restrict := fun (Seed : Type) (f : action Seed) (q : response Seed) =>
      fun (s : Seed) (R : Record) (l : Fin 2) (t r : ℕ) (m : Finset ℕ) (v : ℕ → Bool) =>
        f s l (past l R) (visible l t r v) m (q s l (past l R) (own l t r) m)
    let localProb := fun (Seed : Type) (q : response Seed) (s : Seed) (R : Record)
        (l : Fin 2) (t r : ℕ) => q s l (past l R) (own l t r) (menu l t r)
    let realize := fun (Seed : Type) (q : response Seed) (s : Seed) (R : Record) (l : Fin 2) =>
      Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 1)
        (fun t w j => w (parent l t j) * localProb Seed q s R l t (parent l t j) j)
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
    (∀ j r, mean j r ∈ Set.Icc (0:ℝ) (3/4)) ∧
    (∀ l z, legal l z → ∀ t ≤ H, ∀ v, visible l t (z t) v =
      (List.range t).map (fun j => (menu l j (z j), z (j+1),
        if l = 0 then v (j+1) else !(v (j+1))))) ∧
    (∀ (g : ℕ → ℝ) (X Y : Fin T → ℕ → ℕ → ℝ),
      (∀ t, X t ∈ Q 0) → (∀ t, Y t ∈ Q 1) →
      let prefixGain := fun r => ∑ t, gain g ((if i = 0 then X t else Y t) h) r
      IsGreatest ((fun z => ∑ t, change g (X t) (Y t) z) '' Q i) (regret g X Y) ∧
      IsGreatest (prefixGain '' (range k : Set ℕ)) (regret g X Y) ∧
      avg X ∈ Q 0 ∧ avg Y ∈ Q 1 ∧ regret g X Y = (T:ℝ) * gap g (avg X) (avg Y)) ∧
    let Ω := Fin T → Bool
    let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
    let cyl := fun (t : ℕ) (ω : Ω) => {v : Ω | ∀ q < t, bit q v = bit q ω}
    ∀ (Seed : Type) [sm : MeasurableSpace Seed] (ν : Measure Seed)
      (f : action Seed) (q : response Seed),
      let move := rollout Seed (restrict Seed f q)
      let out := realize Seed q
      IsProbabilityMeasure ν →
      (∀ s l D C (m : Finset ℕ) v, m.Nonempty → f s l D C m v ∈ m) →
      (∀ s l D C (m : Finset ℕ), m.Nonempty →
        (∀ j ∈ m, 0 ≤ q s l D C m j) ∧ (∑ j ∈ m, q s l D C m j) = 1) →
      let hist := fun s ω t => Nat.rec (motive := fun _ => Record) []
        (fun n R => R ++ [(move s R (bit n ω), pay (bit n ω))]) t
      let arm := fun s t ω =>
        let r := move s (hist s ω t) false i h
        if hr : r < k then (⟨r, hr⟩ : Fin k) else ⟨0,lt_of_lt_of_le (by decide : 0 < 2) hk⟩
      let played := fun s ω l (t : Fin T) => out s (hist s ω t.val) l
      (∀ t ω, Measurable (fun s => arm s t ω)) →
      (∀ (t : Fin T) ω r, Measurable (fun s => played s ω i t h r)) →
      ∀ μ : Fin k → Measure (Seed × Ω),
        (∀ j, IsProbabilityMeasure (μ j)) →
        (∀ j (A : Set Seed), MeasurableSet A → (μ j).real (A ×ˢ Set.univ) = ν.real A) →
        (∀ j t, t < T → ∀ (ω : Ω) (A : Set Seed), MeasurableSet A → ∀ r,
          (∀ s ∈ A, ∀ v ∈ cyl t ω, move s (hist s v t) (bit t v) i h = r) →
          (μ j).real (A ×ˢ cyl (t+1) ω) =
            (μ j).real (A ×ˢ cyl t ω) * (if bit t ω then mean j r else 1-mean j r)) →
        ∃ j, δ < (μ j).real {x : Seed × Ω |
          score h < regret (mean j) (played x.1 x.2 0) (played x.1 x.2 1)} := by
  have lower (H T : ℕ) (hT : 0 < T)
      (a : Fin 2 → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
      (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
      (i : Fin 2) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/8) :
      let eligible := (Icc 1 H).filter (fun h => 2 ≤ a i h)
      let score := fun h => (1/32:ℝ) * ((H-h+1 : ℕ):ℝ) *
        min (T:ℝ) (√(((a i h:ℝ)-1)*T*log (1/δ)))
      eligible.Nonempty →
      ∃ h : ℕ, ∃ hk : 2 ≤ a i h, h ∈ eligible ∧ (∀ r ∈ eligible, score r ≤ score h) ∧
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
      let ε := d/32 * min 1 (√(((k:ℝ)-1)*log (1/δ)/T))
      let mean := fun (j : Fin k) (r : ℕ) => if r = j.val then 1/2 + 4*ε/d else 1/2
      let U := fun (g : ℕ → ℝ) r => ∑ _s ∈ Icc h H, if i = 0 then g r else 1-g r
      let gain := fun j (p : ℕ → ℝ) r =>
        let avg := ∑ b ∈ range k, p b * U j b
        if i = 0 then U j r - avg else avg - U j r
      let pay := fun (b : Bool) (s : ℕ) =>
        if h ≤ s ∧ s ≤ H then (if i = 0 then b else !b) else false
      let reward := fun b => ∑ s ∈ Icc 1 H, if pay b s then (1:ℝ) else 0
      let Path := Fin 2 → ℕ → ℕ
      let Record := List (Path × (ℕ → Bool))
      let feasible := fun (G : Set (ℕ → ℝ)) =>
        let Ω := Fin T → Bool
        let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
        let cyl := fun (t : ℕ) (ω : Ω) => {v : Ω | ∀ q < t, bit q v = bit q ω}
        ∃ (Seed : Type) (_sm : MeasurableSpace Seed) (ν : Measure Seed)
          (move : Seed → Record → Bool → Path) (out : Seed → Record → Fin 2 → ℕ → ℕ → ℝ),
        IsProbabilityMeasure ν ∧
        (∀ s R b l, legal l (move s R b l)) ∧
        (∀ s R b l q, q ≤ h → move s R b l q = move s R false l q) ∧
        (∀ s R l, out s R l 0 0 = 1) ∧
        (∀ s R l t, t ≤ H → ∀ u < a l t, 0 ≤ out s R l t u) ∧
        (∀ s R l t, t < H → ∀ u < a l t,
            ∑ v ∈ menu l t u, out s R l (t+1) v = out s R l t u) ∧
        let hist := fun s ω t => Nat.rec (motive := fun _ => Record) []
          (fun n R => R ++ [(move s R (bit n ω), pay (bit n ω))]) t
        let arm := fun s t ω =>
          let r := move s (hist s ω t) false i h
          if hr : r < k then (⟨r, hr⟩ : Fin k) else ⟨0,lt_of_lt_of_le (by decide : 0 < 2) hk⟩
        let played := fun s ω (t : Fin T) => out s (hist s ω t.val) i h
        let plan := fun s ω b => (∑ t, played s ω t b) / (T:ℝ)
        (∀ t ω, Measurable (fun s => arm s t ω)) ∧
        (∀ ω r, Measurable (fun s => plan s ω r)) ∧
        ∀ g ∈ G, ∃ μ : Measure (Seed × Ω),
          IsProbabilityMeasure μ ∧
          (∀ A : Set Seed, MeasurableSet A → μ.real (A ×ˢ Set.univ) = ν.real A) ∧
          (∀ t < T, ∀ (ω : Ω) (A : Set Seed), MeasurableSet A → ∀ r,
            (∀ s ∈ A, ∀ v ∈ cyl t ω, move s (hist s v t) (bit t v) i h = r) →
            μ.real (A ×ˢ cyl (t+1) ω) =
              μ.real (A ×ˢ cyl t ω) * (if bit t ω then g r else 1-g r)) ∧
          μ.real {x : Seed × Ω | ∃ u v, legal 0 u ∧ legal 1 v ∧
            score h < ∑ t, gain g (played x.1 x.2 t) (if i = 0 then u h else v h)} ≤ δ
      let target := ((k:ℝ)-1)*d^2 / (128*ε^2) * log (1/δ)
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
      (∀ j r, mean j r ∈ Set.Icc (0:ℝ) (3/4)) ∧
      ¬feasible G := by
    intro eligible score ne
    obtain ⟨h,hin,top⟩ := Finset.exists_max_image eligible score ne
    have hk := (mem_filter.mp hin).2
    obtain ⟨hh,hhH⟩ := mem_Icc.mp (mem_filter.mp hin).1
    refine ⟨h,hk,hin,top,?_⟩
    intro parent menu legal tape last prefixOf k d ε mean U gain pay reward Path Record feasible target
    have hd : 0 < d := by unfold d; positivity
    let threshold := (1/32:ℝ)*d * min (T:ℝ) (√(((k:ℝ)-1)*T*log (1/δ)))
    have tpos : (0:ℝ) < T := by exact_mod_cast hT
    have kpos : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
    have lpos : 0 < log (1/δ) :=
      Real.log_pos ((lt_div_iff₀ hδ).mpr (by linarith))
    have aPos : 0 < ((k:ℝ)-1)*log (1/δ) := mul_pos (sub_pos.mpr kpos) lpos
    have he : 0 < ε := mul_pos (by positivity)
      (lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos aPos tpos)))
    have he' : ε ≤ d / 16 :=
      (mul_le_of_le_one_right (by positivity : 0 ≤ d/32) (min_le_left _ _)).trans (by linarith)
    have sat : threshold = (T:ℝ) * ε := by
      have root : √(((k:ℝ)-1)*T*log (1/δ)) = T * √(((k:ℝ)-1)*log (1/δ)/T) := by
        rw [show ((k:ℝ)-1)*T*log (1/δ) = (T:ℝ)^2*(((k:ℝ)-1)*log (1/δ)/T) by
             field_simp, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq tpos.le]
      unfold threshold ε
      rw [root]
      rw [show min (T:ℝ) ((T:ℝ)*√(((k:ℝ)-1)*log (1/δ)/T)) =
               T * min 1 (√(((k:ℝ)-1)*log (1/δ)/T)) by
          rw [mul_min_of_nonneg _ _ tpos.le,mul_one]]
      ring
    have force : 8*(T:ℝ)*(128*ε^2) ≤ ((k:ℝ)-1)*d^2 * log (1/δ) := by
      have u : ε ≤ d/32 * √(((k:ℝ)-1)*log (1/δ)/T) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have su := pow_le_pow_left₀ he.le u 2
      conv_rhs at su => rw [mul_pow,Real.sq_sqrt (div_pos aPos tpos).le]
      have a := mul_le_mul_of_nonneg_right su tpos.le
      conv_rhs at a => rw [mul_assoc, div_mul_cancel₀ _ tpos.ne']
      linarith only [a]
    have st : score h = T * ε := sat
    have tooSmall : (T:ℝ) < target := by
      unfold target
      rw [div_mul_eq_mul_div]
      apply (lt_div_iff₀ (by positivity : 0 < 128*ε^2)).mpr
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith only [tpos])
        (by positivity : 0 < 128*ε^2)) force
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
    intro G inside
    have standalone (ft : feasible G) : target ≤ (T:ℝ) := by
      let Ω := Fin T → Bool
      let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
      let cyl := fun (t : ℕ) (ω : Ω) => {v : Ω | ∀ q < t, bit q v = bit q ω}
      obtain ⟨Seed,sm,ν,move,out,pν,hm,agree,ho,hpos,flow,rem⟩ := ft
      let hist := fun s ω t => Nat.rec (motive := fun _ => Record) []
        (fun n R => R ++ [(move s R (bit n ω), pay (bit n ω))]) t
      let arm := fun s t ω =>
        let r := move s (hist s ω t) false i h
        if hr : r < k then (⟨r, hr⟩ : Fin k) else ⟨0,by unfold k; omega⟩
      let played := fun s ω (t : Fin T) => out s (hist s ω t.val) i h
      let plan := fun s ω b => (∑ t, played s ω t b) / (T:ℝ)
      obtain ⟨marm,mplan,success⟩ := rem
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
      have nonneg (s) (ω) (j : Fin k) : 0 ≤ ρ s ω j :=
        div_nonneg (sum_nonneg (fun _ _ => hpos s _ i h hhH _ j.isLt)) tpos.le
      have massPlan (s ω) : ∑ r ∈ range k, plan s ω r = 1 := by
        unfold plan
        rw [← sum_div,sum_comm]
        have one (t) : ∑ r ∈ range k, played s ω t r = 1 := norm s _ h hhH
        simp only [one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,div_self tpos.ne']
      have valid (s) (ω) : ∑ j, ρ s ω j = 1 := by
        change ∑ j : Fin k, plan s ω j.val = 1
        rw [Fin.sum_univ_eq_sum_range (plan s ω) k]
        exact massPlan s ω
      have avgGain (s ω g r) :
          (∑ t, gain g (played s ω t) r) = (T:ℝ) * gain g (plan s ω) r := by
        have lin : (∑ t, ∑ b ∈ range k, played s ω t b * U g b) =
            (T:ℝ) * ∑ b ∈ range k, plan s ω b * U g b := by
          rw [sum_comm,mul_sum]
          apply sum_congr rfl
          intro b _
          unfold plan
          rw [← sum_mul,← mul_assoc,mul_div_cancel₀ _ tpos.ne']
        by_cases hi : i = 0 <;>
          simp only [gain,hi,if_true,if_false,sum_sub_distrib,sum_const,card_univ,
            Fintype.card_fin,nsmul_eq_mul,lin,mul_sub]
      have gap (s) (ω) (j : Fin k) :
          (∃ z, legal i z ∧ ε < gain (mean j) (plan s ω) (z h)) ↔
            ε < d*(4*ε/d)*(1 - ρ s ω j) := by
        have pn : (∑ r ∈ range k, plan s ω r) = 1 := massPlan s ω
        obtain ⟨top,score⟩ := payoffs i h hhH j.val j.isLt _ pn d ε hd he he'
        change d*mean j j.val - (∑ r ∈ range k, plan s ω r * (d*mean j r)) =
          4*ε*(1-ρ s ω j) at score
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
        rw [mul_div_cancel₀ _ hd.ne',← score]
        constructor
        · rintro ⟨p,_,gt⟩
          rw [val] at gt
          exact gt.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left (top (p h)).2 hd.le) le_rfl)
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
              {s | ε < d*(4*ε/d)*(1 - ρ s ω j)} := by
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
        obtain ⟨μ,pμ,marginal,step,good⟩ := success (mean j) (inside j)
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
            score h < ∑ t, gain (mean j) (played x.1 x.2 t) (if i = 0 then u h else v h)} ≤ δ at good
        have eqset :
            {x : Seed × Ω | ∃ u v, legal 0 u ∧ legal 1 v ∧
               score h < ∑ t, gain (mean j) (played x.1 x.2 t) (if i = 0 then u h else v h)} =
            {x : Seed × Ω | ∃ u v, legal 0 u ∧ legal 1 v ∧
               ε < gain (mean j) (plan x.1 x.2) (if i = 0 then u h else v h)} := by
          ext x
          simp only [Set.mem_ofPred_eq,avgGain,st,mul_lt_mul_iff_right₀ tpos]
        rw [eqset] at good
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
           (fun ω j => decide (ε < d*(4*ε/d)*(1-ρ s ω j)))) := by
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
          simp only [Fin.val_inj]
          split_ifs <;> ring
        · rfl
      rw [equal] at acc
      unfold mass at hposmass total acc
      rw [same] at hposmass total acc
      exact test k T hk ε d δ he hd he' hδ hδ' w hw hnorm arm bit flip law coin past causal
        ρ nonneg valid Pr empty hposmass total acc
    refine ⟨size,ok,reach,history,widths,expected,?_,fun ft => tooSmall.not_ge (standalone ft)⟩
    intro j r
    have small : 4*ε/d ≤ 1/4 := (div_le_iff₀ hd).mpr (by linarith only [he'])
    have large : 0 < 4*ε/d := by positivity
    simp only [mean,Set.mem_Icc]
    split_ifs <;> constructor <;> linarith only [small,large]

  intro eligible score ne
  obtain ⟨h,hk,hin,top,atCut⟩ := lower H T hT a root mono i δ hδ hδ' ne
  obtain ⟨hh,hhH⟩ := mem_Icc.mp (mem_filter.mp hin).1
  refine ⟨h,hk,hin,top,?_⟩
  intro parent menu legal tape last prefixOf k d ε mean U gain pay reward Path Record
    Q J avg gap change regret view rule rollout Trace visible past own action response
    restrict localProb realize
  obtain ⟨size,ok,reach,history,widths,expected,means,obstruction⟩ :=
    atCut (Set.range mean) (fun j => ⟨j,rfl⟩)
  clear lower atCut
  refine ⟨size,ok,reach,history,widths,expected,means,?_,?_⟩
  · intro l z hz t ht v
    have eq (j : ℕ) (hj : j ≤ t) : z j = parent l j (z t) := by
      have hh := (history l t ht z hz).2.1
      exact congrFun hh (⟨j,by omega⟩ : Fin (t+1))
    unfold visible
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [← eq j hj'.le,← eq (j+1) hj']

  let purePlan := fun l j t r => if r = parent l t j then (1:ℝ) else 0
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
  have pure (l j) : purePlan l j ∈ Q l := by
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
  have project (l) (x) (hx : x ∈ Q l) (t s) (ts : t ≤ s) (hs : s ≤ H) (f : ℕ → ℝ) :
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
  have unit (l) (x) (hx : x ∈ Q l) (t) (ht : t ≤ H) :
      (∑ r ∈ range (a l t), x t r) = 1 := by
    simpa [root,hx.1] using project l x hx 0 t (Nat.zero_le _) ht (fun _ => 1)
  have linkReg (g : ℕ → ℝ) (X Y : Fin T → ℕ → ℕ → ℝ) (hx : ∀ t, X t ∈ Q 0)
      (hy : ∀ t, Y t ∈ Q 1) :
      let prefixGain := fun r => ∑ t, gain g ((if i = 0 then X t else Y t) h) r
      IsGreatest ((fun z => ∑ t, change g (X t) (Y t) z) '' Q i) (regret g X Y) ∧
      IsGreatest (prefixGain '' (range k : Set ℕ)) (regret g X Y) ∧
      avg X ∈ Q 0 ∧ avg Y ∈ Q 1 ∧ regret g X Y = (T:ℝ) * gap g (avg X) (avg Y) := by
    intro prefixGain
    let value := fun x : ℕ → ℕ → ℝ => ∑ r ∈ range k, x h r * U g r
    have reaches (x y) (xx : x ∈ Q 0) (yy : y ∈ Q 1) :
        J g x y = value (if i = 0 then x else y) := by
      unfold J
      have eq (r) : U g r = g r * reward true + (1 - g r) * reward false := expected g r
      simp only [← eq]
      by_cases hi : i = 0
      · simp only [if_pos hi]
        unfold value k
        rw [hi,← project 0 x xx h H hhH le_rfl (U g)]
        refine sum_congr rfl fun r _ => ?_
        simp only [← sum_mul,← mul_sum,unit 1 y yy H le_rfl,mul_one]
      · simp only [if_neg hi]
        have hi' : i = 1 := by omega
        unfold value k
        rw [sum_comm]
        rw [hi',← project 1 y yy h H hhH le_rfl (U g)]
        refine sum_congr rfl fun s _ => ?_
        simp only [← sum_mul,unit 0 x xx H le_rfl,one_mul]
    have per (z) (hz : z ∈ Q i) (t : Fin T) :
        change g (X t) (Y t) z =
          ∑ r ∈ range k, z h r * gain g ((if i = 0 then X t else Y t) h) r := by
      have norm (w : ℝ) : ∑ r ∈ range k, z h r * w = w := by
        rw [← sum_mul,unit i z hz h hhH,one_mul]
      unfold change gain
      by_cases hi : i = 0
      · have zh : z ∈ Q 0 := hi ▸ hz
        simp only [if_pos hi,reaches _ _ zh (hy t),reaches _ _ (hx t) (hy t),
          mul_sub,sum_sub_distrib,norm]
        rfl
      · have hi' : i = 1 := by omega
        have zh : z ∈ Q 1 := hi' ▸ hz
        simp only [if_neg hi,reaches _ _ (hx t) zh,reaches _ _ (hx t) (hy t),
          mul_sub,sum_sub_distrib,norm]
        rfl
    have all (z) (hz : z ∈ Q i) :
        (∑ t, change g (X t) (Y t) z) = ∑ r ∈ range k, z h r * prefixGain r := by
      simp_rw [per z hz]
      rw [sum_comm]
      unfold prefixGain
      simp_rw [mul_sum]
    obtain ⟨j,hj,best⟩ := Finset.exists_max_image (range k) prefixGain
      ⟨0,mem_range.mpr (lt_of_lt_of_le (by decide : 0 < 2) hk)⟩
    have opt : IsGreatest ((fun z => ∑ t, change g (X t) (Y t) z) '' Q i) (prefixGain j) := by
      constructor
      · refine ⟨purePlan i j,pure i j,?_⟩
        dsimp only
        rw [all _ (pure i j)]
        unfold purePlan
        rw [show parent i h j = j from if_pos (mem_range.mp hj)]
        simp [ite_mul,hj]
      · rintro _ ⟨z,hz,rfl⟩
        dsimp only
        rw [all z hz]
        exact (sum_le_sum (s := range k)
          (fun r hr => mul_le_mul_of_nonneg_left (best r hr) (hz.2.1 h hhH r (mem_range.mp hr)))).trans_eq
          (by rw [← sum_mul,unit i z hz h hhH,one_mul])
    have posT : 0 < (T : ℝ) := by exact_mod_cast hT
    have meanQ (l : Fin 2) (S : Fin T → ℕ → ℕ → ℝ) (hs : ∀ t, S t ∈ Q l) : avg S ∈ Q l := by
      refine ⟨?_,?_,?_⟩
      · simp only [avg, fun t => (hs t).1, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, div_self posT.ne']
      · intro t ht r hr
        exact div_nonneg (sum_nonneg fun j _ => (hs j).2.1 t ht r hr) posT.le
      · intro t ht r hr
        unfold avg
        rw [← sum_div,sum_comm]
        simp_rw [fun j => (hs j).2.2 t ht r hr]
    have ax := meanQ 0 X hx
    have ay := meanQ 1 Y hy
    have meanValue (S : Fin T → ℕ → ℕ → ℝ) :
        (∑ t, value (S t)) = (T:ℝ) * value (avg S) := by
      unfold value avg
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro r _
      rw [← sum_mul]
      field_simp
    have meanPay : (∑ t, J g (X t) (Y t)) = (T:ℝ) * J g (avg X) (avg Y) := by
      simp_rw [fun t => reaches _ _ (hx t) (hy t), reaches _ _ ax ay]
      by_cases hi : i = 0
      · simpa only [if_pos hi] using meanValue X
      · simpa only [if_neg hi] using meanValue Y
    have scale (z) (hz : z ∈ Q i) :
        (∑ t, change g (X t) (Y t) z) = (T:ℝ) * change g (avg X) (avg Y) z := by
      unfold change
      by_cases hi : i = 0
      · have zh : z ∈ Q 0 := hi ▸ hz
        simp only [if_pos hi,sum_sub_distrib,meanPay,mul_sub]
        simp only [fun t => reaches _ _ zh (hy t),reaches _ _ zh ay,if_pos hi,
          sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      · have hi' : i = 1 := by omega
        have zh : z ∈ Q 1 := hi' ▸ hz
        simp only [if_neg hi,sum_sub_distrib,meanPay,mul_sub]
        simp only [fun t => reaches _ _ (hx t) zh,reaches _ _ ax zh,if_neg hi,
          sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    obtain ⟨z,hz,hatt⟩ := opt.1
    change (∑ t, change g (X t) (Y t) z) = prefixGain j at hatt
    have bestZ (q) (hq : q ∈ Q i) :
        change g (avg X) (avg Y) q ≤ change g (avg X) (avg Y) z := by
      apply (mul_le_mul_iff_right₀ posT).mp
      rw [← scale q hq,← scale z hz,hatt]
      exact opt.2 ⟨q,hq,rfl⟩
    have both : gap g (avg X) (avg Y) = change g (avg X) (avg Y) z := by
      unfold gap change
      by_cases hi : i = 0
      · have zh : z ∈ Q 0 := hi ▸ hz
        have row : IsGreatest ((fun q => J g q (avg Y)) '' Q 0) (J g z (avg Y)) := by
          refine ⟨⟨z,zh,rfl⟩,?_⟩
          rintro _ ⟨q,hq,rfl⟩
          simpa only [change,if_pos hi,sub_le_sub_iff_right] using bestZ q (hi.symm ▸ hq)
        have col : IsLeast (J g (avg X) '' Q 1) (J g (avg X) (avg Y)) := by
          refine ⟨⟨avg Y,ay,rfl⟩,?_⟩
          rintro _ ⟨q,hq,rfl⟩
          simp only [reaches _ _ ax ay,reaches _ _ ax hq,if_pos hi,le_refl]
        rw [row.csSup_eq,col.csInf_eq,if_pos hi]
      · have hi' : i = 1 := by omega
        have zh : z ∈ Q 1 := hi' ▸ hz
        have row : IsGreatest ((fun q => J g q (avg Y)) '' Q 0) (J g (avg X) (avg Y)) := by
          refine ⟨⟨avg X,ax,rfl⟩,?_⟩
          rintro _ ⟨q,hq,rfl⟩
          simp only [reaches _ _ ax ay,reaches _ _ hq ay,if_neg hi,le_refl]
        have col : IsLeast (J g (avg X) '' Q 1) (J g (avg X) z) := by
          refine ⟨⟨z,zh,rfl⟩,?_⟩
          rintro _ ⟨q,hq,rfl⟩
          simpa only [change,if_neg hi,sub_le_sub_iff_left] using bestZ q (hi'.symm ▸ hq)
        rw [row.csSup_eq,col.csInf_eq,if_neg hi]
    unfold regret
    rw [opt.csSup_eq]
    refine ⟨opt,?_,ax,ay,?_⟩
    · refine ⟨⟨j,hj,rfl⟩,?_⟩
      rintro _ ⟨r,hr,rfl⟩
      exact best r hr
    · rw [both,← scale z hz,hatt]

  refine ⟨linkReg,?_⟩
  intro Ω bit cyl Seed sm ν f q move out prob hf hq hist arm played obs recmd μ pm marg step
  let pick := restrict Seed f q
  have ne (l t r) (ht : t < H) (hr : r < a l t) : (menu l t r).Nonempty := by
    refine ⟨r, mem_filter.mpr ⟨mem_range.mpr (hr.trans_le (mono l t ht)),?_⟩⟩
    exact if_pos hr
  have hpick (s R l t r v) (ht : t < H) (hr : r < a l t) :
      pick s R l t r (menu l t r) v ∈ menu l t r :=
    hf s l _ _ _ _ (ne l t r ht hr)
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
          ((hq s l (past l R) (own l t (parent l t j)) _ (ne l t _ ht hp)).1 j hm)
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
  by_contra no
  apply obstruction
  refine ⟨Seed,sm,ν,move,out,prob,legalPath,agree,(fun s R l => (fits s R l).1),
    (fun s R l => (fits s R l).2.1),(fun s R l => (fits s R l).2.2),obs,?_,?_⟩
  · intro ω r
    refine Measurable.div_const ?_ _
    exact Finset.measurable_fun_sum _ (fun t _ => recmd t ω r)
  · rintro g ⟨j,rfl⟩
    have claim := le_of_not_gt (fun e => no ⟨j,e⟩)
    have : IsProbabilityMeasure (μ j) := pm j
    refine ⟨μ j,pm j,marg j,step j,le_trans (measureReal_mono ?_) claim⟩
    rintro ⟨s,ω⟩ ⟨u,v,hu,hv,fail⟩
    let r := if i = 0 then u h else v h
    have hr : r < k := by
      unfold r k
      split
      · rename_i hi
        rw [hi]
        exact (history 0 h hhH u hu).1
      · rename_i hi
        rw [show i = 1 by omega]
        exact (history 1 h hhH v hv).1
    have hh := linkReg (mean j) (played s ω 0) (played s ω 1)
      (fun t => fits s (hist s ω t.val) 0) (fun t => fits s (hist s ω t.val) 1)
    have hbound := hh.2.1.2 ⟨r,mem_range.mpr hr,rfl⟩
    change score h < regret (mean j) (played s ω 0) (played s ω 1)
    refine lt_of_lt_of_le ?_ hbound
    have eq (t : Fin T) : (if i = 0 then played s ω 0 t else played s ω 1 t) =
        played s ω i t := by
      split
      · rename_i hi
        rw [hi]
      · rename_i hi
        rw [show i = 1 by omega]
    simp_rw [eq]
    exact fail

end AdaptiveFTRL.Foundations.RegretLink
