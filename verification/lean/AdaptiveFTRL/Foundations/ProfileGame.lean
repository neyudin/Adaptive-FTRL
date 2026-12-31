import Mathlib

namespace AdaptiveFTRL.Foundations.ProfileGame
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 9800
open Finset Real MeasureTheory
open scoped Classical

/- Profile lower bound for strategies generated one action at a time.
   The premise repeats the second statement of CausalLower.lean. A learner
   may use its seed and the entire previous joint record, plus the current
   player's earlier action prefix, menu and rewards seen so far. Neither
   the current bit nor any unseen future reward is an input to a decision.
   This proof derives prefix nonanticipation, computes the best responses
   from the terminal payoffs and transfers the lower bound to the probability
   that the actual Nash gap exceeds the prescribed accuracy. -/
theorem result (lower : ∀ (H : ℕ) (a : Fin 2 → ℕ → ℕ)
    (root : ∀ i, a i 0 = 1) (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (i : Fin 2) (h : ℕ) (hk : 2 ≤ a i h) (hh : 1 ≤ h) (hhH : h ≤ H),
    let Φ : ℕ := (a i h - 1)*(H-h+1)^2
    ∀ ε δ : ℝ, 0 < ε → ε ≤ ((H-h+1:ℕ):ℝ)/16 → 0 < δ → δ ≤ 1/8 →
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
    let feasible := fun (G : Set (ℕ → ℝ)) (T : ℕ) =>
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
        μ.real {x : Seed × Ω | ∃ u v, legal 0 u ∧ legal 1 v ∧
          ε < gain g (plan x.1 x.2) (if i = 0 then u h else v h)} ≤ δ
    let _target := ((k:ℝ)-1)*d^2 / (128*ε^2) * log (1/δ)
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
    (∀ T, feasible G T → (Φ:ℝ) / (128*ε^2) * log (1/δ) ≤ (T:ℝ)) ∧
    (∀ S : Set ℕ, S.Nonempty → (∀ T ∈ S, feasible G T) → (Φ:ℝ) / (128*ε^2) * log (1/δ) ≤ (sInf S : ℕ)))
    (H : ℕ) (a : Fin 2 → ℕ → ℕ)
    (root : ∀ i, a i 0 = 1) (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (i : Fin 2) (h : ℕ) (hk : 2 ≤ a i h) (hh : 1 ≤ h) (hhH : h ≤ H) :
    let Φ : ℕ := (a i h - 1)*(H-h+1)^2
    ∀ ε δ : ℝ, 0 < ε → ε ≤ ((H-h+1:ℕ):ℝ)/16 → 0 < δ → δ ≤ 1/8 →
    let parent := fun (i : Fin 2) (t j : ℕ) => if j < a i t then j else 0
    let menu := fun i t u => (range (a i (t+1))).filter fun j => parent i t j = u
    let _legal := fun i (z : ℕ → ℕ) => z 0 = 0 ∧ ∀ t < H, z (t+1) ∈ menu i t (z t)
    let k : ℕ := a i h
    let d : ℝ := ↑(H-h+1:ℕ)
    let mean := fun (j : Fin k) (r : ℕ) => if r = j.val then 1/2 + 4*ε/d else 1/2
    let U := fun (g : ℕ → ℝ) r => ∑ _s ∈ Icc h H, if i = 0 then g r else 1-g r
    let _gain := fun j (p : ℕ → ℝ) r =>
      let avg := ∑ b ∈ range k, p b * U j b
      if i = 0 then U j r - avg else avg - U j r
    let pay := fun (b : Bool) (s : ℕ) =>
      if h ≤ s ∧ s ≤ H then (if i = 0 then b else !b) else false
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
    let gap := fun g x y => sSup ((fun v => J g v y) '' Q 0) - sInf (J g x '' Q 1)
    let view := fun b (t : ℕ) (u : ℕ) => if u ≤ t then pay b u else false
    let rule := fun (Seed : Type) => Seed → Record → Fin 2 → ℕ → ℕ → Finset ℕ → (ℕ → Bool) → ℕ
    let rollout := fun (Seed : Type) (pick : rule Seed) (s : Seed) (R : Record) b l (t : ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun j r => pick s R l j r (menu l j r) (view b j)) t
    let feasible := fun (G : Set (ℕ → ℝ)) (T : ℕ) =>
      let Ω := Fin T → Bool
      let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
      let cyl := fun (t : ℕ) (ω : Ω) => {v : Ω | ∀ q < t, bit q v = bit q ω}
      ∃ (Seed : Type) (_sm : MeasurableSpace Seed) (ν : Measure Seed)
        (pick : rule Seed) (out : Seed → Record → Fin 2 → ℕ → ℕ → ℝ),
      let move := rollout Seed pick
      IsProbabilityMeasure ν ∧
      (∀ s R l t r v, t < H → r < a l t → pick s R l t r (menu l t r) v ∈ menu l t r) ∧
      (∀ s R l, out s R l ∈ Q l) ∧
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
        μ.real {x : Seed × Ω | ε < gap g (out x.1 (hist x.1 x.2 T) 0)
          (out x.1 (hist x.1 x.2 T) 1)} ≤ δ
    ∀ G : Set (ℕ → ℝ), (∀ j, mean j ∈ G) →
    (∀ T, feasible G T → (Φ:ℝ) / (128*ε^2) * log (1/δ) ≤ (T:ℝ)) ∧
    (∀ S : Set ℕ, S.Nonempty → (∀ T ∈ S, feasible G T) → (Φ:ℝ) / (128*ε^2) * log (1/δ) ≤ (sInf S : ℕ)) := by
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
    clear lower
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

  intro Φ ε δ he he' hδ hd parent menu legal k d mean U gain pay Path
    Record index row side Q mass J gap view rule rollout feasible G all
  obtain ⟨_,_,_,history,_,_,_,bound,_⟩ :=
    lower H a root mono i h hk hh hhH ε δ he he' hδ hd G all
  suffices each : ∀ T, feasible G T → (Φ:ℝ) / (128*ε^2) * log (1/δ) ≤ (T:ℝ) from
    ⟨each,fun S ne good => each _ (good _ (Nat.sInf_mem ne))⟩
  intro T ok
  apply bound
  let Ω := Fin T → Bool
  let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
  obtain ⟨Seed,sm,ν,pick,out,prob,hpick,fits,obs,recmd,success⟩ := ok
  let move := rollout Seed pick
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
  refine ⟨Seed,sm,ν,move,out,prob,legalPath,agree,(fun s R l => (fits s R l).1),
    (fun s R l => (fits s R l).2.1),(fun s R l => (fits s R l).2.2),obs,recmd,?_⟩
  let hist := fun s ω t => Nat.rec (motive := fun _ => Record) []
    (fun n R => R ++ [(move s R (bit n ω), pay (bit n ω))]) t
  intro g hg
  obtain ⟨μ,pμ,marg,step,claim⟩ := success g hg
  have : IsProbabilityMeasure μ := pμ
  refine ⟨μ,pμ,marg,step,le_trans (measureReal_mono ?_) claim⟩
  rintro ⟨s,ω⟩ ⟨u,v,hu,hv,fail⟩
  let R := hist s ω T
  have cutval := cut H h hh hhH row (fun j => root (index j)) (fun j => mono (index j)) side g
  have criterion := (cutval.2.2 (out s R 0) (fits s R 0) (out s R 1) (fits s R 1)).2 ε
  change ε < gap g (out s R 0) (out s R 1)
  have f : ε < gain g (out s R i h) (if i = 0 then u h else v h) := fail
  fin_cases i
  · apply criterion.mpr
    exact ⟨u h,(history 0 h hhH u hu).1,f⟩
  · apply criterion.mpr
    exact ⟨v h,(history 1 h hhH v hv).1,f⟩

end AdaptiveFTRL.Foundations.ProfileGame
