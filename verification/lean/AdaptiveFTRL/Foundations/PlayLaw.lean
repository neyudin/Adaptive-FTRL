import Mathlib

namespace AdaptiveFTRL.Foundations.PlayLaw
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 6800
open Finset
open scoped Classical

/- A finite simultaneous-move game with private information, as in Section 2.
   nodes t is the set of entire histories through t rewards. The initial
   information may be random. Every successor records its unique previous
   history (up), both actions and the chance outcome (with probability c).
   At a nonterminal node z the players only use their own observations
   obs i z. Each private information set has a nonempty finite menu, the
   fiber of own. The parent of an information set is the preceding own
   action, or none initially. This realizes perfect recall by iteration.
   Neither perfect information nor positive action probabilities are
   required. The players are indexed by false and true.

   The hypotheses are local. In particular only the initial distribution
   and the chance probabilities following each legal action pair are
   normalized. The proof constructs a unit-mass witness for every action,
   recovers the behavioral strategy (uniform at a zero parent), factors
   the law of play at all depths and proves its normalization. It derives
   the law of every prefix from the terminal distribution. For either
   player the reach and loss moment formulas and their bounds then
   follow for every feasible unilateral plan, including deviations. -/
theorem result {Z : Type} (H : ℕ) (nodes : ℕ → Finset Z) (up : Z → Z)
    (X E : Bool → Type) [∀ i, Fintype (E i)]
    (own : ∀ i, E i → X i) (obs : ∀ i, Z → X i) (act : ∀ i, Z → E i)
    (par : ∀ i, X i → Option (E i)) (dep : ∀ i, X i → ℕ)
    (hmenu : ∀ i x, ∃ e, own i e = x)
    (hdep : ∀ i x, dep i x < H)
    (hpar : ∀ i x e, par i x = some e → dep i (own i e) < dep i x)
    (hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
    (hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z))
    (hrec : ∀ t < H, ∀ z ∈ nodes t, ∀ i,
        par i (obs i z) = if t=0 then none else some (act i z))
    (c : Z → ℝ) (hc : ∀ z, 0 ≤ c z) (init : ∑ z ∈ nodes 0, c z = 1)
    (kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1)
    (loss : Bool → Z → ℝ) (hloss : ∀ i z, loss i z ∈ Set.Icc (0:ℝ) 1) :
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let m := fun i (u : E i → ℝ) x => (par i x).elim (1:ℝ) u
    let Q := fun i => {u : E i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = m i u x}
    let π := fun i (u : E i → ℝ) e =>
      if m i u (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ)
      else u e / m i u (own i e)
    let χ : ℕ → Z → ℝ := Nat.rec (motive := fun _ => Z → ℝ) c
      (fun _ prev z => prev (up z) * c z)
    let law := fun (q : ∀ i, E i → ℝ) =>
      Nat.rec (motive := fun _ => Z → ℝ) c (fun _ prev z =>
        prev (up z) * π false (q false) (act false z) * π true (q true) (act true z) * c z)
    let mass := fun i (u : E i → ℝ) (t : ℕ) z => if t=0 then 1 else u (act i z)
    (∀ i e, ∃ u ∈ Q i, u e = 1) ∧
    (∀ i u, u ∈ Q i → (∀ e, 0 ≤ π i u e ∧ u e = m i u (own i e) * π i u e) ∧
       (∀ x, (∑ e ∈ menu i x, π i u e) = 1)) ∧
    ∀ q : ∀ i, E i → ℝ, (∀ i, q i ∈ Q i) →
    (∀ t ≤ H, (∑ z ∈ nodes t, law q t z) = 1 ∧
       ∀ z ∈ nodes t, 0 ≤ law q t z ∧ law q t z =
         χ t z * mass false (q false) t z * mass true (q true) t z) ∧
    (∀ t ≤ H, ∀ z ∈ nodes t,
       (∑ ω ∈ nodes H with (up^[H-t]) ω = z, law q H ω) = law q t z) ∧
    (∀ t ≤ H, ∀ f : Z → ℝ,
       (∑ ω ∈ nodes H, law q H ω * f ((up^[H-t]) ω)) =
       ∑ z ∈ nodes t, law q t z * f z) ∧
    ∀ t < H, ∀ i,
      let r := fun z => χ (t+1) z * q (!i) (act (!i) z)
      let p := fun e => ∑ z ∈ nodes (t+1) with act i z = e, r z
      let ℓ := fun e => ∑ z ∈ nodes (t+1) with act i z = e, r z * loss i z
      (∀ e, 0 ≤ ℓ e ∧ ℓ e ≤ p e ∧ p e ≤ 1) ∧
      (∀ u ∈ Q i, (∑ z ∈ nodes (t+1), u (act i z) * r z) = 1 ∧
                   (∑ e, u e * p e) = 1 ∧
          ∀ z ∈ nodes (t+1), (∑ ω ∈ nodes H with (up^[H-(t+1)]) ω = z,
            law (Function.update q i u) H ω) = u (act i z) * r z) ∧
      (∀ e, (∑ z ∈ nodes (t+1) with act i z = e, law q (t+1) z) = q i e * p e ∧
            (∑ z ∈ nodes (t+1) with act i z = e, law q (t+1) z * loss i z) = q i e * ℓ e) ∧
      (∀ z ∈ nodes (t+1),
         (∑ ω ∈ nodes H with (up^[H-(t+1)]) ω = z, law q H ω) = q i (act i z) * r z) := by
  intro menu m Q π χ law mass
  have mem (i x e) : e ∈ menu i x ↔ own i e = x := by simp [menu]
  have size (i x) : 0 < ((menu i x).card:ℝ) := by
    obtain ⟨e,he⟩ := hmenu i x
    exact_mod_cast card_pos.mpr (show (menu i x).Nonempty from ⟨e,(mem i x e).mpr he⟩)
  have mpos (i) (u : E i → ℝ) (hu : ∀ e, 0 ≤ u e) (x) : 0 ≤ m i u x := by
    unfold m
    cases par i x with
    | none => exact zero_le_one
    | some e => exact hu e
  have compat (i) (u v : E i → ℝ) (x)
      (agree : ∀ a, dep i (own i a) < dep i x → u a = v a) : m i u x = m i v x := by
    unfold m
    cases hp : par i x with
    | none => rfl
    | some a => exact agree a (hpar i x a hp)
  have extend (i n) (hn : n ≤ H) (u : E i → ℝ) (hu : ∀ a, 0 ≤ u a)
      (flow : ∀ x, dep i x < n → (∑ a ∈ menu i x, u a) = m i u x) :
      ∃ v ∈ Q i, ∀ e, dep i (own i e) < n → v e = u e := by
    have grow (k : ℕ) (hk : n ≤ k) :
        ∃ v : E i → ℝ, (∀ a, 0 ≤ v a) ∧
          (∀ x, dep i x < k → (∑ a ∈ menu i x, v a) = m i v x) ∧
          (∀ e, dep i (own i e) < n → v e = u e) := by
      induction k, hk using Nat.le_induction with
      | base => exact ⟨u,hu,flow,fun _ _ => rfl⟩
      | succ k hk ih =>
        obtain ⟨v,hv,fv,eq⟩ := ih
        let w := fun a => if dep i (own i a) < k then v a
            else m i v (own i a) / (menu i (own i a)).card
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
              _ = ∑ _a ∈ menu i x, m i v x / (menu i x).card := by
                refine sum_congr rfl fun a ha => ?_
                simp only [w,(mem i x a).mp ha,if_neg h]
              _ = _ := by
                rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size i x).ne']
    obtain ⟨v,hv,fv,ev⟩ := grow H hn
    exact ⟨v, ⟨hv,fun x => fv x (hdep i x)⟩, ev⟩
  have witness (i) (e : E i) : ∃ u ∈ Q i, u e = 1 := by
    have aux (n : ℕ) : ∀ a : E i, dep i (own i a) = n → ∃ u ∈ Q i, u a = 1 := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro a ha
        let x := own i a
        have dx : dep i x = n := ha
        have prev : ∃ v ∈ Q i, m i v x = 1 := by
          unfold m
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
        have fw (y) (hy : dep i y < n+1) : ∑ b ∈ menu i y, w b = m i w y := by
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
  have realize (i) (u : E i → ℝ) (hu : u ∈ Q i) :
      (∀ e, 0 ≤ π i u e ∧ u e = m i u (own i e) * π i u e) ∧
      (∀ x, (∑ e ∈ menu i x, π i u e) = 1) := by
    constructor
    · intro a
      unfold π
      by_cases h : m i u (own i a) = 0
      · rw [if_pos h,h,zero_mul]
        have le := single_le_sum (f:=u) (fun b _ => hu.1 b) ((mem i (own i a) a).mpr rfl)
        rw [hu.2,h] at le
        exact ⟨one_div_nonneg.mpr (size i _).le,le_antisymm le (hu.1 a)⟩
      · rw [if_neg h,mul_div_cancel₀ _ h]
        exact ⟨div_nonneg (hu.1 a) (mpos i u hu.1 _),rfl⟩
    · intro x
      by_cases h : m i u x = 0
      · calc
          _ = ∑ _e ∈ menu i x, 1 / ((menu i x).card:ℝ) := by
            refine sum_congr rfl fun a ha => ?_
            simp [π,(mem i x a).mp ha,h]
          _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size i x).ne']
      · calc
          _ = ∑ e ∈ menu i x, u e / m i u x := by
            refine sum_congr rfl fun a ha => ?_
            simp [π,(mem i x a).mp ha,h]
          _ = _ := by rw [← sum_div,hu.2,div_self h]
  refine ⟨witness,realize,?_⟩
  have factor (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i)
      (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
      law q t z = χ t z * mass false (q false) t z * mass true (q true) t z := by
    induction t generalizing z with
    | zero =>
      change c z = c z * _ * _
      simp [mass]
    | succ t ih =>
      have hy := hprev t ht z hz
      have step (i) :
          q i (act i z) = mass i (q i) t (up z) * π i (q i) (act i z) := by
        have eq := ((realize i (q i) (hq i)).1 (act i z)).2
        rw [hlegal t ht z hz i] at eq
        have prev : m i (q i) (obs i (up z)) = mass i (q i) t (up z) := by
          unfold m mass
          rw [hrec t ht _ hy i]
          split <;> rfl
        rwa [prev] at eq
      change law q t (up z) * π false (q false) (act false z) *
        π true (q true) (act true z) * c z =
        χ t (up z) * c z * q false (act false z) * q true (act true z)
      rw [ih (by omega) _ hy, step false, step true]
      ring
  have one (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i)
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
    let f := fun p : E false × E true =>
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
  have pull (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i)
      (t : ℕ) (ht : t < H) (f : Z → ℝ) :
      ∑ z ∈ nodes (t+1), law q (t+1) z * f (up z) = ∑ y ∈ nodes t, law q t y * f y := by
    rw [← sum_fiberwise_of_maps_to (hprev t ht)]
    apply sum_congr rfl
    intro y hy
    rw [← one q hq t ht y hy, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [(mem_filter.mp hz).2]
  have norm (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i)
      (t : ℕ) (ht : t ≤ H) : ∑ z ∈ nodes t, law q t z = 1 := by
    induction t with
    | zero => exact init
    | succ t ih =>
      simpa only [mul_one] using (pull q hq t ht (fun _ => 1)).trans
        (by simpa only [mul_one] using ih (by omega))
  have prefixLaw (q : ∀ i, E i → ℝ) (hq : ∀ i, q i ∈ Q i) (t : ℕ) (ht : t ≤ H) (z) (hz : z ∈ nodes t) :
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
  have mapPrefix (t : ℕ) (ht : t ≤ H) (f : Z → ℝ) :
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
  have mn (i t z) : 0 ≤ mass i (q i) t z := by
    unfold mass
    split
    · exact zero_le_one
    · exact (hq i).1 _
  refine ⟨fun t ht => ⟨norm q hq t ht, fun z hz => ⟨?_,factor q hq t ht z hz⟩⟩,prefixLaw q hq,mapPrefix,?_⟩
  · rw [factor q hq t ht z hz]
    exact mul_nonneg (mul_nonneg (cn t z) (mn false _ _)) (mn true _ _)
  intro t ht i r p ℓ
  have rn (z : Z) : 0 ≤ r z := mul_nonneg (cn (t+1) z) ((hq (!i)).1 _)
  have cond (z : Z) (hz : z ∈ nodes (t+1)) :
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
  have feasible (u : E i → ℝ) (hu : u ∈ Q i) :
      ∀ j, (Function.update q i u) j ∈ Q j := by
    intro j
    by_cases ji : j = i
    · subst j
      simpa using hu
    · simpa [ji] using hq j
  have dev (u : E i → ℝ) (hu : u ∈ Q i) (z) (hz : z ∈ nodes (t+1)) :
      u (act i z) * r z = law (Function.update q i u) (t+1) z := by
    rw [factor _ (feasible u hu) (t+1) ht z hz]
    unfold r
    cases i
    · simp [mass]
      change u (act false z) * (χ (t+1) z * q true (act true z)) = _
      ring
    · simp [mass]
      change u (act true z) * (χ (t+1) z * q false (act false z)) = _
      ring
  have plan (u : E i → ℝ) (hu : u ∈ Q i) :
      ∑ z ∈ nodes (t+1), u (act i z) * r z = 1 :=
    (sum_congr rfl (dev u hu)).trans (norm _ (feasible u hu) (t+1) ht)
  have grouped (u : E i → ℝ) (hu : u ∈ Q i) : ∑ e, u e * p e = 1 := by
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

end AdaptiveFTRL.Foundations.PlayLaw
