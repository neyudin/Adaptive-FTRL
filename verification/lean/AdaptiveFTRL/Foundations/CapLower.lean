import Mathlib

namespace AdaptiveFTRL.Foundations.CapLower
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 7500
open Finset Real
open scoped Classical

/- Theorem 18, small-error lower bound. X and Y are the two budgets
in excess of H. Index nonempty depths by 1,...,H, with
one empty prefix at zero for each player. Both private trees are fixed.
At depth h the active player's chosen prefix selects a single Bernoulli
draw. Reward is zero earlier, and repeats this bit or its complement from
h through H. A learner sees both paths and every reward at episode end.
Its seed contains all coins it might use, so a fixed seed and list of
previous records determine the next joint path. The output is any
feasible realization plan of the active player on this tree. The other
output is irrelevant to the payoff. The failure test ranges over actual
legal pure deviations. In a zero-sum game a failure of this test implies
failure of the Nash-gap criterion.

The only probabilities used from an arbitrary seed space are the masses
of its finite partition by the selected prefixes and recommendation failure
flags. The weight of a complete outcome transcript conditional on such a
table is the product of its successive Bernoulli probabilities, with the
mean chosen using the played prefix at that episode. No coin-flip
invariance, normalization of the transcript law, information bound or
arm-level testing conclusion is assumed.

The player with larger excess receives one strategic menu with K
actions, followed by forced moves. Both total counts are checked.
The testing argument and the floor estimate are proved here. The final statement
applies to arbitrary ambient games and learners. Risk is the probability
of a gap exceeding ε. The restriction premise is purely distributional:
the class contains the chosen family and the risk vector of each learner
on that family can be realized by a single legal full-record rule. No
successful learner on the family or lower bound on its risk is assumed.
The conclusion holds for all uniformly successful budgets and their
least element when one exists. -/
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
    ∀ ε δ : ℝ, 0 < ε → ε ≤ (d₀:ℝ)/16 → 0 < δ → δ ≤ 1/8 →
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
    let U := fun j r => ∑ _s ∈ Icc h H, if i = 0 then mean j r else 1-mean j r
    let gain := fun j (p : ℕ → ℝ) r =>
      let avg := ∑ b ∈ range k, p b * U j b
      if i = 0 then U j r - avg else avg - U j r
    let pay := fun (b : Bool) (s : ℕ) =>
      if h ≤ s ∧ s ≤ H then (if i = 0 then b else !b) else false
    let Path := Fin 2 → ℕ → ℕ
    let Record := List (Path × (ℕ → Bool))
    let represented := fun (T : ℕ) (risk : Fin k → ℝ) =>
      let Ω := Fin T → Bool
      let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
      ∃ (Seed : Type) (Pr : Set Seed → ℝ)
        (move : Seed → Record → Path) (out : Seed → Record → ℕ → ℕ → ℝ),
      (∀ s R l, legal l (move s R l)) ∧
      (∀ s R, out s R 0 0 = 1) ∧
      (∀ s R t, t ≤ H → ∀ u < a i t, 0 ≤ out s R t u) ∧
      (∀ s R t, t < H → ∀ u < a i t,
          ∑ v ∈ menu i t u, out s R (t+1) v = out s R t u) ∧
      let hist := fun s ω t => Nat.rec (motive := fun _ => Record) []
        (fun n R => R ++ [(move s R, pay (bit n ω))]) t
      let arm := fun s t ω =>
        let r := move s (hist s ω t) i h
        if hr : r < k then (⟨r, hr⟩ : Fin k) else ⟨0,lt_of_lt_of_le (by decide : 0 < 2) hk⟩
      let plan := fun s ω => out s (hist s ω T) h
      let code := fun s =>
        ((fun t : Fin T => arm s t.val),
         (fun ω j => decide (∃ z, legal i z ∧ ε < gain j (plan s ω) (z h))))
      let mass := fun f => Pr {s | code s = f}
      let fail := fun (f : (Fin T → Ω → Fin k) × (Ω → Fin k → Bool)) j =>
        ∑ ω, if f.2 ω j then ∏ t ∈ range T,
          (if ht : t < T then
             let p := mean j (f.1 ⟨t,ht⟩ ω).val
             if bit t ω then p else 1-p
           else 1) else 0
      Pr ∅ = 0 ∧ (∀ f, 0 ≤ mass f) ∧ (∑ f, mass f = 1) ∧
          ∀ j, (∑ f, mass f * fail f j) = risk j
    let feasible := fun T => ∃ r, represented T r ∧ ∀ j, r j ≤ δ
    let target := ((k:ℝ)-1)*d^2 / (128*ε^2) * log (1/δ)
    let lower := (D:ℝ) / (512*ε^2) * log (1/(4*δ))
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
    (∀ j r, mean j r ∈ Set.Icc (0:ℝ) (3/4)) ∧
    lower ≤ target ∧ (∀ T, feasible T → lower ≤ (T:ℝ)) ∧
    (∀ S : Set ℕ, S.Nonempty → (∀ T ∈ S, feasible T) → lower ≤ (sInf S : ℕ)) ∧
    ∀ (Game : Type) (Learner : ℕ → Type) (G : Set Game) (family : Fin k → Game)
       (risk : ∀ T, Learner T → Game → ℝ),
      (∀ j, family j ∈ G) →
      (∀ T L, represented T (fun j => risk T L (family j))) →
      let S : Set ℕ := {T | ∃ L, ∀ g ∈ G, risk T L g ≤ δ}
      (∀ T ∈ S, lower ≤ (T:ℝ)) ∧ (S.Nonempty → lower ≤ (sInf S : ℕ)) := by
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
  intro ε δ he he0 hδ hδ' parent menu legal tape last prefixOf k d mean U gain pay Path Record
    represented feasible target lower
  have he' : ε ≤ d/16 := by unfold d; rwa [hdval]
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
  have standalone (T : ℕ) (ft : feasible T) : target ≤ (T:ℝ) := by
    let Ω := Fin T → Bool
    let bit := fun t (ω : Ω) => if ht : t < T then ω ⟨t,ht⟩ else false
    obtain ⟨prob,rule,good⟩ := ft
    obtain ⟨Seed,Pr,move,out,hm,ho,hpos,flow,rem⟩ := rule
    let hist := fun s ω t => Nat.rec (motive := fun _ => Record) []
      (fun n R => R ++ [(move s R, pay (bit n ω))]) t
    let arm := fun s t ω =>
      let r := move s (hist s ω t) i h
      if hr : r < k then (⟨r, hr⟩ : Fin k) else ⟨0,by unfold k; omega⟩
    let plan := fun s ω => out s (hist s ω T) h
    let code := fun s =>
      ((fun t : Fin T => arm s t.val),
       (fun ω j => decide (∃ z, legal i z ∧ ε < gain j (plan s ω) (z h))))
    let mass := fun f => Pr {s | code s = f}
    let fail := fun (f : (Fin T → Ω → Fin k) × (Ω → Fin k → Bool)) j =>
      ∑ ω, if f.2 ω j then ∏ t ∈ range T,
        (if ht : t < T then
           let p := mean j (f.1 ⟨t,ht⟩ ω).val
           if bit t ω then p else 1-p
         else 1) else 0
    change Pr ∅ = 0 ∧ (∀ f, 0 ≤ mass f) ∧ (∑ f, mass f = 1) ∧
        ∀ j, (∑ f, mass f * fail f j) = prob j at rem
    obtain ⟨empty,hposmass,total,dist⟩ := rem
    have acc : ∀ j, (∑ f, mass f * fail f j) ≤ δ :=
      fun j => (dist j).le.trans (good j)
    -- Every selected coordinate is legal, so the index fallback is unreachable.
    have picked (s) (t : ℕ) (ω) : (arm s t ω).val = move s (hist s ω t) i h := by
      have valid : move s (hist s ω t) i h < k :=
        (history i h hhH _ (hm s _ i)).1
      simp only [arm,dif_pos valid]
    have norm (s) (R) (t : ℕ) (ht : t ≤ H) :
        (∑ u ∈ range (a i t), out s R t u) = 1 := by
      induction t with
      | zero => simp [root,ho]
      | succ t ih =>
        have map : ∀ v ∈ range (a i (t+1)), parent i t v ∈ range (a i t) := by
          intro v _
          have nv := (history i t (by omega) _ (ok i 0)).1
          simp only [parent,mem_range]
          split_ifs <;> omega
        rw [← sum_fiberwise_of_maps_to map (out s R (t+1))]
        exact (sum_congr rfl fun u hu => flow s R t ht u (mem_range.mp hu)).trans (ih (by omega))
    let ρ := fun s ω (j : Fin k) => plan s ω j.val
    have nonneg (s) (ω) (j : Fin k) : 0 ≤ ρ s ω j := hpos s _ h hhH _ j.isLt
    have valid (s) (ω) : ∑ j, ρ s ω j = 1 := by
      change ∑ j : Fin k, plan s ω j.val = 1
      rw [Fin.sum_univ_eq_sum_range (plan s ω) k]
      exact norm s _ h hhH
    have gap (s) (ω) (j : Fin k) :
        (∃ z, legal i z ∧ ε < gain j (plan s ω) (z h)) ↔
          ε < d*(4*ε/d)*(1 - ρ s ω j) := by
      have pn : (∑ r ∈ range k, plan s ω r) = 1 := norm s _ h hhH
      obtain ⟨top,score⟩ := payoffs i h hhH j.val j.isLt _ pn d ε hd he he'
      change d*mean j j.val - (∑ r ∈ range k, plan s ω r * (d*mean j r)) =
        4*ε*(1-ρ s ω j) at score
      have num : ((Icc h H).card : ℝ) = d := by
        rw [Nat.card_Icc,show H+1-h=H-h+1 by omega]
      have val (r : ℕ) : gain j (plan s ω) r =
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
        change hist s (flip t ω) r ++ [(move s (hist s (flip t ω) r), pay (bit r (flip t ω)))] =
          hist s ω r ++ [(move s (hist s ω r), pay (bit r ω))]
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
  have bridge : lower ≤ target := by
    have ht : 1 ≤ 1/(4*δ) := (one_le_div (by positivity : 0 < 4*δ)).mpr (by linarith)
    have hlog := Real.log_le_log (x := 1/(4*δ)) (by positivity)
      (show 1/(4*δ) ≤ 1/δ from one_div_le_one_div_of_le hδ (by linarith))
    unfold lower target k d
    rw [ha,hdval]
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
  refine ⟨size,ok,reach,history,widths,?_,bridge,fun T f => bridge.trans (standalone T f),?_,?_⟩
  · intro j r
    have small : 4*ε/d ≤ 1/4 := (div_le_iff₀ hd).mpr (by linarith)
    have large : 0 < 4*ε/d := by positivity
    simp only [mean,Set.mem_Icc]
    split_ifs <;> constructor <;> linarith
  · intro S hS restriction
    exact bridge.trans (standalone _ (restriction _ (Nat.sInf_mem hS)))
  · intro Game Learner G family risk inside restriction S
    have all (T) (hT : T ∈ S) : lower ≤ (T:ℝ) := by
      obtain ⟨L,success⟩ := hT
      exact bridge.trans (standalone T ⟨_,restriction T L,fun j => success _ (inside j)⟩)
    exact ⟨all,fun ne => all _ (Nat.sInf_mem ne)⟩

end AdaptiveFTRL.Foundations.CapLower
