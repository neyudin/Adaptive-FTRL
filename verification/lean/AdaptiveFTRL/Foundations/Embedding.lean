import Mathlib

namespace AdaptiveFTRL.Foundations.Embedding
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset

/- Corollary 16 and the lower-bound embedding for Theorem 3 and Proposition 5.
   a i t counts action prefixes of player i at depth t, starting with
   one empty prefix at zero. Coordinates at depth t are numbered in
   [0,a i t). Only coordinate 0 can branch. A child keeps its number if
   it existed at the previous level, otherwise its parent is zero.
   tape i j tries to reach j, waiting at 0 until it becomes available.

   The checks give menu sizes, legality, reachability, perfect recall
   (the ending coordinate determines every earlier move), and equality
   of both the number of prefixes and the number of pooled labels with
   a i t at every depth. The last label is computed along the trajectory
   by the actual strategic-menu test. All depths can therefore serve as
   the bandit decision level. The final conclusion evaluates the deviation
   gap for a repeated Bernoulli outcome with one improved arm. -/
theorem result (H : ℕ) (a : Fin 2 → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
    (mono : ∀ i t, t < H → a i t ≤ a i (t+1)) :
    let parent := fun i t j => if j < a i t then j else 0
    let menu := fun i t u => (range (a i (t+1))).filter fun j => parent i t j = u
    let legal := fun i (z : ℕ → ℕ) => z 0 = 0 ∧ ∀ t < H, z (t+1) ∈ menu i t (z t)
    let tape := fun i j t => if j < a i t then j else 0
    let last := fun i (z : ℕ → ℕ) (h : ℕ) =>
      Nat.rec (motive := fun _ => Option (ℕ × ℕ)) none
        (fun t prev => if 2 ≤ (menu i t (z t)).card then some (t+1, z (t+1)) else prev) h
    let prefixOf := fun (z : ℕ → ℕ) (h : ℕ) => fun j : Fin (h+1) => z j.val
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
  intro parent menu legal tape last prefixOf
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

end AdaptiveFTRL.Foundations.Embedding
