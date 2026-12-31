import Mathlib

namespace AdaptiveFTRL.Foundations.PositiveLevels
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Finset
open scoped Classical

/- The game-level upper bounds count coordinates at the supplied history levels.
   Removing all histories with zero cumulative chance weight preserves the
   local chance normalization, perfect recall, all expected payoffs, both
   best-response values and every projected width on positive histories.
   The original private menus, plans, predecessor map and loss functions
   are unchanged. The reachability equivalence in RadiusUpper uses this χ. -/
theorem result {N : Type} (H : ℕ) (nodes : ℕ → Finset N) (up : N → N)
    (X D : Bool → Type) [∀ i, Fintype (D i)]
    (own : ∀ i, D i → X i) (obs : ∀ i, N → X i) (act : ∀ i, N → D i)
    (par : ∀ i, X i → Option (D i))
    (hmenu : ∀ i x, ∃ e, own i e = x)
    (hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
    (hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z))
    (hrec : ∀ t < H, ∀ z ∈ nodes t, ∀ i,
        par i (obs i z) = if t=0 then none else some (act i z))
    (c : N → ℝ) (hc : ∀ z, 0 ≤ c z) (init : ∑ z ∈ nodes 0, c z = 1)
    (kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1) :
    let χ : ℕ → N → ℝ := Nat.rec (motive := fun _ => N → ℝ) c
      (fun _ prev z => prev (up z) * c z)
    let live := fun t => (nodes t).filter fun z => 0 < χ t z
    let pay := fun (M : ℕ → Finset N) (r : N → ℝ) (x : D false → ℝ) (y : D true → ℝ) =>
      ∑ z ∈ M H, χ H z * x (act false z) * y (act true z) * r z
    let gap := fun M (r : N → ℝ) (U : ∀ i, Set (D i → ℝ)) x y =>
      sSup ((fun v => pay M r v y) '' U false) - sInf (pay M r x '' U true)
    (∀ t ≤ H, (live t).Nonempty) ∧
    (∀ t < H, ∀ z ∈ live (t+1), up z ∈ live t) ∧
    (∀ t < H, ∀ z ∈ live (t+1), ∀ i, own i (act i z) = obs i (up z)) ∧
    (∀ t < H, ∀ z ∈ live t, ∀ i,
        par i (obs i z) = if t=0 then none else some (act i z)) ∧
    (∑ z ∈ live 0, c z = 1) ∧
    (∀ t < H, ∀ y ∈ live t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ live (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1) ∧
    (∀ {E : Type} (i) (tag : D i → E) t,
      ((live t).image (act i)).image tag =
      ((nodes t).filter (fun z => 0 < χ t z)).image (fun z => tag (act i z))) ∧
    (∀ t (f : N → ℝ), (∑ z ∈ live t, χ t z * f z) = ∑ z ∈ nodes t, χ t z * f z) ∧
    pay live = pay nodes ∧ gap live = gap nodes := by
  intro χ live pay gap
  have pos (t : ℕ) (z : N) : 0 ≤ χ t z := by
    induction t generalizing z with
    | zero => exact hc z
    | succ t ih => exact mul_nonneg (ih (up z)) (hc z)
  have initial : ∑ z ∈ live 0, c z = 1 := by
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) init
    intro z hz miss
    by_contra ne
    exact miss (mem_filter.mpr ⟨hz,lt_of_le_of_ne (hc z) (Ne.symm ne)⟩)
  have law (t : ℕ) (ht : t < H) (y) (hy : y ∈ live t) (a b)
      (ha : own false a = obs false y) (hb : own true b = obs true y) :
      (∑ z ∈ live (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1 := by
    have py := (mem_filter.mp hy).2
    refine Eq.trans (sum_subset (filter_subset_filter _ (filter_subset _ _)) ?_)
      (kernel t ht y (mem_filter.mp hy).1 a b ha hb)
    intro z hz miss
    obtain ⟨hz,eq⟩ := mem_filter.mp hz
    by_contra ne
    have cz : 0 < c z := lt_of_le_of_ne (hc z) (Ne.symm ne)
    have hχ : 0 < χ (t+1) z := by
      change 0 < χ t (up z) * c z
      rw [eq.1]
      exact mul_pos py cz
    exact miss (mem_filter.mpr ⟨mem_filter.mpr ⟨hz,hχ⟩,eq⟩)
  have shared : pay live = pay nodes := by
    funext r x y
    refine sum_subset (filter_subset _ _) ?_
    intro z hz miss
    have eq : χ H z = 0 := le_antisymm (le_of_not_gt fun h =>
      miss (mem_filter.mpr ⟨hz,h⟩)) (pos H z)
    rw [eq,zero_mul,zero_mul,zero_mul]
  refine ⟨?_,?_,fun t ht z hz => hlegal t ht z (mem_filter.mp hz).1,
    fun t ht z hz => hrec t ht z (mem_filter.mp hz).1,initial,law,?_,?_,shared,?_⟩
  · intro t ht
    induction t with
    | zero =>
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at initial
      exact zero_ne_one initial
    | succ t ih =>
      obtain ⟨y,hy⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨a,ha⟩ := hmenu false (obs false y)
      obtain ⟨b,hb⟩ := hmenu true (obs true y)
      have eq := law t ht y hy a b ha hb
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he,filter_empty,sum_empty] at eq
      exact zero_ne_one eq
  · intro t ht z hz
    obtain ⟨hz,p⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hprev t ht z hz,?_⟩
    change 0 < χ t (up z) * c z at p
    exact pos_of_mul_pos_left p (hc z)
  · intro E i tag t
    rw [Finset.image_image]
    rfl
  · intro t f
    refine sum_subset (filter_subset _ _) ?_
    intro z hz miss
    have eq : χ t z = 0 := le_antisymm (le_of_not_gt fun h =>
      miss (mem_filter.mpr ⟨hz,h⟩)) (pos t z)
    rw [eq,zero_mul]
  · unfold gap
    rw [shared]

end AdaptiveFTRL.Foundations.PositiveLevels
