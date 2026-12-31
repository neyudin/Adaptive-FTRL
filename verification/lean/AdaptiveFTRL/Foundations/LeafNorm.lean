import Mathlib

namespace AdaptiveFTRL.Foundations.LeafNorm
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
open Finset
open scoped Classical

/- The product of the chance weight and the two realization masses
   is a probability law. Grouping by the parent and then by its action
   pair permits a proof directly from the flow equations, including
   histories at which either flow is zero. -/
theorem result (H : ℕ) (hH : 0 < H) {N : Type} (nodes : ℕ → Finset N) (up : N → N)
    (X D : Bool → Type) [∀ i, Fintype (D i)]
    (own : ∀ i, D i → X i) (obs : ∀ i, N → X i) (act : ∀ i, N → D i)
    (par : ∀ i, X i → Option (D i)) (dep : ∀ i, X i → ℕ)
    (_hmenu : ∀ i x, ∃ e, own i e = x)
    (_hdep : ∀ i x, dep i x < H)
    (_hpar : ∀ i x e, par i x = some e → dep i (own i e) < dep i x)
    (hprev : ∀ t < H, ∀ z ∈ nodes (t+1), up z ∈ nodes t)
    (hlegal : ∀ t < H, ∀ z ∈ nodes (t+1), ∀ i, own i (act i z) = obs i (up z))
    (hrec : ∀ t < H, ∀ z ∈ nodes t, ∀ i,
        par i (obs i z) = if t=0 then none else some (act i z))
    (c : N → ℝ) (hc : ∀ z, 0 ≤ c z) (init : ∑ z ∈ nodes 0, c z = 1)
    (kernel : ∀ t < H, ∀ y ∈ nodes t, ∀ a b,
        own false a = obs false y → own true b = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = a ∧ act true z = b, c z) = 1) :
    let menu := fun i x => univ.filter (fun e => own i e = x)
    let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
    let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                           ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
    let χ : ℕ → N → ℝ := Nat.rec (motive := fun _ => N → ℝ) c
      (fun _ prev z => prev (up z) * c z)
    (∀ z, 0 ≤ χ H z) ∧ ∀ x ∈ U false, ∀ y ∈ U true,
      ∑ z : ↥(nodes H), χ H z.val * x (act false z.val) * y (act true z.val) = 1 := by
  intro menu base U χ
  clear _hmenu _hdep _hpar
  have cn (t z) : 0 ≤ χ t z := by
    induction t generalizing z with
    | zero => exact hc z
    | succ t ih => exact mul_nonneg (ih (up z)) (hc z)
  refine ⟨cn H,?_⟩
  intro x hx y hy
  let mass := fun (t : ℕ) (z : N) =>
    if t = 0 then χ t z else χ t z * x (act false z) * y (act true z)
  have mem (i u e) : e ∈ menu i u ↔ own i e = u := by simp [menu]
  have next (t : ℕ) (ht : t < H) (u) (hu : u ∈ nodes t) :
      ∑ z ∈ nodes (t+1) with up z = u, mass (t+1) z = mass t u := by
    let B := (nodes (t+1)).filter fun z => up z = u
    have memA (i) (z) (hz : z ∈ B) : act i z ∈ menu i (obs i u) := by
      obtain ⟨hz',eq⟩ := mem_filter.mp hz
      exact (mem i _ _).mpr ((hlegal t ht _ hz' i).trans (congrArg (obs i) eq))
    let S := (menu false (obs false u)) ×ˢ (menu true (obs true u))
    let pair := fun z => (act false z,act true z)
    have projects (z) (hz : z ∈ B) : pair z ∈ S :=
      mem_product.mpr ⟨memA false z hz,memA true z hz⟩
    let f := fun p : D false × D true => χ t u * x p.1 * y p.2
    have group (p) (hp : p ∈ S) : (∑ z ∈ B with pair z = p, mass (t+1) z) = f p := by
      obtain ⟨a,b⟩ := p
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      have cp : (∑ z ∈ B with pair z = (a,b), c z) = 1 := by
        simpa only [B,pair,filter_filter,Prod.mk.injEq] using
          kernel t ht u hu a b ((mem false _ _).mp ha) ((mem true _ _).mp hb)
      calc
        _ = f (a,b) * ∑ z ∈ B with pair z = (a,b), c z := by
          rw [mul_sum]
          apply sum_congr rfl
          intro z hz
          have uz := (mem_filter.mp (mem_filter.mp hz).1).2
          obtain ⟨az,bz⟩ := Prod.mk.inj (mem_filter.mp hz).2
          change χ t (up z) * c z * x (act false z) * y (act true z) = χ t u * x a * y b * c z
          rw [uz,az,bz]
          ring
        _ = f (a,b) := by rw [cp,mul_one]
    rw [← sum_fiberwise_of_maps_to projects]
    refine (sum_congr rfl group).trans ?_
    unfold S
    rw [sum_product]
    simp only [← mul_sum,hy.2,← sum_mul,hx.2]
    unfold base
    rw [hrec t ht u hu false,hrec t ht u hu true]
    by_cases h : t = 0 <;> simp [h,mass]
  have norm (t : ℕ) (ht : t ≤ H) : ∑ z ∈ nodes t, mass t z = 1 := by
    induction t with
    | zero => exact init
    | succ t ih =>
      rw [← sum_fiberwise_of_maps_to (hprev t ht)]
      exact (sum_congr rfl (next t ht)).trans (ih (by omega))
  have asLeaves (f : N → ℝ) :
      ∑ y : ↥(nodes H), f y.val = ∑ n ∈ nodes H, f n :=
    (sum_subtype (nodes H) (fun _ => Iff.rfl) f).symm
  simpa only [mass, if_neg hH.ne'] using (asLeaves (mass H)).trans (norm H le_rfl)

end AdaptiveFTRL.Foundations.LeafNorm
