import AdaptiveFTRL.LinearOracle

/-!
# Exact restriction to the recorded part of a forest

An ancestor-closed collection of menus defines another forest. Restriction maps
the full feasible set onto its feasible set. This also covers the empty record.
-/

namespace AdaptiveFTRL.Solver.Forest

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {X D : Type} {f : Forest X D}

structure Record (f : Forest X D) where
  seen : Finset X
  closed : ∀ x ∈ seen, ∀ i, f.parent x = some i → f.own i ∈ seen

namespace Record

variable (r : Record f)

abbrev Entry := {i : D // f.own i ∈ r.seen}

def previous (x : ↥r.seen) : Option r.Entry :=
  match eq : f.parent x.val with
  | none => none
  | some i => some ⟨i,r.closed _ x.property i eq⟩

lemma previous_eq (x : ↥r.seen) : (r.previous x).map Subtype.val = f.parent x.val := by
  unfold previous
  split <;> simp [*]

def subtree : Forest (↥r.seen) r.Entry where
  own i := ⟨f.own i.val,i.property⟩
  parent := r.previous
  depth x := f.depth x.val
  earlier x i e := f.earlier _ _ (by rw [←r.previous_eq x,e];rfl)
  menus x := by
    obtain ⟨i,hi⟩ := f.menus x
    exact ⟨⟨i,by rw [hi];exact x.property⟩,Subtype.ext hi⟩

def restrict (u : D → ℝ) : r.Entry → ℝ := fun i ↦ u i.val

variable [Fintype D]

lemma restrict_menu (u : D → ℝ) (x : ↥r.seen) :
    ∑ i ∈ r.subtree.menu x, r.restrict u i = ∑ i ∈ f.menu x.val, u i := by
  apply sum_bij (fun i _ ↦ i.val)
  · intro i hi
    exact (f.menu_mem _ _).mpr (congrArg Subtype.val ((r.subtree.menu_mem i x).mp hi))
  · exact fun _ _ _ _ eq ↦ Subtype.ext eq
  · intro i hi
    have e := (f.menu_mem _ _).mp hi
    exact ⟨⟨i,by rw [e];exact x.property⟩,(r.subtree.menu_mem _ x).mpr (Subtype.ext e),rfl⟩
  · exact fun _ _ ↦ rfl

omit [Fintype D] in
lemma restrict_incoming (u : D → ℝ) (x : ↥r.seen) :
    r.subtree.incoming 1 (r.restrict u) x = f.incoming 1 u x.val := by
  change (r.previous x).elim (1:ℝ) (r.restrict u) = (f.parent x.val).elim (1:ℝ) u
  rw [←r.previous_eq x]
  cases r.previous x <;> rfl

lemma restrict_iff (u : D → ℝ) :
    r.restrict u ∈ r.subtree.plans ↔
      (∀ i, f.own i ∈ r.seen → 0 ≤ u i) ∧
      (∀ x ∈ r.seen, ∑ i ∈ f.menu x, u i = f.incoming 1 u x) := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ h.1 ⟨i,hi⟩,fun x hx ↦ ?_⟩
    exact ((r.restrict_menu u ⟨x,hx⟩).symm.trans (h.2 _)).trans (r.restrict_incoming u _)
  · intro h
    refine ⟨fun i ↦ h.1 i.val i.property, fun x ↦ ?_⟩
    rw [r.restrict_menu,r.restrict_incoming,h.2 x x.property]

lemma restricts {u : D → ℝ} (hu : u ∈ f.plans) : r.restrict u ∈ r.subtree.plans :=
  (r.restrict_iff _).mpr ⟨fun i _ ↦ hu.1 i,fun x _ ↦ hu.2 x⟩

def assign (p : r.Entry → ℝ) (i : D) (m : ℝ) : ℝ :=
  if h : f.own i ∈ r.seen then p ⟨i,h⟩ else m/(f.menu (f.own i)).card

def complete (p : r.Entry → ℝ) := f.forward 1 (r.assign p)

lemma right_inverse (p : r.Entry → ℝ) : r.restrict (r.complete p) = p := by
  funext i
  change f.forward 1 (r.assign p) i.val = p i
  rw [f.forward_eq]
  exact dif_pos i.property

theorem extends_plan {p : r.Entry → ℝ} (hp : p ∈ r.subtree.plans) : r.complete p ∈ f.plans := by
  have h : r.restrict (r.complete p) ∈ r.subtree.plans := by rwa [r.right_inverse]
  have known := (r.restrict_iff _).mp h
  constructor
  · intro e
    apply f.forward_induction (fun i ↦ 0 ≤ r.complete p i) _ e
    intro i ih
    by_cases mem : f.own i ∈ r.seen
    · exact known.1 i mem
    rw [complete,f.forward_eq,assign,dif_neg mem]
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold incoming
    cases eq : f.parent (f.own i)
    · exact zero_le_one
    · exact ih _ eq
  · intro x
    by_cases mem : x ∈ r.seen
    · exact known.2 x mem
    have eq (i) (hi : i ∈ f.menu x) :
        r.complete p i = f.incoming 1 (r.complete p) x / (f.menu x).card := by
      have ho := (f.menu_mem _ _).mp hi
      rw [complete,f.forward_eq,assign,dif_neg (by rwa [ho]),ho]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr (card_pos.mpr (f.live x))).ne']

theorem onto : r.restrict '' f.plans = r.subtree.plans := by
  ext p
  exact ⟨by rintro ⟨u,hu,rfl⟩;exact r.restricts hu,
    fun hp ↦ ⟨r.complete p,r.extends_plan hp,r.right_inverse p⟩⟩


def model (m : Model D) : Model r.Entry := ⟨m.c, r.restrict m.lin, r.restrict m.wt⟩

def supported (m : Model D) := ∀ i, f.own i ∉ r.seen → m.lin i = 0 ∧ m.wt i = 0

lemma sum_on (v : D → ℝ) (zero : ∀ i, f.own i ∉ r.seen → v i = 0) :
    ∑ i, v i = ∑ i : r.Entry, v i.val := by
  let inside := univ.filter fun i ↦ f.own i ∈ r.seen
  rw [← sum_subtype (p := fun i ↦ f.own i ∈ r.seen) inside (by simp [inside]) v]
  exact (sum_subset (filter_subset _ _) (fun i _ no ↦ zero i fun hi ↦ no
    (mem_filter.mpr ⟨mem_univ _,hi⟩))).symm

variable {m : Model D}

lemma val_eq (h : r.supported m) (u : D → ℝ) :
    m.val u = (r.model m).val (r.restrict u) :=
  r.sum_on (fun i ↦ m.lin i * u i + m.wt i * ((u i + m.c) * Real.log (u i + m.c)))
    (fun i hi ↦ by simp [(h i hi).1,(h i hi).2])

lemma dual_eq (h : r.supported m) (u v : D → ℝ) :
    m.dual u v = (r.model m).dual (r.restrict u) (r.restrict v) :=
  r.sum_on (fun i ↦ m.grad u i * (u i - v i))
    (fun i hi ↦ by simp [Model.grad,(h i hi).1,(h i hi).2])

theorem residual (h : r.supported m) (u : D → ℝ) :
    m.residual f.plans u = r.subtree.certificate (r.model m) (r.restrict u) := by
  rw [←r.subtree.residual_eq]
  unfold Model.residual
  rw [← r.onto,Set.image_image]
  exact congrArg sSup (congrArg (fun z ↦ z '' f.plans) (funext (r.dual_eq h u)))

theorem optimal (h : r.supported m) (u : D → ℝ) :
    IsMinOn m.val f.plans u ↔
      IsMinOn (r.model m).val r.subtree.plans (r.restrict u) := by
  rw [← r.onto]
  constructor
  · rintro opt _ ⟨v,hv,rfl⟩
    change (r.model m).val (r.restrict u) ≤ (r.model m).val (r.restrict v)
    rw [←r.val_eq h,←r.val_eq h]
    exact opt hv
  · intro opt v hv
    change m.val u ≤ m.val v
    rw [r.val_eq h,r.val_eq h]
    exact opt (Set.mem_image_of_mem _ hv)

end Record
end
end AdaptiveFTRL.Solver.Forest
