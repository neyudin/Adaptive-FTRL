import AdaptiveFTRL.Entropy

/-!
# Elimination in the forest of information sets and actions

The graph is bipartite. Several information sets may have the same parent action.
Such sets can be adjacent in a Schur complement on the constraint rows. The
traversals below operate on the original graph and never construct that matrix.
-/

namespace AdaptiveFTRL.Solver

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {V X D : Type}

def sweep (order : X → ℕ) (zero : V) (f : X → (X → V) → V) : X → V :=
  (measure order).wf.fix (C := fun _ ↦ V) fun x next ↦
    f x (fun y ↦ if lt : order y < order x then next y lt else zero)

lemma sweep_eq (order : X → ℕ) (zero : V) (f : X → (X → V) → V)
    (locality : ∀ x a b, (∀ y, order y < order x → a y = b y) → f x a = f x b) (x : X) :
    sweep order zero f x = f x (sweep order zero f) := by
  unfold sweep
  rw [WellFounded.fix_eq]
  apply locality
  intro y hy
  simp [hy]

structure Forest (X D : Type) where
  own : D → X
  parent : X → Option D
  depth : X → ℕ
  earlier : ∀ x e, parent x = some e → depth (own e) < depth x
  menus : Function.Surjective own

namespace Forest

variable (f : Forest X D)

def incoming (b : ℝ) (q : D → ℝ) (x : X) := (f.parent x).elim b q

lemma incoming_nn {b : ℝ} {q : D → ℝ} (hb : 0 ≤ b) (hq : ∀ e, 0 ≤ q e) (x : X) :
    0 ≤ f.incoming b q x := by
  unfold incoming
  cases f.parent x
  · exact hb
  · exact hq _

def forward (b : ℝ) (a : D → ℝ → ℝ) :=
  sweep (fun e ↦ f.depth (f.own e)) 0 (fun e d ↦ a e (f.incoming b d (f.own e)))

lemma forward_eq (b : ℝ) (a : D → ℝ → ℝ) (e : D) :
    f.forward b a e = a e (f.incoming b (f.forward b a) (f.own e)) := by
  unfold forward
  apply sweep_eq
  intro z d u h
  unfold incoming
  cases he : f.parent (f.own z)
  · rfl
  · exact congrArg (a z) (h _ (f.earlier _ _ he))

lemma forward_induction (P : D → Prop)
    (step : ∀ e, (∀ i, f.parent (f.own e) = some i → P i) → P e) (e : D) : P e := by
  apply (measure fun a ↦ f.depth (f.own a)).wf.induction e
  exact fun z ih ↦ step z (fun i hi ↦ ih _ (f.earlier _ _ hi))

variable [Fintype D]

def menu (x : X) := univ.filter fun e ↦ f.own e = x

@[simp] lemma menu_mem (e : D) (x : X) : e ∈ f.menu x ↔ f.own e = x := by simp [menu]

lemma own_mem (e : D) : e ∈ f.menu (f.own e) := by simp

lemma live (x : X) : (f.menu x).Nonempty := by
  obtain ⟨e,h⟩ := f.menus x
  exact ⟨e, by simpa using h⟩

def flow (b : ℝ) (q : D → ℝ) : Prop := ∀ x, ∑ i ∈ f.menu x, q i = f.incoming b q x

def plans := {q : D → ℝ | (∀ i, 0 ≤ q i) ∧ f.flow 1 q}

lemma forward_flow (b : ℝ) (a : D → ℝ → ℝ)
    (hs : ∀ x m, ∑ i ∈ f.menu x, a i m = m) :
    f.flow b (f.forward b a) := by
  intro x
  refine (sum_congr rfl fun i hi ↦ ?_).trans (hs x (f.incoming b (f.forward b a) x))
  rw [f.forward_eq b a i, (f.menu_mem i x).mp hi]

omit [Fintype D] in
lemma incoming_add (b c : ℝ) (u v : D → ℝ) (x : X) :
    f.incoming (b+c) (u+v) x = f.incoming b u x + f.incoming c v x := by
  unfold incoming
  cases f.parent x <;> rfl

lemma flow.add {b c : ℝ} {u v : D → ℝ} (hu : f.flow b u) (hv : f.flow c v) :
    f.flow (b+c) (u+v) := by
  intro x
  simp only [Pi.add_apply,sum_add_distrib,hu x,hv x,f.incoming_add]

variable [Fintype X]

def children (e : D) := univ.filter fun y ↦ f.parent y = some e
def roots := univ.filter fun x ↦ f.parent x = none

omit [Fintype D] in
@[simp] lemma child_mem (y : X) (e : D) : y ∈ f.children e ↔ f.parent y = some e := by
  simp [children]

def height (x : X) := univ.sup f.depth - f.depth x

lemma child_lt {x y : X} {e : D} (he : e ∈ f.menu x) (hy : y ∈ f.children e) :
    f.height y < f.height x := by
  have p := f.earlier y e ((f.child_mem y e).mp hy)
  rw [(f.menu_mem e x).mp he] at p
  have b : f.depth y ≤ univ.sup f.depth := le_sup (f := f.depth) (mem_univ y)
  unfold height
  omega

def post (z : V) (op : X → (X → V) → V) := sweep f.height z op

def Local (op : X → (X → V) → V) : Prop :=
  ∀ x a b, (∀ e ∈ f.menu x, ∀ y ∈ f.children e, a y = b y) → op x a = op x b

lemma post_eq (z : V) {op : X → (X → V) → V} (loc : f.Local op) (x : X) :
    f.post z op x = op x (f.post z op) :=
  sweep_eq _ _ _ (fun y a b h ↦ loc y a b fun _ hi _ hj ↦ h _ (f.child_lt hi hj)) _

lemma post_induction (P : X → Prop)
    (step : ∀ x, (∀ e ∈ f.menu x, ∀ y ∈ f.children e, P y) → P x) (x : X) : P x := by
  apply (measure f.height).wf.induction x
  exact fun y ih ↦ step y (fun _ he _ hz ↦ ih _ (f.child_lt he hz))

def below (v : X → ℝ) (e : D) := ∑ y ∈ f.children e, v y

def adjoint (v : X → ℝ) (e : D) := v (f.own e) - f.below v e

def matrix (q : D → ℝ) (x : X) := (∑ i ∈ f.menu x, q i) - f.incoming 0 q x

lemma flow_iff (b : ℝ) (q : D → ℝ) :
    f.flow b q ↔ ∀ x, f.matrix q x = if x ∈ f.roots then b else 0 := by
  unfold flow matrix incoming
  apply forall_congr'
  intro x
  cases he : f.parent x <;> simp [roots,he,sub_eq_zero]

lemma adjoint_identity (q : D → ℝ) (v : X → ℝ) :
    ∑ e, q e * f.adjoint v e = ∑ x, f.matrix q x * v x := by
  have a : ∑ e, q e * v (f.own e) = ∑ x, (∑ i ∈ f.menu x, q i) * v x := by
    symm
    refine (sum_congr rfl fun x _ ↦ ?_).trans (sum_fiberwise univ f.own (fun i ↦ q i * v (f.own i)))
    rw [sum_mul]
    exact sum_congr rfl fun i hi ↦ by rw [(f.menu_mem i x).mp hi]
  have b : ∑ e, q e * f.below v e = ∑ x, f.incoming 0 q x * v x := by
    unfold below children
    simp_rw [sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    unfold incoming
    cases f.parent x <;> simp
  simp_rw [adjoint,mul_sub,sum_sub_distrib,a,b,matrix,sub_mul,sum_sub_distrib]

lemma balance {q : D → ℝ} {b : ℝ} (hq : f.flow b q) (v : X → ℝ) :
    ∑ e, q e * f.adjoint v e = b * ∑ x ∈ f.roots, v x := by
  rw [f.adjoint_identity]
  simp_rw [(f.flow_iff b q).mp hq,ite_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

lemma menu_total : ∑ x, (f.menu x).card = Fintype.card D := by
  simpa [menu] using sum_fiberwise univ f.own (fun _ ↦ (1:ℕ))

lemma child_total : ∑ e, (f.children e).card + f.roots.card = Fintype.card X := by
  have s := sum_fiberwise univ f.parent (fun _ ↦ (1:ℕ))
  rw [Fintype.sum_option] at s
  simpa [children,roots,add_comm] using s

include f in
lemma sets_le : Fintype.card X ≤ Fintype.card D := Fintype.card_le_of_surjective _ f.menus

end Forest
end
end AdaptiveFTRL.Solver
