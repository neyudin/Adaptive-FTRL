import AdaptiveFTRL.Regret

/-!
# Tie breaking on the recorded menus

A secondary minimization of squared mass uses only visible names. It forces equal masses
for unplayed siblings. The rule works with an arbitrary name type, without an enumeration
of the unknown game.
-/

namespace AdaptiveFTRL.Named

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev View (A : Type) := Set (Option A × Finset A)

variable {A : Type} (B : View A)

def visible := {x : A → ℝ | (∀ e, 0 ≤ x e) ∧ ∀ b ∈ B, (∑ e ∈ b.2, x e) = b.1.elim (1 : ℝ) x}

def names : Set A := {a | ∃ b ∈ B, a ∈ b.2}

def listed : Finset A := if h : (names B).Finite then h.toFinset else ∅

def energy (x : A → ℝ) := ∑ e ∈ listed B, x e ^ 2

/-- The first optimization is unchanged. The second one fixes ties using only the record. -/
def Best (f : (A → ℝ) → ℝ) (x : A → ℝ) :=
  x ∈ visible B ∧ IsMinOn f (visible B) x ∧
    ∀ y ∈ visible B, IsMinOn f (visible B) y → energy B x ≤ energy B y

variable {B} {x : A → ℝ} {a b : A} {f : (A → ℝ) → ℝ}

lemma mem_listed (hf : (names B).Finite) : a ∈ listed B ↔ a ∈ names B := by
  simp [listed, hf]

lemma continuous_energy (B : View A) : Continuous (energy B) := by
  unfold energy
  fun_prop

lemma energy_eq (hf : (names B).Finite) {y : A → ℝ}
    (he : ∀ a ∈ names B, x a = y a) : energy B x = energy B y :=
  sum_congr rfl fun i h ↦ by rw [he i ((mem_listed hf).mp h)]

lemma Best.equal (h : Best B f x) (hf : (names B).Finite)
    (ha : a ∈ names B) (hb : b ∈ names B)
    (same : ∀ p ∈ B, a ∈ p.2 ↔ b ∈ p.2)
    (leaf : ∀ p ∈ B, p.1 ≠ some a ∧ p.1 ≠ some b)
    (ind : ∀ y : A → ℝ, (∀ i, i ≠ a → i ≠ b → y i = x i) → f y = f x) :
    x a = x b := by
  by_cases hab : a = b
  · rw [hab]
  let z := (x a + x b) / 2
  let y := fun i ↦ x i + (if i = a then z - x a else 0) + (if i = b then z - x b else 0)
  have hn : 0 ≤ z := div_nonneg (add_nonneg (h.1.1 _) (h.1.1 _)) (by norm_num)
  have ya : y a = z := by simp [y, hab]
  have yb : y b = z := by simp [y, Ne.symm hab]
  have rest (i) (h₁ : i ≠ a) (h₂ : i ≠ b) : y i = x i := by simp [y, h₁, h₂]
  have hv : y ∈ visible B := by
    refine ⟨?_, ?_⟩
    · intro i
      by_cases h₁ : i = a
      · rwa [h₁, ya]
      by_cases h₂ : i = b
      · rwa [h₂, yb]
      rw [rest i h₁ h₂]
      exact h.1.1 _
    · intro p hp
      have ht : p.1.elim (1 : ℝ) y = p.1.elim (1 : ℝ) x := by
        obtain ⟨ha',hb'⟩ := leaf p hp
        cases he : p.1 with
        | none => rfl
        | some i =>
          exact rest i (fun eq ↦ ha' (by rw [he, eq])) (fun eq ↦ hb' (by rw [he, eq]))
      rw [ht, ← h.1.2 p hp]
      simp only [y, sum_add_distrib, sum_ite_eq', same p hp]
      split
      · unfold z
        ring
      · ring
  have hmin : IsMinOn f (visible B) y := by
    intro u hu
    exact (ind y rest).trans_le (h.2.1 hu)
  have hcost := h.2.2 y hv hmin
  have hd : energy B y = energy B x + (z^2 - x a^2) + (z^2 - x b^2) := by
    have eq (i) : y i ^ 2 = x i ^ 2 + (if i = a then z^2 - x a^2 else 0) +
        (if i = b then z^2 - x b^2 else 0) := by
      by_cases hi : i = a
      · simp [hi, ya, hab]
      by_cases hj : i = b
      · simp [hj, yb, Ne.symm hab]
      simp [rest i hi hj, hi, hj]
    simp only [energy, eq, sum_add_distrib, sum_ite_eq', (mem_listed hf).mpr ha,
      (mem_listed hf).mpr hb, if_true]
  unfold z at hd
  nlinarith [sq_nonneg (x a - x b)]

set_option maxHeartbeats 4000000 in
/-- One rule for all finite forests and all continuous objectives supported by the record. -/
theorem chooser {A : Type} :
    let P := A → ℝ
    ∃ pick : View A → (P → ℝ) → P,
    ∀ {D X : Type} [Fintype D] (name : D → A) (_hn : Function.Injective name)
      (H : ℕ) (own : D → X) (par : X → Option D) (dep : X → ℕ)
      (_hmenu : ∀ x, ∃ e, own e = x) (_hdep : ∀ x, dep x < H)
      (_hpar : ∀ x e, par x = some e → dep (own e) < dep x)
      (R : Set X) (_closed : ∀ x ∈ R, ∀ e, par x = some e → own e ∈ R),
    let menu := fun x => univ.filter (fun e => own e = x)
    let base := fun (q : D → ℝ) x => (par x).elim (1:ℝ) q
    let U : Set (D → ℝ) := {q | (∀ e, 0 ≤ q e) ∧ ∀ x, ∑ e ∈ menu x, q e = base q x}
    let B := (fun x => ((par x).map name,(menu x).image name)) '' R
    ∀ f : (D → ℝ) → ℝ, ContinuousOn f U →
      (∀ u v : D → ℝ, (∀ e, own e ∈ R → u e = v e) → f u = f v) →
      let obj := fun x : P => f (fun d => x (name d))
      let v := pick B obj
      Best B obj v ∧
      ∃ u ∈ U, IsMinOn f U u ∧
        (∀ e, own e ∈ R → u e = v (name e)) ∧
        ∀ e, own e ∉ R → u e = base u (own e) / (menu (own e)).card := by
  intro P
  have choice (B : View A) (f : P → ℝ) :
      ∃ x : P, (∃ u, Best B f u) → Best B f x := by
    by_cases h : ∃ u, Best B f u
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose pick works using choice
  refine ⟨pick, ?_⟩
  intro D X _ name hn H own par dep hmenu hdep hpar R closed menu base U B f cont support obj v
  let L := D → ℝ
  have mem (x e) : e ∈ menu x ↔ own e = x := by simp [menu]
  have size (x) : 0 < ((menu x).card:ℝ) := by
    obtain ⟨e,he⟩ := hmenu x
    exact_mod_cast card_pos.mpr (show (menu x).Nonempty from ⟨e,(mem x e).mpr he⟩)
  have lift (S : Set X) (cl : ∀ x ∈ S, ∀ e, par x = some e → own e ∈ S)
      (v : L) (nv : ∀ e, 0 ≤ v e) (hv : ∀ x ∈ S, ∑ e ∈ menu x, v e = base v x) :
      ∃ u ∈ U, (∀ e, own e ∈ S → u e = v e) ∧
         ∀ e, own e ∉ S → u e = base u (own e) / (menu (own e)).card := by
    have build (n : ℕ) : ∃ u : L, (∀ e, 0 ≤ u e) ∧ (∀ e, own e ∈ S → u e = v e) ∧
        ∀ x, dep x < n → (∑ e ∈ menu x, u e) = base u x ∧
          (x ∉ S → ∀ e ∈ menu x, u e = base u x / (menu x).card) := by
      induction n with
      | zero => exact ⟨v,nv,fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ n ih =>
        obtain ⟨u,nu,agree,old⟩ := ih
        let w := fun e => if dep (own e) = n ∧ own e ∉ S then
          base u (own e) / (menu (own e)).card else u e
        have prior (x) (hx : dep x ≤ n) : base w x = base u x := by
          unfold base
          cases h : par x with
          | none => rfl
          | some e => exact if_neg (fun eq => ((hpar x e h).trans_le hx).ne eq.1)
        have keep (e) (he : own e ∈ S) : w e = v e := by simp only [w,he,not_true_eq_false,
          and_false,if_false,agree e he]
        refine ⟨w,?_,keep,?_⟩
        · intro e
          unfold w
          split
          · apply div_nonneg _ (size _).le
            unfold base
            cases par (own e) with
            | none => exact zero_le_one
            | some a => exact nu a
          · exact nu e
        intro x hx
        have le := Nat.le_of_lt_succ hx
        by_cases xs : x ∈ S
        · have eq : base w x = base v x := by
            unfold base
            cases h : par x with
            | none => rfl
            | some e => exact keep e (cl x xs e h)
          refine ⟨?_,fun no => (no xs).elim⟩
          rw [eq,← hv x xs]
          exact sum_congr rfl fun e he => keep e (by rwa [(mem x e).mp he])
        rw [prior x le]
        have eq (e) (he : e ∈ menu x) : w e = base u x / (menu x).card := by
          rcases le.eq_or_lt with hn | lt
          · simp only [w,(mem x e).mp he,hn,xs,not_false_eq_true,and_self,if_true]
          · have pr : w e = u e := if_neg fun h => lt.ne ((mem x e).mp he ▸ h.1)
            rw [pr]
            exact (old x lt).2 xs e he
        refine ⟨?_,fun _ => eq⟩
        rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (size x).ne']
    obtain ⟨u,nu,agree,flow⟩ := build H
    exact ⟨u,⟨nu,fun x => (flow x (hdep x)).1⟩,agree,fun e he =>
      (flow (own e) (hdep _)).2 he e ((mem _ _).mpr rfl)⟩
  have compact : IsCompact U := by
    have bounded (e : D) : ∀ u ∈ U, u e ≤ 1 := by
      induction e using WellFounded.induction (measure (fun a => dep (own a))).wf with
      | h e ih =>
        intro u hu
        have le : u e ≤ ∑ j ∈ menu (own e), u j :=
          single_le_sum (fun a _ => hu.1 a) ((mem _ _).mpr rfl)
        rw [hu.2] at le
        refine le.trans ?_
        unfold base
        cases h : par (own e) with
        | none => exact le_rfl
        | some a => exact ih a (hpar _ _ h) u hu
    have cb (x) : Continuous (fun u => base u x) := by
      unfold base
      cases par x with
      | none => exact continuous_const
      | some e => exact continuous_apply e
    have cu : IsClosed U := by
      unfold U
      simp only [Set.ofPred_and,Set.ofPred_forall]
      exact (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
        (isClosed_iInter fun x => isClosed_eq
          (continuous_finsetSum _ (fun e _ => continuous_apply e)) (cb x))
    exact (isCompact_Icc (a := (0 : D → ℝ)) (b := (1 : D → ℝ))).of_isClosed_subset
      cu (fun u hu => ⟨hu.1,fun e => bounded e u hu⟩)
  obtain ⟨u,hu,_⟩ := lift ∅ (by simp) 0 (fun _ => le_rfl) (by simp)
  obtain ⟨y,hy,minY⟩ := compact.exists_isMinOn ⟨u,hu⟩ cont
  let pack := fun (q : L) (a : A) => ∑ e ∈ univ.filter (fun d => name d = a), q e
  have point (q e) : pack q (name e) = q e := by
    have eq : univ.filter (fun d => name d = name e) = {e} := by
      ext d
      simp only [mem_filter,mem_univ,true_and,mem_singleton,hn.eq_iff]
    simp only [pack,eq,sum_singleton]
  have sub (q : L) : (fun d => pack q (name d)) = q := funext (point q)
  have reduce (x : X) (w : P) :
      ((∑ e ∈ (menu x).image name, w e) = ((par x).map name).elim (1:ℝ) w) ↔
      (∑ e ∈ menu x, w (name e)) = base (fun d => w (name d)) x := by
    rw [sum_image hn.injOn]
    unfold base
    cases par x <;> rfl
  have projects (q) (hq : q ∈ U) : pack q ∈ visible B := by
    refine ⟨fun _ => sum_nonneg (fun e _ => hq.1 e),?_⟩
    rintro _ ⟨x,_,rfl⟩
    apply (reduce x (pack q)).mpr
    simp only [point, hq.2]
  have extend (w) (hw : w ∈ visible B) :
      ∃ u ∈ U, (∀ e, own e ∈ R → u e = w (name e)) ∧
        ∀ e, own e ∉ R → u e = base u (own e) / (menu (own e)).card :=
    lift R closed (fun d => w (name d)) (fun e => hw.1 _) (fun x hx =>
      (reduce x w).mp (hw.2 _ ⟨x,hx,rfl⟩))
  have packeq (q) : obj (pack q) = f q := by unfold obj; rw [sub]
  have best : IsMinOn obj (visible B) (pack y) := by
    intro w hw
    obtain ⟨u,hu,eq,_⟩ := extend w hw
    change obj (pack y) ≤ obj w
    rw [packeq]
    exact (show f y ≤ f u from minY hu).trans_eq (support _ _ eq)

  have finite : (names B).Finite := by
    apply (Set.finite_range name).subset
    rintro i ⟨_, ⟨x, _hx, rfl⟩, hi⟩
    obtain ⟨d, _, hd⟩ := mem_image.mp hi
    exact ⟨d, hd⟩
  let minimizers := {q ∈ U | f q ≤ f y}
  have cm : IsCompact minimizers := compact.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed compact.isClosed (isClosed_Iic (a := f y)))
    Set.inter_subset_left
  have cp : Continuous pack := by
    unfold pack
    fun_prop
  obtain ⟨w, hw, least⟩ := cm.exists_isMinOn ⟨y, hy, le_rfl⟩
    ((continuous_energy B).comp cp).continuousOn
  have good : Best B obj v := by
    refine works _ obj ⟨pack w, projects w hw.1, ?_, ?_⟩
    · intro p hp
      exact (packeq w).trans_le (hw.2.trans ((packeq y).symm.trans_le (best hp)))
    · intro p hp hop
      obtain ⟨u, hu, eq, _⟩ := extend p hp
      have hrel : f u = obj p := support _ _ eq
      have hopt : f u ≤ f y := hrel.trans_le ((hop (projects y hy)).trans_eq (packeq y))
      have hsame : energy B (pack u) = energy B p := by
        apply energy_eq finite
        rintro a ⟨_, ⟨x, hx, rfl⟩, ha⟩
        obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
        rw [point, eq d (by rw [(mem _ _).mp hd]; exact hx)]
      exact (least (show u ∈ minimizers from ⟨hu, hopt⟩)).trans_eq hsame
  obtain ⟨z,hz,agree,rest⟩ := extend v good.1
  refine ⟨good,z,hz,?_,agree,rest⟩
  intro b hb
  have eq : f z = obj v := support _ _ agree
  change f z ≤ f b
  rw [eq,← packeq b]
  exact good.2.1 (projects b hb)

end
end AdaptiveFTRL.Named
