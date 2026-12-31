import Mathlib

/-!
# Continue-or-exit games

There are `n + 1` stages and `b` extra actions at the final menu following an
immediate exit. Time starts at zero. A terminal observation determines the entire
path. Every forced action after the exit at stage `h < n` has the same reach and
observation indicator as that exit, until the possible split at the padded menu.
Thus one counter per exit suffices for all of its forced successors.
-/

namespace AdaptiveFTRL.Chain

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {n b T : ℕ}

abbrev Pad (b : ℕ) := Fin (1+b)
abbrev Policy (n b : ℕ) := (Fin (n+1) → Set.Icc (0:ℝ) 1) × ↥(stdSimplex ℝ (Pad b))
abbrev End (n b : ℕ) := Option (Pad b ⊕ Fin n)
abbrev Tape (T n b : ℕ) := Fin T → End n b
abbrev Prefix (T n b : ℕ) := Fin T → Option (End n b)

def prob (p : Policy n b) (h : ℕ) :=
  if hh : h < n+1 then (p.1 ⟨h,hh⟩).val else (1:ℝ)

def share (p : Policy n b) (j : Pad b) := p.2.val j

def reached (p : Policy n b) (h : ℕ) := ∏ a ∈ range h, prob p a

def quit (p : Policy n b) (h : ℕ) := reached p h * (1 - prob p h)

def mass (p : Policy n b) (e : End n b) : ℝ :=
  e.elim (reached p (n+1)) (Sum.elim (fun j => (1-prob p 0)*share p j)
    (fun l : Fin n => quit p (l.val+1)))

def terminalExit (b : ℕ) (hn : 1 ≤ n) : End n b :=
  some (.inr ⟨n-1,Nat.sub_lt hn Nat.one_pos⟩)

def whenExit (e : End n b) :=
  e.elim (n+1) (Sum.elim (fun _ ↦ 0) (fun l : Fin n ↦ l.val+1))

lemma prob_mem (p : Policy n b) (h : ℕ) : prob p h ∈ Set.Icc (0:ℝ) 1 := by
  unfold prob
  split
  · exact (p.1 ⟨h,by assumption⟩).property
  · simp

lemma reached_nn (p : Policy n b) (h : ℕ) : 0 ≤ reached p h :=
  prod_nonneg fun j _ ↦ (prob_mem p j).1

lemma quit_nn (p : Policy n b) (h : ℕ) : 0 ≤ quit p h :=
  mul_nonneg (reached_nn _ _) (sub_nonneg.mpr (prob_mem p h).2)

lemma mass_nn (p : Policy n b) (e : End n b) : 0 ≤ mass p e := by
  rcases e with _ | (j|l)
  · exact reached_nn p _
  · exact mul_nonneg (sub_nonneg.mpr (prob_mem p _).2) (p.2.property.1 j)
  · exact quit_nn p _

def objective (L : End n b → ℝ) (β : ℕ → ℝ) (w : ℝ) (p : Policy n b) :=
  (∑ e, mass p e * L e) +
    (1-prob p 0) * w * (∑ j, share p j * log (Fintype.card (Pad b)*share p j)) +
    (∑ h ∈ range (n+1), reached p h * β h *
      (prob p h * log (2*prob p h) + (1-prob p h)*log (2*(1-prob p h))))

abbrev Selector (n b : ℕ) := (End n b → ℝ) → (ℕ → ℝ) → ℝ → Policy n b

def Best (a : Selector n b) := ∀ L β w p, objective L β w (a L β w) ≤ objective L β w p

structure Counts (n b : ℕ) where
  leaf : End n b → ℝ
  loss : End n b → ℝ
  stay : ℕ → ℝ
  exit : ℕ → ℝ

namespace Counts

def start (n b : ℕ) : Counts n b := ⟨0,0,0,0⟩

def Nonneg (s : Counts n b) :=
  (∀ e, 0 ≤ s.leaf e) ∧ (∀ h, 0 ≤ s.stay h) ∧ (∀ h, 0 ≤ s.exit h)

def padded (s : Counts n b) := (∑ j : Pad b, s.leaf (some (.inl j))) / Fintype.card (Pad b)

def pair (s : Counts n b) (hn : 1 ≤ n) := (s.leaf none + s.leaf (terminalExit b hn))/2

def binary (s : Counts n b) (h : ℕ) := (s.stay h + s.exit h)/2

/-- Besides the last binary pair, the descendants are earlier decision menus, forced
continuations after the intervening exits, and the padded menu for the first decision. -/
def others (s : Counts n b) (h : ℕ) :=
  insert (if h = 0 then s.padded else 0)
    ((Ico h n).image (fun j ↦ max (s.binary j) (s.exit j)))

def other (s : Counts n b) (h : ℕ) :=
  (s.others h).max' (by unfold others; exact insert_nonempty _ _)

def rate (s : Counts n b) (hn : 1 ≤ n) (η : ℝ) (h : ℕ) :=
  (1 + max (s.other h) (s.pair hn))/η

def padRate (s : Counts n b) (η : ℝ) := (1 + s.padded)/η

lemma padded_nonneg {s : Counts n b} (hs : s.Nonneg) : 0 ≤ s.padded :=
  div_nonneg (sum_nonneg fun _ _ ↦ hs.1 _) (Nat.cast_nonneg _)

lemma padRate_nonneg {s : Counts n b} (hs : s.Nonneg) {η : ℝ} (he : 0 < η) :
    0 ≤ s.padRate η := div_nonneg (add_nonneg zero_le_one (padded_nonneg hs)) he.le

lemma maximum_iff {s : Counts n b} (hs : s.Nonneg) (hn : 1 ≤ n) (h : ℕ) (y : ℝ) :
    max (s.other h) (s.pair hn) ≤ y ↔
      s.pair hn ≤ y ∧ (h = 0 → s.padded ≤ y) ∧
      ∀ j, h ≤ j → j < n → s.binary j ≤ y ∧ s.exit j ≤ y := by
  have pair_nn : 0 ≤ s.pair hn := div_nonneg (add_nonneg (hs.1 _) (hs.1 _)) (by norm_num)
  rw [max_le_iff,other,Finset.max'_le_iff]
  simp only [others,forall_mem_insert,forall_mem_image,mem_Ico,max_le_iff,and_imp]
  split <;> grind


/-- A terminal observation identifies all earlier decisions. -/
def update (s : Counts n b) (γ Δ : ℝ) (p : Policy n b) (e : End n b) : Counts n b where
  leaf := fun k ↦ s.leaf k + if e = k then 1 / (mass p k + γ/(1+s.leaf k)) else 0
  loss := fun k ↦ s.loss k +
    if e = k then (if k = none then 0 else Δ) / (mass p k + γ/(1+s.leaf k)) else 0
  stay := fun h ↦ s.stay h +
    if h < n ∧ h < whenExit e then 1 / (reached p (h+1) + γ/(1+s.stay h)) else 0
  exit := fun h ↦ s.exit h +
    if h < n ∧ h = whenExit e then 1 / (quit p h + γ/(1+s.exit h)) else 0

lemma update_nonneg {s : Counts n b} (hs : s.Nonneg) {γ : ℝ} (hg : 0 < γ)
    (Δ : ℝ) (p : Policy n b) (e : End n b) : (s.update γ Δ p e).Nonneg := by
  refine ⟨fun k ↦ add_nonneg (hs.1 k) ?_, fun h ↦ add_nonneg (hs.2.1 h) ?_,
    fun h ↦ add_nonneg (hs.2.2 h) ?_⟩
  · have := mass_nn p k
    have := hs.1 k
    split <;> positivity
  · have := reached_nn p (h+1)
    have := hs.2.1 h
    split <;> positivity
  · have := quit_nn p h
    have := hs.2.2 h
    split <;> positivity

theorem forced_exit (s : Counts n b) (γ Δ : ℝ) (p : Policy n b) (e : End n b)
    {h : ℕ} (hh : h < n) :
    (s.update γ Δ p e).exit h = s.exit h +
      if h = whenExit e then 1 / (quit p h + γ / (1+s.exit h)) else 0 := by
  simp [update,hh]

end Counts

structure Rule (n b : ℕ) where
  hn : 1 ≤ n
  η : ℝ
  γ : ℝ
  Δ : ℝ
  he : 0 < η
  hg : 0 < γ
  hd : 0 < Δ
  choose : Selector n b
  best : Best choose

def take (x : Tape T n b) (t : ℕ) : Prefix T n b :=
  fun j ↦ if j.val < t then some (x j) else none

def draw (x : Tape T n b) (t : ℕ) :=
  if ht : t < T then x ⟨t,ht⟩ else none

namespace Rule
variable (r : Rule n b)

def select (s : Counts n b) := r.choose s.loss (s.rate r.hn r.η) (s.padRate r.η)

def simulate (x : Prefix T n b) : ℕ → Counts n b
  | 0 => Counts.start n b
  | t+1 =>
    let s := simulate x t
    if ht : t < T then
      match x ⟨t,ht⟩ with
      | none => s
      | some e => s.update r.γ r.Δ (r.select s) e
    else s

lemma valid (x : Prefix T n b) (t : ℕ) : (r.simulate x t).Nonneg := by
  induction t with
  | zero => simp [simulate,Counts.Nonneg,Counts.start]
  | succ t ih =>
    rw [simulate]
    split
    · split
      · exact ih
      · exact Counts.update_nonneg ih r.hg _ _ _
    · exact ih

lemma predictable {x y : Prefix T n b} {t : ℕ} (same : ∀ j, j.val < t → x j = y j) :
    r.simulate x t = r.simulate y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [simulate]
    rw [ih fun j hj ↦ same j (by omega)]
    split
    · rw [same _ (Nat.lt_succ_self t)]
    · rfl

def state (x : Tape T n b) (t : ℕ) := r.simulate (take x t) t
def play (x : Tape T n b) (t : ℕ) := r.select (r.state x t)
def weight (x : Tape T n b) := ∏ t ∈ range T, mass (r.play x t) (draw x t)
def gap (x : Tape T n b) := r.Δ * (1 - (∑ t ∈ range T, mass (r.play x t) none)/T)
  - sInf (Set.range fun p : Policy n b ↦ r.Δ * (1 - mass p none))

theorem step (x : Tape T n b) {t : ℕ} (ht : t < T) :
    r.state x (t+1) = (r.state x t).update r.γ r.Δ (r.play x t) (draw x t) := by
  have e : r.simulate (take x (t+1)) t = r.state x t :=
    r.predictable (fun j hj ↦ by simp [take,hj,show j.val < t+1 by omega])
  rw [state,simulate]
  rw [e,dif_pos ht]
  simp only [take,Nat.lt_succ_self,ite_true,draw,dif_pos ht,play]

lemma terminal_holds (x : Tape T n b) {t : ℕ} (ht : t ≤ T) {j : Fin n}
    (hj : j.val+1 < n) :
    (r.state x t).leaf (some (.inr j)) = (r.state x t).exit (j.val+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (by omega)
    rw [r.step x (by omega)]
    have act : draw x t = some (.inr j) ↔ j.val+1 = whenExit (draw x t) := by
      rcases draw x t with _ | (z|i)
      · simp [whenExit]; omega
      · simp [whenExit]
      · simp [whenExit,Fin.ext_iff,eq_comm]
    simp only [Counts.update,prev,act,hj,true_and]
    rfl

end Rule
end
end AdaptiveFTRL.Chain
