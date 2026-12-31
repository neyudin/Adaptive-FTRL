import AdaptiveFTRL.Chain

/-!
# Projecting all visit counters onto terminal actions

The terminal loss and count arrays suffice to state the lower bound if the other
descendant rates are predictable. Here they are computed from the actual history.
-/

namespace AdaptiveFTRL.Chain.Rule

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {n b T : ℕ} (r : Rule n b)

abbrev Terminal (n b : ℕ) := (End n b → ℝ) × (End n b → ℝ)

def inputs (t : ℕ) (x : Prefix T n b) := (r.simulate x t).other
def padding (t : ℕ) (x : Prefix T n b) := (r.simulate x t).padRate r.η

lemma padding_nn (t : ℕ) (x : Prefix T n b) :
    0 ≤ r.padding t x := Counts.padRate_nonneg (r.valid x t) r.he

def terminalRate (t : ℕ) (x : Prefix T n b) (s : Terminal n b) (h : ℕ) :=
  (1 + max (r.inputs t x h) ((s.1 none+s.1 (terminalExit b r.hn))/2)) / r.η

def decision (t : ℕ) (x : Prefix T n b) (s : Terminal n b) :=
  r.choose s.2 (r.terminalRate t x s) (r.padding t x)

def transition (t : ℕ) (x : Prefix T n b) (e : End n b) (s : Terminal n b) : Terminal n b :=
  let q := mass (r.decision t x s)
  ((fun k => s.1 k + if e = k then 1 / (q k + r.γ/(1+s.1 k)) else 0),
   (fun k => s.2 k + if e = k then (if k = none then 0 else r.Δ) / (q k + r.γ/(1+s.1 k)) else 0))

def projected (t : ℕ) (x : Tape T n b) :=
  Nat.rec (motive := fun _ => Terminal n b) (0,0)
    (fun k s => r.transition k (take x k) (draw x k) s) t

lemma project (x : Tape T n b) (t : ℕ) (ht : t ≤ T) :
    r.projected t x = ((r.state x t).leaf,(r.state x t).loss) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change r.transition t (take x t) (draw x t) (r.projected t x) = _
    rw [ih (by omega),r.step x (by omega)]
    rfl

def reduced (t : ℕ) (x : Tape T n b) := mass (r.decision t (take x t) (r.projected t x))

lemma decision_eq (x : Tape T n b) {t : ℕ} (ht : t ≤ T) :
    r.reduced t x = mass (r.play x t) := by
  unfold reduced
  rw [r.project x t ht]
  rfl

def product (x : Tape T n b) := ∏ t ∈ range T, r.reduced t x (draw x t)

def exploit (x : Tape T n b) :=
  r.Δ * (1 - (∑ t ∈ range T, r.reduced t x none)/T)
    - sInf (Set.range fun p : Policy n b ↦ r.Δ * (1 - mass p none))

theorem product_eq (x : Tape T n b) : r.product x = r.weight x :=
  prod_congr rfl fun _ ht ↦ congrFun (r.decision_eq x (mem_range.mp ht).le) _

theorem exploit_eq (x : Tape T n b) : r.exploit x = r.gap x := by
  unfold exploit gap
  rw [show ∑ t ∈ range T, r.reduced t x none = ∑ t ∈ range T, mass (r.play x t) none from
    sum_congr rfl fun _ ht ↦ congrFun (r.decision_eq x (mem_range.mp ht).le) _]

end
end AdaptiveFTRL.Chain.Rule
