import AdaptiveFTRL.Transcript
import AdaptiveFTRL.Foundations.NamedRecord
import AdaptiveFTRL.Foundations.SupportTransfer
import AdaptiveFTRL.Foundations.PrivateRisk

/-!
# One private strategy pair for the whole class

An optimal extension of each private history is convenient for analyzing a fixed game.
To use it in a minimax upper bound, the rule must be fixed before the tree is given. We
construct a single response to every named query. The map is also defined on inconsistent
histories. Only its values on the support can affect the risk.
-/

namespace AdaptiveFTRL.Learning

open Finset Real MeasureTheory GameTree
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000

def Uniform (H : ℕ) (terminal pool : Bool) (allowed : DepthProfile H → Prop)
    (ε δ : ℝ) (T m : ℕ) (κ : ℝ) (K : Fin 2 → ℕ)
    (active : (i : Fin 2) → Fin (K i) → Fin H) :=
  ∀ {N : Type} {X D : Bool → Type} [∀ i, Fintype (D i)] (g : GameTree N X D H)
    (l : g.Labels) (name : ∀ i, D i → Name), (∀ i, Function.Injective (name i)) →
    (terminal = true → g.Terminal) → allowed (l.profile pool) →
    ∃ s : g.Selection K, s.atStage = active ∧
      ∃ r : s.Run l pool name T m δ κ, r.accurate ε

variable {H T m : ℕ} {terminal pool : Bool} {allowed : DepthProfile H → Prop}
variable {ε δ κ : ℝ} {K : Fin 2 → ℕ} {active : (i : Fin 2) → Fin (K i) → Fin H}

theorem Uniform.private_rule (universal : Uniform H terminal pool allowed ε δ T m κ K active)
    (hH : 0 < H) (hT : 0 < T) : PrivateOK H terminal pool allowed ε δ T := by
  let I := confidence m T δ
  let select := selector Name
  let Obs := Observation H
  let Request := Fin 2 × ℕ × (Fin T → Option Obs)
  let data := fun (r : Request) (s : ℕ) =>
    if h : s < T then (r.2.2 ⟨s,h⟩).getD (fun _ => (∅,(0,0),0)) else fun _ => (∅,(0,0),0)
  let previous := fun r s (j : Fin H) =>
    if j.val=0 then none else some (data r s ⟨j.val-1, by omega⟩).2.1
  let last := fun r s => Nat.rec (motive := fun _ => Option Name) none
    (fun j old => if hj : j < H then
      if 2 ≤ (data r s ⟨j,hj⟩).1.card then some (data r s ⟨j,hj⟩).2.1 else old
      else old)
  let given := fun r t => {p | ∃ s < t, ∃ j : Fin H, p = (previous r s j,(data r s j).1)}
  let named := fun (r : Request) s (h : Fin (K r.1)) =>
    if pool then last r s ((active r.1 h).val+1) else some (data r s (active r.1 h)).2.1
  let losses := fun (r : Request) s (h : Fin (K r.1)) => (data r s (active r.1 h)).2.2
  let P := fun (r : Request) (q : Query) (v : ℝ) =>
    r.2.1 ≤ T ∧ Reply T r.2.1 (K r.1) I κ select (given r) (named r) (losses r) q v
  have single : ∀ r q x y, P r q x → P r q y → x = y := by
    intro r q x y hx hy
    exact unique_reply T r.2.1 (K r.1) hx.1 I κ select (given r) (named r) (losses r) q x y hx.2 hy.2
  obtain ⟨move,mass,guarantee⟩ := Foundations.SupportTransfer.result H P single
  let idx := fun b : Bool => if b then (1:Fin 2) else 0
  have back (i : Fin 2) : idx (i==1) = i := by fin_cases i <;> rfl
  refine ⟨Unit,inferInstance,Measure.dirac (),fun i _ t σ => move (idx i,t,σ),
    fun i _ x => mass (idx i,T,fun j => some (x j)),inferInstance,?_⟩
  intro N nodes up X D ft own obs act par dep hmenu hdep hpar hprev hlegal hrec cost hloss
    complement name hinj leaf₀ timed menu base U A mark sizes valid _hasKernel Z Tape Past past
    χ prob reward pay gap record ancestors query strategy ans
  let ctrl := fun i => guarantee (own i) (par i) (dep i) (name i) (hmenu i) (hdep i) (hpar i) (hinj i)
  have nn (t : ℕ) (σ : Past) (i : Bool) (e : D i) : 0 ≤ strategy () t σ i e :=
    (ctrl i (idx i,t,fun j => (σ j).map (record i))).1 e
  have total (t : ℕ) (σ : Past) (i : Bool) (a : X i) : ∑ e ∈ menu i a, strategy () t σ i e = 1 :=
    (ctrl i (idx i,t,fun j => (σ j).map (record i))).2.1 a
  refine ⟨fun _ => nn,fun _ => total,
    fun i _ x => (ctrl i (idx i,T,fun j => some (record i (x j)))).2.2.1,?_⟩
  intro c hc pathProb w risk
  let g : GameTree N X D H :=
    ⟨hH,nodes,up,own,obs,act,par,dep,hmenu,hdep,hpar,hprev,hlegal,hrec,
      c,hc.1,hc.2.1,hc.2.2,cost,hloss,complement,leaf₀⟩
  let l := g.labeling
  let L := l.last
  have fixed : terminal = true → g.Terminal := by
    intro ht j hj
    let k : Fin H := ⟨j,by omega⟩
    exact ⟨cost true (g.node k leaf₀),fun x hx ↦
      timed ht j k.isLt hj x hx _ (g.node_mem k leaf₀)⟩
  obtain ⟨s,actives,a,ok⟩ := universal g l name hinj fixed (sizes L l.rule l.mass)
  let p := joint a.u
  have feas (i t) (ht : t < T) (σ : Past) : p i t σ ∈ U i :=
    a.localRules.feasible i t ht.le σ
  have accuracy := a.direct_risk ok
  let avg := fun i (x : Tape) => ∑ t : Fin T, (T:ℝ)⁻¹ • p i t.val (past t.val x)
  let wt := fun x : Tape => ∏ t : Fin T,
    prob c (p false t.val (past t.val x)) (p true t.val (past t.val x)) (x t)
  let play := fun i (u : D i → ℝ) e =>
    if base i u (own i e) = 0 then 1 / ((menu i (own i e)).card:ℝ) else u e / base i u (own i e)
  let chosen := fun i (x : Tape) R => if R < T then p i R (past R x) else avg i x
  let request := fun i (x : Tape) R => (idx i,R,fun j => (past R x j).map (record i))
  have witness (x : Tape) (_hx : 0 < wt x) (R : ℕ) (hr : R ≤ T) (i : Fin 2)
      (e : D (i==1)) : P (request (i==1) x R) (query (i==1) e) (play (i==1) (chosen (i==1) x R) e) := by
    let j := i==1
    let r : Request := (i,R,fun l => (past R x l).map (record j))
    have req : request j x R = r := by unfold request r j; rw [back]
    rw [req]
    let draw := fun t => if h : t < T then x ⟨t,h⟩ else leaf₀
    have readOK (s) (hs : s < R) (l : Fin H) : data r s l = record j (draw s) l := by
      have st := hs.trans_le hr
      simp only [data,r,dif_pos st,past,hs,ite_true,Option.map_some,Option.getD_some,draw]
    have recorded (b : ℕ) (hs : b < R) (z : Fin H) :
        data r b z = (visible (menu j (own j (act j ((up^[H-(z.val+1)]) (draw b).val)))) (name j),
          name j (act j ((up^[H-(z.val+1)]) (draw b).val)), cost j ((up^[H-(z.val+1)]) (draw b).val)) := by
      rw [visible_eq]
      exact readOK b hs z
    obtain ⟨closed,seen,forms,labels,values⟩ :=
      Foundations.NamedRecord.result H (K i) R nodes up (own j) (obs j) (act j) (par j) (cost j) (name j) (hinj j) hprev
        (fun t ht y hy => hlegal t ht y hy j) (fun t ht y hy => hrec t ht y hy j)
        (L j) pool (active i) draw (data r) (l.rule j) recorded
    obtain ⟨n,follow⟩ := a.transcript i x R hr
    let E := ∀ b, Option (D b)
    let key := fun a => if pool then L j a else some a
    let recSet := fun t => {u | ∃ s < t, ∃ l : Fin H, u = own j (act j ((up^[H-(l.val+1)]) (draw s).val))}
    let path := fun s h => (up^[H-((active i h).val+1)]) (draw s).val
    let plans := fun t => p j t (past t x)
    refine ⟨hr,D j,X j,E,inferInstance,inferInstance,own j,par j,dep j,name j,mark j,
      (fun a => a j),recSet,(fun s h => key (act j (path s h))),(fun s h => cost j (path s h)),
      plans,n,e,hpar j,hinj j,?_,closed,seen,?_,forms,labels,values,rfl,?_⟩
    · intro b
      simp [mark]
    · unfold path
      rw [← actives]
      exact follow
    · change play j (chosen j x R) e =
        play j (if R < T then plans R else
          if R = 0 then plans 0 else ∑ t : Fin R, (R:ℝ)⁻¹ • plans t.val) e
      by_cases lt : R < T
      · rw [if_pos lt]
        simp only [chosen,lt,ite_true,plans]
      · have eq : R = T := by omega
        subst R
        simp only [chosen,lt_self_iff_false,ite_false,Nat.ne_of_gt hT,avg,plans]
  have agree (x : Tape) (hx : 0 < wt x) (R : ℕ) (hr : R ≤ T) (i : Bool) :
      ∀ e, move (request i x R) (query i e) = play i (chosen i x R) e ∧
        mass (request i x R) (query i e) = chosen i x R e := by
    have mem : chosen i x R ∈ U i := by
      unfold chosen
      split
      · exact feas i _ ‹R < T› _
      · have hw : 0 < a.direct x := hx
        rw [a.direct_eq] at hw
        exact a.average_feasible ⟨x,hw⟩ i
    apply (ctrl i (request i x R)).2.2.2 _ mem
    cases i
    · exact witness x hx R hr 0
    · exact witness x hx R hr 1
  have bound : risk () ≤ δ := by
    apply Foundations.PrivateRisk.result H hH nodes up X D own obs act par dep hmenu hdep hpar hprev hlegal hrec
      c hc.1 hc.2.1 hc.2.2 leaf₀ T ε δ (gap c) p feas accuracy (strategy ()) (fun i => ans i ()) nn total
    · intro x hx t ht i e
      have a := (agree x hx t ht.le i e).1
      rw [show chosen i x t = p i t (past t x) from if_pos ht] at a
      exact a
    · intro i x hx
      funext e
      have a := (agree x hx T le_rfl i e).2
      have lastReq : request i x T = (idx i,T,fun j => some (record i (x j))) := by
        unfold request past
        simp only [Fin.isLt,ite_true,Option.map_some]
      rw [lastReq,show chosen i x T = avg i x from if_neg (lt_irrefl _)] at a
      exact a
  have eq : risk = fun _ => risk () := by funext s; cases s; rfl
  rw [eq]
  refine ⟨integrable_const _,?_⟩
  rw [integral_const,probReal_univ,one_smul]
  exact bound

end
end AdaptiveFTRL.Learning
