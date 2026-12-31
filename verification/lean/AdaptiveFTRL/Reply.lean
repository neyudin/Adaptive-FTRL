import AdaptiveFTRL.Invariance
import AdaptiveFTRL.Foundations.QueryPath

/-!
# A single behavioral response across different games

The rule receives a named query and the player's previous menus, actions and costs. All
completions consistent with this request and the reach-balanced rule give the same response.
For the final request the response is the behavior of the average realization plan.
-/

namespace AdaptiveFTRL.Learning

open Finset Real MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

abbrev Name := ℕ × ℕ
abbrev Query := ℕ → Option (Finset Name × Name)
abbrev Observation (H : ℕ) := Fin H → Finset Name × Name × ℝ
abbrev Select := Named.View Name → ((Name → ℝ) → ℝ) → Name → ℝ

def visible {A D : Type} (s : Finset D) (name : D → A) := s.image name

lemma visible_eq {D : Type} (s : Finset D) (name : D → Name) : visible s name = s.image name := by
  unfold visible
  congr 1
  exact Subsingleton.elim _ _

def follows {D X E : Type} [Fintype D] [Fintype E] (T R K : ℕ) (I κ : ℝ)
    (select : Select) (own : D → X) (par : X → Option D) (name : D → Name)
    (key : E → Option D) (recSet : ℕ → Set X) (a : ℕ → Fin K → E) (z : ℕ → Fin K → ℝ)
    (plans : ℕ → D → ℝ) (n : ℕ → Fin K × E → ℝ) :=
  let menu := fun x => univ.filter (fun d => own d = x)
  let base := fun (p : D → ℝ) x => (par x).elim (1:ℝ) p
  let form := fun x => ((par x).map name,visible (menu x) name)
  let info := fun t => form '' (recSet t)
  let q := fun t (d : Fin K × E) => (key d.2).elim (1:ℝ) (plans t)
  let shift : ℝ := 4 * I / (9 * T)
  let k := fun h t => ((range t).image fun s => a s h).card
  let scale := fun h t => √((1+(k h t:ℝ))/T)
  let g := fun t (d : Fin K × E) => offset I κ (scale d.1 t) (n t d)
  let inc := fun t (d : Fin K × E) =>
    if a t d.1 = d.2 then 1/(q t d + g t d) else 0
  let est := fun t (d : Fin K × E) =>
    z t d.1 * inc t d
  let B := fun x y : ℝ => (x+shift)*(log (x+shift) - log (y+shift)) - x+y
  let weight := fun t (d : Fin K × E) =>
    AdaptiveFTRL.weight (scale d.1 t) (n t d)
  let sparse := fun t (x : (ℕ × ℕ) → ℝ) => ∑ s ∈ range t, ∑ d : Fin K × E
      with ∃ j < s+1, a j d.1 = d.2,
    let y := (key d.2).elim (1:ℝ) (fun u => x (name u))
    y * est s d + (weight (s+1) d-weight s d)*B y (q s d)
  (∀ d, n 0 d = 0) ∧
  (∀ t, t < R → ∀ d, n (t+1) d = n t d + inc t d) ∧
  (∀ t, t ≤ R →
    let v := select (info t) (sparse t)
    (∀ d, own d ∈ recSet t → plans t d = v (name d)) ∧
    (∀ d, own d ∉ recSet t →
      plans t d = base (plans t) (own d) / (menu (own d)).card))

def Reply (T R K : ℕ) (I κ : ℝ) (select : Select) (given : ℕ → Named.View Name)
    (named : ℕ → Fin K → Option Name) (loss : ℕ → Fin K → ℝ)
    (path : Query) (ans : ℝ) :=
  ∃ (D X E : Type) (_fd : Fintype D) (_fe : Fintype E)
    (own : D → X) (par : X → Option D) (dep : X → ℕ)
    (name : D → ℕ × ℕ) (tag : Option D → E) (key : E → Option D)
    (recSet : ℕ → Set X) (label : ℕ → Fin K → Option D) (z : ℕ → Fin K → ℝ)
    (plans : ℕ → D → ℝ) (n : ℕ → Fin K × E → ℝ) (e : D),
  let menu := fun x => univ.filter (fun d => own d = x)
  let base := fun (p : D → ℝ) x => (par x).elim (1:ℝ) p
  let form := fun x => ((par x).map name,visible (menu x) name)
  let info := fun t => form '' (recSet t)
  let a := fun t h => tag (label t h)
  let ancestors := Nat.rec (motive := fun _ => D → Option D)
    (fun d => some d) (fun _ prev d => (prev d).bind (fun j => par (own j)))
  let query := fun d t => (ancestors t d).map
    (fun j => ((menu (own j)).image name,name j))
  let avg := if R = 0 then plans 0 else ∑ j : Fin R, (R:ℝ)⁻¹ • plans j.val
  let play := fun (v : D → ℝ) d =>
    if base v (own d) = 0 then 1 / ((menu (own d)).card:ℝ) else v d / base v (own d)
  (∀ x u, par x = some u → dep (own u) < dep x) ∧
  Function.Injective name ∧ (∀ d, key (tag d) = d) ∧
  (∀ t, t ≤ R → ∀ x ∈ recSet t, ∀ d, par x = some d → own d ∈ recSet t) ∧
  (∀ t, t ≤ R → ∀ s < t, ∀ h d, label s h = some d → own d ∈ recSet t) ∧
  follows T R K I κ select own par name key recSet a z plans n ∧
  (∀ t ≤ R, info t = given t) ∧
  (∀ s < R, ∀ h, (label s h).map name = named s h) ∧
  (∀ s < R, ∀ h, z s h = loss s h) ∧
  query e = path ∧ ans = play (if R < T then plans R else avg) e

theorem unique_reply (T R K : ℕ) (hR : R ≤ T) (I κ : ℝ) (select : Select)
    (given : ℕ → Named.View Name) (named : ℕ → Fin K → Option Name)
    (loss : ℕ → Fin K → ℝ) (path : Query) (x y : ℝ)
    (px : Reply T R K I κ select given named loss path x)
    (py : Reply T R K I κ select given named loss path y) : x = y := by
  obtain ⟨DL,XL,EL,fdL,feL,ownL,parL,depL,nameL,tagL,keyL,recSetL,labelL,zL,plansL,nL,eL,hparL,injL,leftL,closedL,seenL,⟨startL,stepL,updateL⟩,recordsL,labelsL,lossesL,pathEqL,resultL⟩ := px
  obtain ⟨DR,XR,ER,fdR,feR,ownR,parR,depR,nameR,tagR,keyR,recSetR,labelR,zR,plansR,nR,eR,hparR,injR,leftR,closedR,seenR,⟨startR,stepR,updateR⟩,recordsR,labelsR,lossesR,pathEqR,resultR⟩ := py
  let D : Bool → Type := Bool.rec (motive := fun _ => Type) DL DR
  let X : Bool → Type := Bool.rec (motive := fun _ => Type) XL XR
  let E : Bool → Type := Bool.rec (motive := fun _ => Type) EL ER
  let fd : ∀ r : Bool, Fintype (D r) :=
    Bool.rec (motive := fun r => Fintype (D r)) fdL fdR
  let fe : ∀ r : Bool, Fintype (E r) :=
    Bool.rec (motive := fun r => Fintype (E r)) feL feR
  let own : ∀ r : Bool, D r → X r :=
    Bool.rec (motive := fun r => D r → X r) ownL ownR
  let par : ∀ r : Bool, X r → Option (D r) :=
    Bool.rec (motive := fun r => X r → Option (D r)) parL parR
  let dep : ∀ r : Bool, X r → ℕ :=
    Bool.rec (motive := fun r => X r → ℕ) depL depR
  let name : ∀ r : Bool, D r → ℕ × ℕ :=
    Bool.rec (motive := fun r => D r → ℕ × ℕ) nameL nameR
  let tag : ∀ r : Bool, Option (D r) → E r :=
    Bool.rec (motive := fun r => Option (D r) → E r) tagL tagR
  let key : ∀ r : Bool, E r → Option (D r) :=
    Bool.rec (motive := fun r => E r → Option (D r)) keyL keyR
  let recSet : ∀ r : Bool, ℕ → Set (X r) :=
    Bool.rec (motive := fun r => ℕ → Set (X r)) recSetL recSetR
  let label : ∀ r : Bool, ℕ → Fin K → Option (D r) :=
    Bool.rec (motive := fun r => ℕ → Fin K → Option (D r)) labelL labelR
  let z : ∀ r : Bool, ℕ → Fin K → ℝ :=
    Bool.rec (motive := fun r => ℕ → Fin K → ℝ) zL zR
  let plans : ∀ r : Bool, ℕ → D r → ℝ :=
    Bool.rec (motive := fun r => ℕ → D r → ℝ) plansL plansR
  let n : ∀ r : Bool, ℕ → Fin K × E r → ℝ :=
    Bool.rec (motive := fun r => ℕ → Fin K × E r → ℝ) nL nR
  have hpar (r : Bool) : ∀ x e, par r x = some e → dep r (own r e) < dep r x := by
    cases r
    · exact hparL
    · exact hparR
  have inj (r : Bool) : Function.Injective (name r) := by
    cases r
    · exact injL
    · exact injR
  have left (r : Bool) : ∀ e, key r (tag r e) = e := by
    cases r
    · exact leftL
    · exact leftR
  have closed (r : Bool) : ∀ t, t ≤ R → ∀ x ∈ recSet r t, ∀ e, par r x = some e → own r e ∈ recSet r t := by
    cases r
    · exact closedL
    · exact closedR
  have seen (r : Bool) : ∀ t, t ≤ R → ∀ s < t, ∀ h e, label r s h = some e → own r e ∈ recSet r t := by
    cases r
    · exact seenL
    · exact seenR
  have matchRuns := Named.identical_records D X E T R K hR I κ own par dep hpar name inj tag key left
    select recSet closed label z seen plans n
  have matching := matchRuns
    (by intro r; cases r; exact startL; exact startR)
    (by intro r; cases r; exact stepL; exact stepR)
    (by intro r; cases r; exact updateL; exact updateR)
    (fun t ht => (recordsL t ht).trans (recordsR t ht).symm)
    (fun s hs h => (labelsL s hs h).trans (labelsR s hs h).symm)
    (fun s hs h => (lossesL s hs h).trans (lossesR s hs h).symm)
  obtain ⟨pairs,matched,member⟩ := Foundations.QueryPath.result D X own par name inj eL eR
    (pathEqL.trans pathEqR.symm)
  have both := matching.2 pairs matched eL eR member
  rw [resultL,resultR]
  by_cases lt : R < T
  · rw [if_pos lt,if_pos lt]
    exact (both.1 R le_rfl).2
  · rw [if_neg lt,if_neg lt]
    exact both.2.2

end
end AdaptiveFTRL.Learning
