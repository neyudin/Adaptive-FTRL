import AdaptiveFTRL.Missed
import AdaptiveFTRL.Foundations.CutTreeUniform
import AdaptiveFTRL.Foundations.CutTreeMass
import AdaptiveFTRL.Foundations.LeafNorm

/-!
# A family of cut games with a single rewarding action

The same game, with the success probability set to one or three quarters, gives the
deterministic and random search bounds. The visible tree and the names stay fixed.
-/

namespace AdaptiveFTRL.Learning

open Real Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem FullOK.sparse_cut {H T : ℕ} {terminal pool : Bool} {allowed : DepthProfile H → Prop}
    {ε δ b : ℝ} (success : FullOK H terminal pool allowed ε δ T)
    (a : Bool → ℕ → ℕ) (root : ∀ i, a i 0 = 1)
    (mono : ∀ i t, t < H → a i t ≤ a i (t+1))
    (accept : allowed (fun i j ↦ a i (j.val+1))) (player : Bool)
    (h : ℕ) (hh : 1 ≤ h) (hhH : h ≤ H) (hterm : terminal = true → h = H)
    (hk : 2 ≤ a player h) (hb : 0 < b) (hb' : b ≤ 1) :
    Missed (a player h) T b ((H-h+1:ℕ):ℝ) ε δ := by
  let k := a player h
  let d : ℝ := ((H-h+1:ℕ):ℝ)
  let alt := fun (s : Option (Fin k)) (r : ℕ) =>
    if s.map Fin.val = some r then b else 0
  have good (s r) : alt s r ∈ Set.Icc (0:ℝ) 1 := by
    unfold alt
    split <;> constructor <;> first | exact hb.le | exact hb' | norm_num
  let N := ℕ × ℕ × ℕ × Bool
  let bits := fun t => if t < h then ({false} : Finset Bool) else univ
  let nodes := fun t => ({t} : Finset ℕ) ×ˢ
    (range (a false t) ×ˢ (range (a true t) ×ˢ bits t))
  let idx := fun (i : Bool) (z : N) => if i then z.2.2.1 else z.2.1
  let parent := fun i t r => if r < a i t then r else 0
  let up : N → N := fun z => (z.1-1,parent false (z.1-1) z.2.1,
    parent true (z.1-1) z.2.2.1,if z.1 ≤ h then false else z.2.2.2)
  let X := fun i => (t : Fin H) × Fin (a i t.val)
  let D := fun i => (t : Fin H) × Fin (a i (t.val+1))
  let name := fun i (e : D i) => (e.1.val,e.2.val)
  let dep := fun i (x : X i) => x.1.val
  let c := fun j (z : N) => if z.1 = h then
    (if z.2.2.2 then alt j (idx player z) else 1 - alt j (idx player z)) else 1
  let pay := fun z : N =>
    if h ≤ z.1 ∧ z.1 ≤ H then (if player then !z.2.2.2 else z.2.2.2) else false
  let cost := fun (i : Bool) z =>
    let r := if pay z then (1:ℝ) else 0
    if i then r else 1-r
  obtain ⟨own,obs,act,par,model⟩ := Foundations.CutTreeUniform.result H h hh hhH a root mono player
  obtain ⟨hm,hdep,hpar,hprev,hlegal,hrec,hc,hinit,hnorm,hloss,hcomp,hinj,ne,_,_,
    _,_,_,_,early,ordinary,_,_,lifted,poolwidth,_⟩ := model (alt none) (good none)
  obtain ⟨leaf,mleaf⟩ := ne
  let Z := ↥(nodes H)
  let Past := Fin T → Option Z
  let Tape := Fin T → Z
  have : Nonempty Z := ⟨⟨leaf,mleaf⟩⟩
  let menu := fun i x => univ.filter (fun e => own i e = x)
  let base := fun i (u : D i → ℝ) x => (par i x).elim (1:ℝ) u
  let U := fun i => {u : D i → ℝ | (∀ e, 0 ≤ u e) ∧
                         ∀ x, (∑ e ∈ menu i x, u e) = base i u x}
  let valid := fun v : N → ℝ =>
    (∀ z, 0 ≤ v z) ∧ (∑ z ∈ nodes 0, v z = 1) ∧
      ∀ t < H, ∀ y ∈ nodes t, ∀ b e,
        own false b = obs false y → own true e = obs true y →
        (∑ z ∈ nodes (t+1) with up z = y ∧ act false z = b ∧ act true z = e, v z) = 1
  have ok (j) : valid (c j) := by
    obtain ⟨_,_,_,_,_,_,hc',hi',hk',_⟩ := model (alt j) (good j)
    exact ⟨hc',hi',hk'⟩
  have game := success nodes up X D own obs act par dep hm hdep hpar hprev hlegal hrec cost
    hloss hcomp name hinj ⟨leaf,mleaf⟩
  have timed : terminal = true → ∀ t < H, t+1 < H → ∀ x ∈ nodes (t+1), ∀ y ∈ nodes (t+1),
        cost true x = cost true y := by
    intro ht t le lt x hx y hy
    have low : t+1 < h := by rw [hterm ht]; exact lt
    exact (early t le x hx low).trans (early t le y hy low).symm
  specialize game timed
  have eligible (L : ∀ i, D i → Option (D i))
      (_rec : ∀ i e, L i e = if 2 ≤ (menu i (own i e)).card then some e
                       else (par i (own i e)).bind (L i))
      (lp : ∀ i u, u ∈ U i → ∀ e, (L i e).elim (1:ℝ) u = u e) :
      allowed (fun i (t : Fin H) => (((nodes (t.val+1)).image (act i)).image (fun e =>
        Function.update (fun j => (none : Option (D j))) i (if pool then L i e else some e))).card) := by
    convert accept using 1
    funext i t
    cases pool
    · exact ordinary i t.val t.isLt
    · exact poolwidth L lp i t.val t.isLt
  obtain ⟨S,fs,μ,q,out,hp,hq,hout,accuracy⟩ := game
    (by convert! eligible using 1; congr!)
    ⟨c none,by convert! ok none using 1; congr!⟩
  let χ := fun j => Nat.rec (motive := fun _ => N → ℝ) (c j) (fun _ prev z => prev (up z) * c j z)
  let Pr := fun j (s : S) (t : ℕ) (σ : Past) (z : Z) =>
    χ j H z.val * q false s t σ (act false z.val) * q true s t σ (act true z.val)
  let bit := fun z : Z => z.val.2.2.2
  let arm := fun z : Z => (⟨parent player h (idx player z.val), by
    change (if idx player z.val < k then idx player z.val else 0) < k
    unfold k
    split <;> omega⟩ : Fin k)
  have lawj (j) := Foundations.LeafNorm.result H (by omega) nodes up X D own obs act par dep hm hdep hpar hprev
    hlegal hrec (c j) (ok j).1 (ok j).2.1 (by convert! (ok j).2.2 using 1; congr!)
  have pn : ∀ j s t, t < T → ∀ σ y, 0 ≤ Pr j s t σ y := by
    intro j s t ht σ y
    exact mul_nonneg (mul_nonneg ((lawj j).1 y.val) ((hq false s t ht σ).1 _))
      ((hq true s t ht σ).1 _)
  have norm : ∀ j s t, t < T → ∀ σ, ∑ y, Pr j s t σ y = 1 :=
    fun j s t ht σ => (lawj j).2 _ (hq false s t ht σ) _ (hq true s t ht σ)
  have chance (j) (y : Z) : χ j H y.val =
      if bit y then alt j (arm y).val else 1 - alt j (arm y).val := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_⟩ := model (alt j) (good j)
    exact eq y.val y.property

  have factor : ∀ j s t, t < T → ∀ σ y,
      Pr none s t σ y * (if arm y = j then 1 - b else 1) ≤ Pr (some j) s t σ y := by
    intro j s t ht σ y
    by_cases e : arm y = j
    · subst j
      rw [if_pos rfl]
      cases tag : bit y
      · unfold Pr
        rw [chance,chance]
        simp [tag,alt]
        apply le_of_eq
        ring
      · refine le_trans ?_ (pn (some (arm y)) s t ht σ y)
        unfold Pr
        rw [chance]
        simp [tag,alt]
    · unfold Pr
      rw [chance,chance]
      have e' : j.val ≠ (arm y).val := fun heq => e (Fin.ext heq.symm)
      cases tag : bit y <;> simp [alt,e',e]
  let m := fun l t r => (range (a l (t+1))).filter fun u => parent l t u = r
  let Q := fun l => {x : ℕ → ℕ → ℝ | x 0 0 = 1 ∧
    (∀ t ≤ H, ∀ r < a l t, 0 ≤ x t r) ∧
    ∀ t < H, ∀ r < a l t, ∑ u ∈ m l t r, x (t+1) u = x t r}
  let lift := fun i (x : ℕ → ℕ → ℝ) (e : D i) => x (e.1.val+1) e.2.val
  have rep (i s x) : ∃ v ∈ Q i, lift i v = out i s x := by
    have hmem : out i s x ∈ U i := by convert! hout i s x using 1; congr!
    exact show out i s x ∈ lift i '' Q i from (lifted i) ▸ hmem
  choose v hv vo using rep
  let answer := fun s x (j : Fin k) => v player s x h j.val
  have unit (i s x) : ∑ r ∈ range (a i h), v i s x h r = 1 :=
    (Foundations.CutTreeMass.result H a root).1 i _ (hv i s x) h hhH
  have ans : ∀ s x, ∑ j, answer s x j ≤ 1 := by
    intro s x
    unfold answer
    exact ((Foundations.CutTreeMass.result H a root).2 k (v player s x h) ▸ unit player s x).le
  let _ : MeasurableSpace S := fs
  let _ : IsProbabilityMeasure μ := hp
  let past := fun (t : ℕ) (x : Tape) (j : Fin T) => if j.val < t then some (x j) else none
  let wt := fun j s (x : Tape) => ∏ t : Fin T, Pr j s t.val (past t.val x) (x t)
  let reward := fun y : Z => ∑ j : Fin H, cost true ((up^[H-(j.val+1)]) y.val)
  let J := fun j (x : D false → ℝ) (y : D true → ℝ) =>
    ∑ z : Z, χ j H z.val * x (act false z.val) * y (act true z.val) * reward z
  let gap := fun j x y => sSup ((fun v => J j v y) '' U false) - sInf (J j x '' U true)
  let risk := fun j s => ∑ x, if ε < gap (some j) (out false s x) (out true s x)
    then wt (some j) s x else 0
  have sure (j) : Integrable (risk j) μ ∧ (∫ s, risk j s ∂μ) ≤ δ := by
    have cl := accuracy (c (some j)) (by convert! ok (some j) using 1; congr!)
    unfold risk gap J
    convert! cl using 1 <;> congr!
  refine null_record (d := d) (ε := ε) hb' μ arm Pr pn norm factor answer
    (fun s x j => (hv player s x).2.1 h hhH j.val j.isLt) ans risk ?_
    (fun j => (sure j).1) (fun j => (sure j).2)
  intro j s₀
  let price := fun r => ∑ _ ∈ Icc h H, if player then 1-alt (some j) r else alt (some j) r
  let value := fun x : ℕ → ℕ → ℝ => ∑ r ∈ range k, x h r * price r
  have classify (s x) (bad : ε < b*d*(1-answer s x j)) :
      ε < if player then value (v true s x) - price j.val
          else price j.val - value (v false s x) := by
    have val (r) : price r =
        (if player then d else 0) +
        (if r = j.val then (if player then -(b*d) else b*d) else 0) := by
      change (∑ _ ∈ Icc h H, if player then 1-alt (some j) r else alt (some j) r) = _
      rw [sum_const,Nat.card_Icc,nsmul_eq_mul,show H+1-h = H-h+1 by omega]
      change d * _ = _
      by_cases er : r = j.val
      · subst r
        cases player <;> simp [alt] <;> ring
      · cases player <;> simp [alt,Ne.symm er,er]
    have idv : value (v player s x) = (if player then d else 0) + answer s x j * (if player then -(b*d) else b*d) := by
      unfold value
      simp_rw [val,mul_add]
      rw [sum_add_distrib,← sum_mul,unit player s x]
      simp [answer,j.isLt,mul_ite]
    have pj := val j.val
    cases player <;> simp only [Bool.false_eq_true,ite_true,ite_false] at idv pj bad ⊢ <;>
      linarith only [idv,pj,bad]
  unfold risk
  apply sum_le_sum
  intro x _
  let s := s₀
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,criterion,_⟩ :=
    model (alt (some j)) (good (some j))
  by_cases bad : ε < b*d*(1-answer s x j)
  · rw [if_pos bad]
    have fails := (criterion _ (hv false s x) _ (hv true s x) ε).mpr
      ⟨j.val,j.isLt,classify s x bad⟩
    change ε < gap (some j) (lift false (v false s x)) (lift true (v true s x)) at fails
    rw [show lift false (v false s x) = out false s x from vo false s x,
      show lift true (v true s x) = out true s x from vo true s x] at fails
    exact le_of_eq (if_pos fails).symm
  · rw [if_neg bad]
    split
    · exact prod_nonneg (fun t _ => pn (some j) s t.val t.isLt _ _)
    · exact le_rfl

end
end AdaptiveFTRL.Learning
