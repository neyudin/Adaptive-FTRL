import Mathlib

namespace AdaptiveFTRL.Foundations.ScoreCuts
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
open Finset Real
open scoped Classical

/- Use the first maximizing depth, so the remaining horizon gives the
   largest accuracy range among ties. The empty prefix has index zero.
   On terminal games only the last coordinate count enters the score. -/
theorem part1 (H : ℕ) (hH : 0 < H) (u : Bool → Fin H → ℕ)
    (pos : ∀ i j, 1 ≤ u i j) (inc : ∀ i, Monotone (u i)) (terminal : Bool) :
    let score := fun p : Bool × Fin H =>
      if terminal && p.2.val+1 ≠ H then 0 else (u p.1 p.2 - 1)*(H-p.2.val)^2
    let Φ : ℕ := univ.sup score
    (terminal = true → Φ = max (u false ⟨H-1, by omega⟩ - 1) (u true ⟨H-1, by omega⟩ - 1)) ∧
    (Φ = 0 ↔ ∀ i j, u i j = 1) ∧
    (0 < Φ → ∃ (a : Bool → ℕ → ℕ) (i : Bool) (h : ℕ),
      (∀ l, a l 0 = 1) ∧ (∀ l t, t < H → a l t ≤ a l (t+1)) ∧
      (∀ l (t : Fin H), a l (t.val+1) = u l t) ∧
      1 ≤ h ∧ h ≤ H ∧ 2 ≤ a i h ∧
      (terminal = true → h = H) ∧
      (a i h - 1)*(H-h+1)^2 = Φ ∧
      (∀ p : Bool × Fin H, score p = Φ → h ≤ p.2.val+1)) := by
  intro score Φ
  let j : Fin H := ⟨H-1, by omega⟩
  have final : j.val + 1 = H := by unfold j; simp; omega
  have top (i : Bool) : score (i,j) = u i j - 1 := by
    have d : H - j.val = 1 := by omega
    simp [score,final,d]
  have below (i : Bool) : u i j - 1 ≤ Φ := by
    rw [← top]
    exact Finset.le_sup (f := score) (mem_univ _)
  constructor
  · intro ht
    change Φ = max (u false j - 1) (u true j - 1)
    refine le_antisymm ?_ (max_le (below false) (below true))
    apply Finset.sup_le
    rintro ⟨i,t⟩ _
    by_cases last : t.val+1 = H
    · have eq : t = j := Fin.ext (by omega)
      rw [eq,top]
      cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · simp [score,ht,last]
  constructor
  · constructor
    · intro hz i t
      have up := inc i (show t ≤ j by change t.val ≤ j.val; omega)
      have := below i
      have := pos i t
      omega
    · intro hz
      simp [Φ,score,hz]
  intro high
  let a := fun l (t : ℕ) => if b : 0 < t ∧ t ≤ H then u l ⟨t-1,by omega⟩ else 1
  have root (l) : a l 0 = 1 := by simp [a]
  have width (l) (t : Fin H) : a l (t.val+1) = u l t := by
    unfold a
    rw [dif_pos (show 0 < t.val+1 ∧ t.val+1 ≤ H by omega)]
    rfl
  have mono (l t) (ht : t < H) : a l t ≤ a l (t+1) := by
    have r := width l ⟨t,ht⟩
    change a l (t+1) = _ at r
    rw [r]
    cases t with
    | zero => rw [root]; exact pos l _
    | succ t =>
      have q := width l ⟨t,by omega⟩
      change a l (t+1) = _ at q
      rw [q]
      exact inc l (by exact Nat.le_succ t)
  let opt := univ.filter (fun p => score p = Φ)
  have attained : opt.Nonempty := by
    obtain ⟨p,hp,e⟩ := exists_mem_eq_sup univ ⟨(false,j),mem_univ _⟩ score
    exact ⟨p,mem_filter.mpr ⟨hp,e.symm⟩⟩
  obtain ⟨⟨i,t⟩,ht,least⟩ := exists_min_image opt (fun p => p.2.val + 1) attained
  have best : score (i,t) = Φ := (mem_filter.mp ht).2
  have last : terminal = true → t.val+1 = H := by
    intro ht'
    by_contra hn
    simp [score,ht',hn] at best
    omega
  have nn : (terminal && decide (t.val+1 ≠ H)) = false := by
    cases b : terminal with
    | false => rfl
    | true => simp [last b]
  have eq : (u i t - 1) * (H-t.val)^2 = Φ := by
    simpa only [score,nn,Bool.false_eq_true,if_false] using best
  have hk : 2 ≤ u i t := by
    by_contra! h
    rw [show u i t - 1 = 0 by omega, zero_mul] at eq
    omega
  refine ⟨a,i,t.val+1,root,mono,width,by omega,t.isLt,by rwa [width],last,?_,?_⟩
  · rw [width,show H - (t.val+1) + 1 = H-t.val by omega,eq]
  · exact fun p hp => least p (mem_filter.mpr ⟨mem_univ _,hp⟩)

/- Total budgets admit the full remaining horizon d. Rounding the menu
   size down loses at most a factor of two. Selecting a single player
   accounts for the second factor of two. -/
theorem result (H : ℕ) (hH : 0 < H) (E : Bool → ℕ) (hE : 0 < max (E false) (E true)) :
    let m := max (E false) (E true)
    let d := min H m
    let D : ℕ := ∑ l, E l * min (E l) H
    ∃ (a : Bool → ℕ → ℕ) (i : Bool) (h : ℕ),
      (∀ l, a l 0 = 1) ∧ (∀ l t, t < H → a l t ≤ a l (t+1)) ∧
      (∀ l, (∑ t : Fin H, a l (t.val+1)) ≤ H + E l) ∧
      1 ≤ h ∧ h ≤ H ∧ 2 ≤ a i h ∧
      E i = m ∧ H-h+1 = d ∧ a i h = m/d + 1 ∧
      D ≤ 4 * (a i h - 1)*(H-h+1)^2 ∧
      ∀ ε δ : ℝ, 0 < ε → ε ≤ (d:ℝ)/16 → 0 < δ → δ ≤ 1/8 →
        ε ≤ (↑(H-h+1 : ℕ) : ℝ)/16 ∧
        (D:ℝ)/(512*ε^2)*log (1/(4*δ)) ≤
          ((a i h:ℝ)-1)*(↑(H-h+1 : ℕ) : ℝ)^2/(128*ε^2)*log (1/δ) := by
  intro m d D
  let i : Bool := if E true ≤ E false then false else true
  let h := H-d+1
  let k := m/d + 1
  let a := fun (l : Bool) (t : ℕ) => if l = i ∧ h ≤ t then k else 1
  have hi : E i = m := by
    unfold i m
    split <;> omega
  have hd : 0 < d := lt_min hH hE
  have dm : d ≤ m := min_le_right _ _
  have dh : d ≤ H := min_le_left _ _
  have hh : 1 ≤ h := by unfold h; omega
  have hhH : h ≤ H := by unfold h; omega
  have val : H-h+1 = d := by unfold h; omega
  have hk : 2 ≤ k := Nat.succ_le_succ (Nat.div_pos dm hd)
  have ha : a i h = k := by simp [a]
  have fit : d * (k-1) ≤ m := by simpa [k] using Nat.mul_div_le m d
  have root (l) : a l 0 = 1 := by simp [a,show ¬h ≤ 0 by omega]
  have mono (l t) (_ : t < H) : a l t ≤ a l (t+1) := by
    unfold a
    by_cases hl : l = i
    · simp only [hl,true_and]
      split_ifs <;> omega
    · simp [hl]
  have cap (l) : (∑ t : Fin H, a l (t.val+1)) ≤ H + E l := by
    by_cases e : l = i
    · subst l
      have eq (t : Fin H) : a i (t.val+1) = 1 + (if h ≤ t.val+1 then k-1 else 0) := by
        simp only [a,true_and]
        split_ifs <;> omega
      let t₀ : Fin H := ⟨h-1,by omega⟩
      have tail : univ.filter (fun t : Fin H => h ≤ t.val+1) = Ici t₀ := by
        ext t; simp only [mem_filter,mem_univ,true_and,mem_Ici]
        change _ ↔ h-1 ≤ t.val
        omega
      simp_rw [eq]
      rw [sum_add_distrib,← sum_filter,tail,sum_const,sum_const,card_univ,Fintype.card_fin,
        Fin.card_Ici,smul_eq_mul,smul_eq_mul,mul_one,hi]
      rw [show H - t₀.val = d by change H-(h-1) = d; omega]
      exact Nat.add_le_add_left fit _
    · simp [a,e]
  have small : D ≤ 2*m*d := by
    have each (l : Bool) : E l * min (E l) H ≤ m*d := by
      have low : E l ≤ m := by cases l <;> unfold m <;> omega
      exact Nat.mul_le_mul low (by unfold d; omega)
    rw [two_mul,add_mul]
    simpa only [D,Fintype.sum_bool] using Nat.add_le_add (each true) (each false)
  have upper : m < k*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have enough : D ≤ 4 * (a i h - 1)*(H-h+1)^2 := by
    rw [ha,val]
    calc
      _ ≤ 2*m*d := small
      _ ≤ 2*(k*d)*d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 upper.le)
      _ = (2*k)*d^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  refine ⟨a,i,h,root,mono,cap,hh,hhH,by rwa [ha],hi,val,ha,enough,?_⟩
  intro ε δ he he' hδ hδ'
  refine ⟨by rwa [val],?_⟩
  have cast : (D:ℝ) ≤ 4 * ((a i h : ℝ)-1) * (↑(H-h+1 : ℕ) : ℝ)^2 := by
    have h1 : 1 ≤ a i h := by omega
    rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub h1]
    exact_mod_cast enough
  have logpos : 0 ≤ log (1/(4*δ)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity : 0 < 4*δ)]
    linarith)
  have logs : log (1/(4*δ)) ≤ log (1/δ) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hδ (by linarith))
  have frac : (D:ℝ)/(512*ε^2) ≤ ((a i h:ℝ)-1)*(↑(H-h+1 : ℕ) : ℝ)^2/(128*ε^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right cast (show 0 ≤ (128:ℝ)*ε^2 by positivity)]
  exact mul_le_mul frac logs logpos (le_trans (by positivity) frac)

end AdaptiveFTRL.Foundations.ScoreCuts
