import AdaptiveFTRL.Chain

/-!
# The relative entropy of the first exit time

Keeping the no-exit indicator gives the lower bound used in Appendix E.
The proof includes policies that put zero probability on some prefixes.
The additional menu after the first exit may have any number of actions.
-/

namespace AdaptiveFTRL.Chain.ExitLaw

open Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- At zero mass the summand is zero, including at a boundary of the simplex. -/
def term (x q : ℝ) := x * log (x/q)
def binary (x q : ℝ) := term x q + term (1-x) (1-q)
def reference (h : ℕ) : ℝ := (1/2 : ℝ)^h

lemma positive (h : ℕ) : 0 < reference h := by unfold reference; positivity

lemma below {h : ℕ} (hh : 0 < h) : reference h < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) hh.ne'

lemma halve (h : ℕ) : reference (h+1) = reference h / 2 := by
  rw [reference,pow_succ,reference]
  ring

lemma branch {a q x : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (hx : 0 ≤ x) :
    term (a*x) (q/2) = x * term a q + a * (x * log (2*x)) := by
  rcases ha.eq_or_lt with e|pa
  · subst a; simp [term]
  rcases hx.eq_or_lt with e|px
  · subst x; simp [term]
  have eq : a*x/(q/2) = a/q*(2*x) := by field_simp
  rw [term,term,eq,log_mul (by positivity) (by positivity)]
  ring

lemma tangent {a q r : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (hr : 0 < r) :
    a*log r + a - q*r ≤ term a q := by
  rcases ha.eq_or_lt with e|pa
  · subst a
    simpa [term] using mul_nonneg hq.le hr.le
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < r / (a/q) by positivity)) ha
  rw [log_div hr.ne' (by positivity), mul_sub, mul_sub, mul_one,
    show a*(r/(a/q)) = q*r by field_simp] at h
  unfold term
  linarith

lemma singleton {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) : a-q ≤ term a q := by
  simpa using tangent ha hq zero_lt_one

lemma aggregate {ι : Type} (f g : ι → ℝ) (s : Finset ι)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 < g i) :
    term (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, term (f i) (g i) := by
  rcases s.eq_empty_or_nonempty with he|hne
  · simp [he,term]
  have q := sum_pos hg hne
  rcases (sum_nonneg hf).eq_or_lt with eq|p
  · have zero := (sum_eq_zero_iff_of_nonneg hf).mp eq.symm
    have ht : ∑ i ∈ s, term (f i) (g i) = 0 :=
      sum_eq_zero fun i hi ↦ by simp [zero i hi,term]
    rw [← eq,ht]
    simp [term]
  let r := (∑ i ∈ s, f i)/(∑ i ∈ s, g i)
  have h := sum_le_sum (s := s) (fun i hi ↦ tangent (hf i hi) (hg i hi)
    (show 0 < r from div_pos p q))
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul,show (∑ i ∈ s, g i)*r =
    ∑ i ∈ s, f i by unfold r; field_simp,add_sub_cancel_right] at h
  exact h


lemma binary_half (x : ℝ) :
    binary x (1/2) = x * log (2*x) + (1-x)*log (2*(1-x)) := by
  simp only [binary,term,show (1:ℝ)-1/2 = 1/2 by norm_num,
    show ∀ z : ℝ, z/(1/2) = 2*z by intro z; ring]

lemma binary_nn {x q : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ binary x q := by
  have b := add_le_add (singleton hx.1 hq.1)
    (singleton (sub_nonneg.mpr hx.2) (sub_pos.mpr hq.2))
  exact le_trans (by linarith only) b

variable {n b : ℕ} (p : Policy n b)

/-- The first exit at stage h has reference probability 2^(-h-1).
The last term is for survival through all H stages. -/
def divergenceAt (H : ℕ) :=
  (∑ h ∈ range H, term (quit p h) (reference (h+1))) +
    term (reached p H) (reference H)

lemma survival (h : ℕ) : reached p (h+1) = reached p h * prob p h := prod_range_succ _ _

lemma survival_le (h : ℕ) : reached p h ≤ 1 := by
  induction h with
  | zero => simp [reached]
  | succ h ih =>
    rw [survival]
    exact (mul_le_of_le_one_right (reached_nn p h) (prob_mem p h).2).trans ih

lemma exits (H : ℕ) : ∑ h ∈ range H, quit p h = 1 - reached p H := by
  induction H with
  | zero => simp [reached]
  | succ h ih => rw [sum_range_succ,ih,quit,survival]; ring

lemma uniform_exits (H : ℕ) : ∑ h ∈ range H, reference (h+1) = 1 - reference H := by
  induction H with
  | zero => simp [reference]
  | succ h ih => rw [sum_range_succ,ih,halve]; ring

theorem chain_rule (H : ℕ) :
    divergenceAt p H =
      ∑ h ∈ range H, reached p h * binary (prob p h) (1/2) := by
  induction H with
  | zero => simp [divergenceAt,term,reference,reached]
  | succ h ih =>
    rw [sum_range_succ,← ih,divergenceAt,divergenceAt,sum_range_succ,
      quit,survival,halve,branch (reached_nn p h) (positive h)
        (sub_nonneg.mpr (prob_mem p h).2),
      branch (reached_nn p h) (positive h) (prob_mem p h).1,binary_half]
    ring

/-- Coarsen all exits to a single event, keeping the no-exit event intact. -/
theorem keep_indicator (H : ℕ) :
    binary (reached p H) (reference H) ≤ divergenceAt p H := by
  have h := aggregate (quit p) (fun i ↦ reference (i+1)) (range H)
    (fun i _ ↦ quit_nn p i) (fun i _ ↦ positive _)
  rw [exits, uniform_exits] at h
  exact (add_le_add le_rfl h).trans_eq (add_comm _ _)


lemma change_reference {x q : ℝ} (hq : 0 < q) :
    term x q = term x (1/2) - x * log 2 - x * log q := by
  by_cases e : x = 0
  · simp [e,term]
  rw [term,term,log_div e hq.ne',log_div e (by norm_num),log_div one_ne_zero
    (by norm_num),log_one]
  ring

lemma binary_lower {H : ℕ} {x : ℝ} (hh : 0 < H) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (x*H-1)*log 2 ≤ binary x (reference H) := by
  have nq := sub_pos.mpr (below hh)
  have u := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2)
    (log_nonpos nq.le (sub_le_self _ (positive H).le))
  have l := binary_nn hx (by norm_num : (1/2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  rw [binary,show (1:ℝ) - 1/2 = 1/2 by norm_num] at l
  have e : log (reference H) = -(H:ℝ) * log 2 := by
    rw [reference,log_pow,log_div one_ne_zero (by norm_num),log_one]
    ring
  rw [binary, change_reference (positive H), change_reference nq, e]
  linarith

lemma strict_cost {H : ℕ} {x : ℝ} (hh : 4 ≤ H) (hx : 1/2 ≤ x) :
    (H:ℝ)/8 < (x*H-1)*log 2 := by
  have h : (4 : ℝ) ≤ H := by exact_mod_cast hh
  have l : (1:ℝ)/2 < log 2 := by
    have d := log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<1/2) (by norm_num)
    rw [log_div one_ne_zero (by norm_num),log_one] at d
    linarith
  have m : (H:ℝ)/4 ≤ x*H-1 := by nlinarith [Nat.cast_nonneg (α := ℝ) H]
  calc
    _ = (H:ℝ)/4*(1/2) := by ring
    _ < _ := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos m l (by norm_num) (by linarith)

lemma padding_entropy :
    0 ≤ ∑ j, share p j * log (Fintype.card (Pad b)*share p j) := by
  have hp : (0:ℝ) < Fintype.card (Pad b) := by
    simp [Pad]
    positivity
  have h := sum_le_sum (s := univ) (fun j _ ↦ singleton
    (show 0 ≤ share p j from p.2.property.1 j)
    (show 0 < (1:ℝ)/Fintype.card (Pad b) by positivity))
  have tot : ∑ j, share p j = 1 := p.2.property.2
  rw [sum_sub_distrib,tot,sum_const,card_univ,nsmul_eq_mul,mul_one_div,
      div_self hp.ne',sub_self] at h
  refine h.trans_eq (sum_congr rfl fun j _ ↦ ?_)
  rw [term,one_div,div_inv_eq_mul,mul_comm (share p j) (Fintype.card (Pad b) : ℝ)]


theorem objective_lower {L : End n b → ℝ} {β : ℕ → ℝ} {w a : ℝ}
    (hL : ∀ e, 0 ≤ L e) (hw : 0 ≤ w) (ha : 0 ≤ a) (hβ : ∀ i < n+1, a ≤ β i) :
    a * binary (reached p (n+1)) (reference (n+1)) ≤ objective L β w p := by
  refine (mul_le_mul_of_nonneg_left (keep_indicator p (n+1)) ha).trans ?_
  rw [objective, chain_rule, mul_sum]
  refine le_add_of_nonneg_of_le ?_ (sum_le_sum fun i hi ↦ ?_)
  · exact add_nonneg (sum_nonneg fun e _ ↦ mul_nonneg (mass_nn p _) (hL e))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr (prob_mem p _).2) hw) (padding_entropy p))
  · rw [← mul_assoc,mul_comm a]
    have hn := binary_nn (prob_mem p i) (by norm_num : (1/2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    rw [binary_half] at hn ⊢
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hβ i (mem_range.mp hi)) (reached_nn p i)) hn

/-- Equation (36) of Appendix E, before substituting the inverse rates. -/
theorem continuing_cost {L : End n b → ℝ} {β : ℕ → ℝ} {w a : ℝ}
    (hL : ∀ e, 0 ≤ L e) (hw : 0 ≤ w) (ha : 0 < a) (hβ : ∀ i < n+1, a ≤ β i)
    (hh : 4 ≤ n+1) (hs : 1/2 ≤ reached p (n+1)) :
    a*((n+1:ℕ):ℝ)/8 < objective L β w p := by
  rw [mul_div_assoc]
  exact (mul_lt_mul_of_pos_left (strict_cost hh hs) ha).trans_le
    ((mul_le_mul_of_nonneg_left
      (binary_lower (by omega) ⟨reached_nn p _,survival_le p _⟩) ha.le).trans
        (objective_lower p hL hw ha.le hβ))


/-- The recorded endpoint can include a choice after the first exit.
Forgetting that choice gives the first-exit distribution used above. -/
theorem project_exit (f : ℕ → ℝ) :
    ∑ e, mass p e * f (whenExit e) =
      reached p (n+1) * f (n+1) + ∑ h ∈ range (n+1), quit p h * f h := by
  rw [Fintype.sum_option,Fintype.sum_sum_type,sum_range_succ']
  have total : (∑ j, share p j) = 1 := p.2.property.2
  change reached p (n+1) * f (n+1) + ((∑ j, (1 - prob p 0)*share p j*f 0) +
    ∑ l : Fin n, quit p (l.val+1) * f (l.val+1)) = _
  rw [← sum_mul,← mul_sum,total,mul_one,Fin.sum_univ_eq_sum_range
    (fun j ↦ quit p (j+1)*f (j+1))]
  simp [quit,reached,add_comm]

lemma normalized : (∑ e, mass p e) = 1 := by
  have h := project_exit p (fun _ ↦ 1)
  simp only [mul_one,exits] at h
  exact h.trans (by ring)

theorem distribution (h : ℕ) :
    (∑ e with whenExit e = h, mass p e) =
      if h < n+1 then quit p h else if h = n+1 then reached p (n+1) else 0 := by
  have a := project_exit p (fun j ↦ if j = h then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero, sum_ite_eq',mem_range] at a
  rw [sum_filter,a]
  by_cases h1 : h < n+1
  · simp [h1,h1.ne']
  · simp [h1,eq_comm]


lemma uniform_reference (u : ∀ i < n+1, prob p i = 1/2) :
    reached p (n+1) = reference (n+1) ∧
    ∀ h < n+1, quit p h = reference (h+1) := by
  have fixed (h) (hh : h ≤ n+1) : reached p h = reference h := by
    unfold reached reference
    rw [prod_congr rfl (fun i hi ↦ u i ((mem_range.mp hi).trans_le hh)),
      prod_const,card_range]
  refine ⟨fixed _ le_rfl, fun h hh ↦ ?_⟩
  rw [quit, u h hh, fixed h hh.le, halve]
  ring

end
end AdaptiveFTRL.Chain.ExitLaw

namespace AdaptiveFTRL.Chain.Rule

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {n b T : ℕ} (r : Rule n b)

/-- The only nonzero losses occur at exit endpoints. -/
lemma loss_product (x : Prefix T n b) (t : ℕ) (e : End n b) :
    (r.simulate x t).loss e =
      (r.simulate x t).leaf e * (if e = none then 0 else r.Δ) := by
  induction t with
  | zero => simp [simulate,Counts.start]
  | succ t ih =>
    rw [simulate]
    split
    · split
      · exact ih
      · simp only [Counts.update,ih]
        split_ifs <;> ring
    · exact ih

theorem cost_at_episode (x : Tape T n b) (t : ℕ) (hh : 4 ≤ n+1)
    (hs : 1/2 ≤ reached (r.play x t) (n+1)) :
    let c := r.state x t
    ((1+c.pair r.hn)/r.η)*((n+1:ℕ):ℝ)/8 <
      objective c.loss (c.rate r.hn r.η) (c.padRate r.η) (r.play x t) := by
  intro c
  have valid : c.Nonneg := r.valid _ _
  have pair : 0 ≤ c.pair r.hn :=
    div_nonneg (add_nonneg (valid.1 _) (valid.1 _)) (by norm_num)
  refine ExitLaw.continuing_cost _ (fun e ↦ ?_) (Counts.padRate_nonneg valid r.he)
    (div_pos (by positivity) r.he) (fun i _ ↦ ?_) hh hs
  · change 0 ≤ (r.simulate (take x t) t).loss e
    rw [r.loss_product]
    exact mul_nonneg (valid.1 e) (by split; exact le_rfl; exact r.hd.le)
  · exact div_le_div_of_nonneg_right (add_le_add le_rfl (le_max_right _ _)) r.he.le

end
end AdaptiveFTRL.Chain.Rule
