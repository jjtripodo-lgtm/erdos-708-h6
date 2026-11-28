module

public import GridBridge
public import H6DyadicActualPrice

@[expose] public section


/-! Actual grid geometry for the shortest descending carrier prefix,
using the literal H6Finite.DyadicLabel and the exact three tail groups. -/

open scoped BigOperators Nat

namespace Erdos708.H6TailGrid

open H6Finite

noncomputable def valueR (d : DyadicLabel) : ℝ := d.value
noncomputable def totalR (t : DyadicLabel) (ls : List DyadicLabel) : ℝ :=
  (ls.map valueR).sum + valueR t

theorem valueR_eq (d : DyadicLabel) : valueR d = (d.j:ℝ)/(2:ℝ)^d.e := by
  simp only [valueR,DyadicLabel.value,Rat.cast_div]
  push_cast
  norm_num

private theorem den_pos (e : ℕ) : (0:ℝ) < (2:ℝ)^e := by positivity

theorem valueR_pos (d : DyadicLabel) (hd : d.valid) : 0 < valueR d := by
  rw [valueR_eq]
  have hj : (0:ℝ) < (d.j:ℝ) := by exact_mod_cast (show 0<d.j from by have := hd.1; omega)
  exact div_pos hj (den_pos _)

/-- Mantissas in 16..31 imply that every later exponent has strictly
smaller weight than every earlier exponent. In particular a previous
weight at least the terminal fits the terminal denominator. -/
theorem exponent_le_of_valueR_ge (t d : DyadicLabel) (ht : t.valid) (hd : d.valid)
    (hwt : valueR t ≤ valueR d) : d.e ≤ t.e := by
  by_contra h
  have he : t.e+1 ≤ d.e := by omega
  have hp : (2:ℝ)^(t.e+1) ≤ (2:ℝ)^d.e := pow_le_pow_right₀ (by norm_num) he
  have htj : (16:ℝ) ≤ (t.j:ℝ) := by exact_mod_cast ht.1
  have hdj : (d.j:ℝ) ≤ 31 := by exact_mod_cast hd.2.1
  have hFirst : 0 ≤ (d.j:ℝ) := Nat.cast_nonneg _
  rw [valueR_eq,valueR_eq] at hwt
  have hless : (d.j:ℝ)/(2:ℝ)^d.e < (t.j:ℝ)/(2:ℝ)^t.e := by
    calc
      _ ≤ (d.j:ℝ)/(2:ℝ)^(t.e+1) := div_le_div_of_nonneg_left hFirst (den_pos _) hp
      _ ≤ (31:ℝ)/(2:ℝ)^(t.e+1) := div_le_div_of_nonneg_right hdj (den_pos _).le
      _ < (16:ℝ)/(2:ℝ)^t.e := by
        rw [pow_succ]
        apply (div_lt_div_iff₀ (mul_pos (den_pos _) (by norm_num)) (den_pos _)).mpr
        linarith [den_pos t.e]
      _ ≤ _ := div_le_div_of_nonneg_right htj (den_pos _).le
  exact not_lt_of_ge hwt hless

def coinAt (E : ℕ) (d : DyadicLabel) : ℕ := d.j * 2^(E-d.e)

theorem valueR_eq_coinAt (E : ℕ) (d : DyadicLabel) (he : d.e ≤ E) :
    valueR d = (coinAt E d : ℝ)/(2:ℝ)^E := by
  rw [valueR_eq]
  unfold coinAt
  push_cast
  have hE : E = (E-d.e)+d.e := by omega
  have hp : (2:ℝ)^E = (2:ℝ)^(E-d.e)*(2:ℝ)^d.e := by rw [← pow_add, ← hE]
  rw [hp]
  have ha : (2:ℝ)^(E-d.e) ≠ 0 := (den_pos _).ne'
  have hb : (2:ℝ)^d.e ≠ 0 := (den_pos _).ne'
  field_simp


private theorem sum_values_as_coins (E : ℕ) (ls : List DyadicLabel)
    (he : ∀ d ∈ ls, d.e ≤ E) :
    (ls.map valueR).sum = ((ls.map (coinAt E)).sum:ℝ)/(2:ℝ)^E := by
  induction ls with
  | nil => simp
  | cons d ls ih =>
    have hd := valueR_eq_coinAt E d (he d (by simp))
    have hs := ih (fun x hx => he x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,hd,hs,add_div]

/-- On the original literal grid, a strictly crossed carrier total is
at least one terminal-denominator lattice unit above 1. -/
theorem carrier_lattice_unit (t : DyadicLabel) (ls : List DyadicLabel)
    (ht : t.valid) (hd : ∀ d ∈ ls, d.valid)
    (hmin : ∀ d ∈ ls, valueR t ≤ valueR d) (hcross : 1 < totalR t ls) :
    1/(2:ℝ)^t.e ≤ totalR t ls - 1 := by
  let S : ℕ := (ls.map (coinAt t.e)).sum + coinAt t.e t
  have hs : totalR t ls = (S:ℝ)/(2:ℝ)^t.e := by
    unfold totalR S
    rw [sum_values_as_coins t.e ls (fun d hm => exponent_le_of_valueR_ge t d ht (hd d hm) (hmin d hm)),
      valueR_eq_coinAt t.e t (Nat.le_refl _),Nat.cast_add,add_div]
  have hc : (2:ℝ)^t.e < (S:ℝ) := by
    rw [hs] at hcross
    simpa using (lt_div_iff₀ (den_pos t.e)).mp hcross
  have hi : (2:ℕ)^t.e + 1 ≤ S := by
    have hn : (2:ℕ)^t.e < S := by exact_mod_cast hc
    omega
  have hiR : (2:ℝ)^t.e + 1 ≤ (S:ℝ) := by exact_mod_cast hi
  rw [hs, le_sub_iff_add_le]
  calc
    _ = (1+(2:ℝ)^t.e)/(2:ℝ)^t.e := by
      rw [add_div,div_self (den_pos t.e).ne']
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (den_pos _).le

theorem carrier_lattice_gap (t : DyadicLabel) (ls : List DyadicLabel)
    (ht : t.valid) (hd : ∀ d ∈ ls, d.valid)
    (hmin : ∀ d ∈ ls, valueR t ≤ valueR d) (hcross : 1 < totalR t ls) :
    valueR t / 31 ≤ totalR t ls - 1 := by
  have hj : (t.j:ℝ) ≤ 31 := by exact_mod_cast ht.2.1
  apply le_trans ?_ (carrier_lattice_unit t ls ht hd hmin hcross)
  rw [valueR_eq]
  calc
    _ = ((t.j:ℝ)/31)/(2:ℝ)^t.e := by field_simp [(den_pos t.e).ne']
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one (by norm_num)).mpr hj) (den_pos t.e).le

private theorem sum_lower_bound (θ : ℝ) (ls : List DyadicLabel)
    (h : ∀ d ∈ ls, θ ≤ valueR d) : (ls.length:ℝ)*θ ≤ (ls.map valueR).sum := by
  induction ls with
  | nil => simp
  | cons d ls ih =>
    have hd := h d (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,List.map_cons,List.sum_cons]
    linarith

theorem carrier_first_cross_rank (t : DyadicLabel) (ls : List DyadicLabel)
    (ht : t.valid) (hmin : ∀ d ∈ ls, valueR t ≤ valueR d)
    (hprev : (ls.map valueR).sum ≤ 1) :
    ls.length+1 ≤ H6DyadicActualPrice.sourceIndex (valueR t)+1 := by
  apply Nat.succ_le_succ
  apply Nat.le_floor
  apply (le_div_iff₀ (valueR_pos t ht)).mpr
  exact (sum_lower_bound (valueR t) ls hmin).trans hprev

theorem tail_cutoff_iff (t : DyadicLabel) (ht : t.valid) :
    valueR t < 1/32 ↔ 10 ≤ t.e := by
  have hjlo : (16:ℝ) ≤ (t.j:ℝ) := by exact_mod_cast ht.1
  have hjhi : (t.j:ℝ) ≤ 31 := by exact_mod_cast ht.2.1
  rw [valueR_eq]
  constructor
  · intro h
    by_contra hn
    have hh : t.e ≤ 9 := by omega
    have hp : (2:ℝ)^t.e ≤ (2:ℝ)^9 := pow_le_pow_right₀ (by norm_num) hh
    have hsmall : (t.j:ℝ) < (2:ℝ)^t.e/32 := by
      have h' := (div_lt_iff₀ (den_pos t.e)).mp h
      linarith
    norm_num at hp
    linarith
  · intro h
    have hh : (2:ℝ)^10 ≤ (2:ℝ)^t.e := pow_le_pow_right₀ (by norm_num) h
    norm_num at hh
    apply (div_lt_iff₀ (den_pos t.e)).mpr
    linarith

open H6DyadicActualPrice

def tailGroup (t : DyadicLabel) : TailGroup :=
  if t.j ≤ 21 then .lo else if t.j ≤ 27 then .mid else .hi

theorem tailGroup_bounds (t : DyadicLabel) (ht : t.valid) :
    (tailGroup t).jMin ≤ t.j ∧ t.j ≤ (tailGroup t).jMax := by
  unfold tailGroup
  split
  · simp only [TailGroup.jMin,TailGroup.jMax]
    exact ⟨ht.1,by assumption⟩
  · split
    · simp only [TailGroup.jMin,TailGroup.jMax]
      omega
    · simp only [TailGroup.jMin,TailGroup.jMax]
      have := ht.2.1
      omega

theorem tailGroup_unique (t : DyadicLabel) (ht : t.valid) (g : TailGroup)
    (hl : g.jMin ≤ t.j) (hu : t.j ≤ g.jMax) : g = tailGroup t := by
  have h := tailGroup_bounds t ht
  generalize hh : tailGroup t = g' at h ⊢
  cases g <;> cases g' <;> simp_all [TailGroup.jMin,TailGroup.jMax] <;> omega

theorem tail_terminal_exact (t : DyadicLabel) (he : 10 ≤ t.e) :
    valueR t = terminal t.j (t.e-10) := by
  rw [valueR_eq]
  unfold terminal denominator
  have heq : (2:ℝ)^t.e = 1024*(2:ℝ)^(t.e-10) := by
    calc
      _ = (2:ℝ)^(10+(t.e-10)) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num
  rw [heq]

/-- No approximate band assignment: the exact terminal exponent fixes v
and the literal mantissa fixes its unique group and left endpoint. -/
theorem actual_tail_coordinates (t : DyadicLabel) (ht : t.valid)
    (hcut : valueR t < 1/32) :
    10 ≤ t.e ∧ valueR t = terminal t.j (t.e-10) ∧
      (tailGroup t).jMin ≤ t.j ∧ t.j ≤ (tailGroup t).jMax ∧
      0 < (tailGroup t).lower (t.e-10) ∧
      (tailGroup t).lower (t.e-10) ≤ valueR t ∧
      valueR t < (4/3:ℝ)*(tailGroup t).lower (t.e-10) := by
  have he := (tail_cutoff_iff t ht).mp hcut
  have hT := tail_terminal_exact t he
  obtain ⟨hl,hu⟩ := tailGroup_bounds t ht
  have hD : 0 < denominator (t.e-10) := by unfold denominator; positivity
  let g := tailGroup t
  have hgeom : 0 < g.jMin ∧ (g.jMax:ℝ) < (4/3:ℝ)*(g.jMin:ℝ) := by
    cases g <;> norm_num [TailGroup.jMin,TailGroup.jMax]
  have hmin : (0:ℝ) < (g.jMin:ℝ) := by exact_mod_cast hgeom.1
  have hlR : (g.jMin:ℝ) ≤ (t.j:ℝ) := by exact_mod_cast hl
  have huR : (t.j:ℝ) ≤ (g.jMax:ℝ) := by exact_mod_cast hu
  refine ⟨he,hT,hl,hu,div_pos hmin hD,?_,?_⟩
  · rw [hT]
    exact div_le_div_of_nonneg_right hlR hD.le
  · rw [hT]
    unfold terminal TailGroup.lower
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (huR.trans_lt hgeom.2) hD


/-- Exact terminal, lattice, and rank hypotheses of the tail price are
constructed directly from the original valid rounded prefix. -/
theorem price_actual_rounded_tail_carrier {I : Type} [Fintype I] [DecidableEq I]
    (t : DyadicLabel) (ls : List DyadicLabel) (ht : t.valid)
    (hd : ∀ d ∈ ls, d.valid) (hmin : ∀ d ∈ ls, valueR t ≤ valueR d)
    (hprev : (ls.map valueR).sum ≤ 1) (hcross : 1 < totalR t ls)
    (hcut : valueR t < 1/32)
    (C Q : Finset I) (hCQ : C ⊆ Q) (hCard : C.card = ls.length+1) (w : I → ℝ)
    (hWeight : ∀ i ∈ C, valueR t ≤ w i) (hw : ∀ i ∈ Q \ C, 0 ≤ w i)
    (c u T : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hcCap : c ≤ chargeCap (sourceIndex (valueR t)))
    (hCap : (∑ i ∈ Q \ C, min (w i) (valueR t)) ≤ u)
    (hT0 : 0 ≤ T) (hT : u < 9/8 → totalR t ls-1+u ≤ T) :
    pointPay c u ≤ ((tailGroup t).profile (t.e-10):ℝ)*T*
      H6Bernoulli.probability (H6Bernoulli.bandProb (2/5) ((tailGroup t).lower (t.e-10)) w)
        (H6Bernoulli.carrierEvent C Q) := by
  obtain ⟨_, hθ, hjmin, hjmax, _, hbθ, _⟩ := actual_tail_coordinates t ht hcut
  have hG := carrier_lattice_gap t ls ht hd hmin hcross
  have hR := carrier_first_cross_rank t ls ht hmin hprev
  rw [← hCard, hθ] at hR
  rw [hθ] at hG hcCap hCap
  exact actual_tail_target_dominance (tailGroup t) (t.e-10) t.j hjmin hjmax
    C Q hCQ w (fun i hi => hbθ.trans (hWeight i hi)) hw
    c u (totalR t ls) T hc hu hcCap hR hG hCap hT0 hT

end Erdos708.H6TailGrid

#print axioms Erdos708.H6TailGrid.exponent_le_of_valueR_ge
#print axioms Erdos708.H6TailGrid.carrier_lattice_unit
#print axioms Erdos708.H6TailGrid.carrier_lattice_gap
#print axioms Erdos708.H6TailGrid.carrier_first_cross_rank
#print axioms Erdos708.H6TailGrid.tail_cutoff_iff
#print axioms Erdos708.H6TailGrid.tailGroup_unique
#print axioms Erdos708.H6TailGrid.actual_tail_coordinates
#print axioms Erdos708.H6TailGrid.price_actual_rounded_tail_carrier
