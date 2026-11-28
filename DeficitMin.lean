module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
The algebraic separator from minimizing squared positive deficits.
This source does not assert existence of a minimizer in the host cube.
-/

open scoped BigOperators
open Finset

namespace Erdos708.H6

def posPart (u : ℝ) : ℝ := max u 0

/-- Uniform quadratic upper bound, valid even when the shifted
residual crosses zero. No differentiation or LP duality is used. -/
lemma posPart_sq_shift (u a : ℝ) :
    posPart (u-a)^2 ≤ posPart u^2 - 2*(posPart u)*a + a^2 := by
  unfold posPart
  by_cases hu : 0 ≤ u
  · rw [max_eq_left hu]
    have he : u^2 - 2*u*a + a^2 = (u-a)^2 := by ring
    rw [he]
    by_cases ha : 0 ≤ u-a
    · rw [max_eq_left ha]
    · rw [max_eq_right (le_of_not_ge ha)]
      nlinarith [sq_nonneg (u-a)]
  · rw [max_eq_right (le_of_not_ge hu)]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,sub_zero,zero_add]
    by_cases ha : 0 ≤ u-a
    · rw [max_eq_left ha]
      have h1 : u-a ≤ -a := by linarith [le_of_not_ge hu]
      have h2 : 0 ≤ -a := le_trans ha h1
      have hm := mul_nonneg (sub_nonneg.mpr h1) (add_nonneg h2 ha)
      nlinarith
    · rw [max_eq_right (le_of_not_ge ha)]
      nlinarith [sq_nonneg a]

def deficitSq {ι : Type*} (P : Finset ι) (u : ι → ℝ) : ℝ :=
  ∑ i ∈ P, posPart (u i)^2

def deficitDot {ι : Type*} (P : Finset ι) (u b : ι → ℝ) : ℝ :=
  ∑ i ∈ P, posPart (u i) * b i

def directionSq {ι : Type*} (P : Finset ι) (b : ι → ℝ) : ℝ :=
  ∑ i ∈ P, b i ^ 2

lemma deficitSq_step_le {ι : Type*} (P : Finset ι) (u b : ι → ℝ) (t : ℝ) :
    deficitSq P (fun i => u i - t*b i) ≤
      deficitSq P u - 2*t*deficitDot P u b + t^2*directionSq P b := by
  unfold deficitSq deficitDot directionSq
  calc
    (∑ i ∈ P, posPart (u i-t*b i)^2) ≤
        ∑ i ∈ P, (posPart (u i)^2 - (2*t)*(posPart (u i)*b i) + t^2*(b i)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := posPart_sq_shift (u i) (t*b i)
      convert hh using 1 <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]

/-- Algebraic substitute for the first directional derivative argument.
Positive priced increase along a feasible segment strictly decreases
squared positive deficit at an explicit admissible step. -/
lemma exists_deficitSq_decrease {ι : Type*} (P : Finset ι) (u b : ι → ℝ)
    (hDot : 0 < deficitDot P u b) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      deficitSq P (fun i => u i - t*b i) < deficitSq P u := by
  let B := directionSq P b
  let d := deficitDot P u b
  have hd : 0 < d := hDot
  have hB : 0 ≤ B := by
    unfold B directionSq
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (b i))
  have hB1 : 0 < B+1 := by linarith
  let t : ℝ := min 1 (d/(B+1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hd hB1)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ d/(B+1) := min_le_right _ _
  have hlin : t*(B+1) ≤ d := (le_div_iff₀ hB1).mp ht2
  have htB : t*B ≤ d := by nlinarith
  have hquad := mul_le_mul_of_nonneg_left htB ht.le
  have hprod : 0 < t*d := mul_pos ht hd
  refine ⟨t, ht, ht1, ?_⟩
  have hstep := deficitSq_step_le P u b t
  change deficitSq P (fun i => u i-t*b i) ≤ deficitSq P u - 2*t*d + t^2*B at hstep
  nlinarith only [hstep,hquad,hprod]

/-- Any residual minimizer along each available direction has a
nonpositive priced improvement in that direction, by the strict step. -/
lemma deficitDot_nonpos_at_line_min {ι : Type*} (P : Finset ι) (u b : ι → ℝ)
    (hmin : ∀ t : ℝ, 0 < t → t ≤ 1 →
      deficitSq P u ≤ deficitSq P (fun i => u i - t*b i)) :
    deficitDot P u b ≤ 0 := by
  by_contra h
  obtain ⟨t,ht,ht1,hd⟩ := exists_deficitSq_decrease P u b (lt_of_not_ge h)
  exact (not_lt_of_ge (hmin t ht ht1)) hd

end Erdos708.H6

#print axioms Erdos708.H6.deficitDot_nonpos_at_line_min
