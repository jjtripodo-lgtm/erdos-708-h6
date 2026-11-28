module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-! Narrow threshold score algebra, extracted from the locally replayed
physical audit without importing the old matching or rounding. -/

open scoped BigOperators
open Finset

namespace Erdos708.H6

lemma dual_objective_from_hinge (F P I : Finset ℤ) (W : ℤ → ℝ)
    (hFP : F ⊆ P)
    (hh : (∑ x ∈ P, max (W x-6) 0) ≤ ∑ x ∈ I, max (W x-1) 0) :
    (∑ x ∈ F, W x) - (∑ x ∈ I, max (W x-1) 0) ≤ 6*(F.card : ℝ) := by
  have hf : (∑ x ∈ F, W x) ≤ ∑ x ∈ F, (6 + max (W x-6) 0) := by
    apply Finset.sum_le_sum
    intro x _
    linarith [le_max_left (W x-6) (0 : ℝ)]
  rw [Finset.sum_add_distrib] at hf
  simp only [Finset.sum_const,nsmul_eq_mul] at hf
  have hp : (∑ x ∈ F, max (W x-6) 0) ≤ ∑ x ∈ P, max (W x-6) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hFP (fun _ _ _ => le_max_right _ _)
  linarith

/-- Rescale a genuine additive hinge at a positive score threshold.
Having the hinge for W/lambda, rather than merely for clipped W, is
why the signed overflow argument is part of the physical proof. -/
lemma scaled_threshold_objective (F P I : Finset ℤ) (W : ℤ → ℝ)
    (hFP : F ⊆ P) (lambda : ℝ) (hlambda : 0 < lambda)
    (hh : (∑ x ∈ P, max (W x/lambda-6) 0) ≤
      ∑ x ∈ I, max (W x/lambda-1) 0) :
    (∑ x ∈ F, W x) ≤ 6*(F.card : ℝ)*lambda +
      ∑ x ∈ I, max (W x-lambda) 0 := by
  have h := dual_objective_from_hinge F P I (fun x => W x/lambda) hFP hh
  have hv : (∑ x ∈ I, max (W x/lambda-1) 0) =
      (∑ x ∈ I, max (W x-lambda) 0)/lambda := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    calc
      max (W x/lambda-1) 0 = max (W x/lambda-lambda/lambda) (0/lambda) := by
        rw [div_self hlambda.ne', zero_div]
      _ = max (W x-lambda) 0 / lambda := by
        rw [← sub_div, max_div_div_right hlambda.le]
  change (∑ x ∈ F, W x/lambda) - (∑ x ∈ I, max (W x/lambda-1) 0)
      ≤ 6*(F.card : ℝ) at h
  rw [← Finset.sum_div, hv, ← sub_div] at h
  have hmul := (div_le_iff₀ hlambda).mp h
  linarith

end Erdos708.H6

#print axioms Erdos708.H6.scaled_threshold_objective
