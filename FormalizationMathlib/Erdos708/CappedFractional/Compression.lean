module

public import FormalizationMathlib.Erdos708.CappedFractional.Boundary
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section


/-!
# Capped fractional compression

A finite fractional vector in the unit box can be compressed while preserving
every specified row sum and not increasing total cost. At most one coordinate
per row remains fractional. The proof uses finite-dimensional dependence and
strictly decreases a natural-number measure; no LP-duality premise is hidden.
-/

set_option linter.unusedSectionVars false
namespace Erdos708.CappedFractional
open scoped BigOperators

variable {K X R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype X] [DecidableEq X] [Fintype R]

/-- Too many fractional columns supply a nonzero row-kernel direction whose
total coordinate sum is nonpositive. -/
theorem exists_descent_direction (a : R → X → K) (x : X → K)
    (hcard : Fintype.card R < (fractional x).card) :
    ∃ d : X → K,
      (∀ i, d i ≠ 0 → i ∈ fractional x) ∧
      (∃ i, d i ≠ 0) ∧
      (∀ r, ∑ i, a r i * d i = 0) ∧
      ∑ i, d i ≤ 0 := by
  classical
  let S := fractional x
  let v : S → (R → K) := fun i r => a r i.val
  have hnot : ¬LinearIndependent K v := by
    intro h
    have hc := h.fintype_card_le_finrank
    rw [Module.finrank_pi] at hc
    simp only [Fintype.card_coe] at hc
    exact (Nat.not_lt_of_ge hc) hcard
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let d : X → K := fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0
  have dsupport : ∀ j, d j ≠ 0 → j ∈ S := by
    intro j hj
    by_contra hn
    exact hj (dif_neg hn)
  have dne : ∃ j, d j ≠ 0 := by
    refine ⟨i.val, ?_⟩
    simpa only [d, dif_pos i.property] using hi
  have drow : ∀ r, ∑ j, a r j * d j = 0 := by
    intro r
    have hgr := congrFun hg r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at hgr
    calc
      ∑ j, a r j * d j = ∑ j ∈ S, a r j * d j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro j _ hj
        simp only [d, dif_neg hj, mul_zero]
      _ = ∑ j : S, a r j.val * g j := by
        rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
        apply Finset.sum_congr rfl
        intro j _
        simp only [d, dif_pos j.property]
      _ = 0 := by simpa only [mul_comm] using hgr
  by_cases hcost : ∑ j, d j ≤ 0
  · exact ⟨d, dsupport, dne, drow, hcost⟩
  · refine ⟨fun j => -d j, ?_, ?_, ?_, ?_⟩
    · intro j hj
      exact dsupport j (neg_ne_zero.mp hj)
    · obtain ⟨j, hj⟩ := dne
      exact ⟨j, neg_ne_zero.mpr hj⟩
    · intro r
      simp only [mul_neg, Finset.sum_neg_distrib, drow r, neg_zero]
    · rw [Finset.sum_neg_distrib]
      exact neg_nonpos.mpr (le_of_lt (lt_of_not_ge hcost))

/-- Compress any finite capped vector without changing any row sum. -/
theorem exists_compressed (a : R → X → K) (x : X → K)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ y : X → K,
      (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∀ r, ∑ i, a r i * y i = ∑ i, a r i * x i) ∧
      (∑ i, y i ≤ ∑ i, x i) ∧
      (fractional y).card ≤ Fintype.card R := by
  classical
  generalize hk : (fractional x).card = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hc : (fractional x).card ≤ Fintype.card R
    · exact ⟨x, hx, fun _ => rfl, le_refl _, hc⟩
    obtain ⟨d, hsupport, hne, hrow, hcost⟩ :=
      exists_descent_direction a x (lt_of_not_ge hc)
    obtain ⟨t, ht, hbox, hboundary⟩ := exists_boundary_step x d hx hsupport hne
    let z : X → K := fun i => x i + t * d i
    have hzcard : (fractional z).card < k := by
      rw [← hk]
      exact fractional_step_card_lt x d t hsupport hboundary
    obtain ⟨y, hy, hyrow, hycost, hycard⟩ := ih _ hzcard z hbox rfl
    refine ⟨y, hy, ?_, ?_, hycard⟩
    · intro r
      rw [hyrow r]
      simp only [z, mul_add, Finset.sum_add_distrib]
      have hzrow : (∑ i, a r i * (t * d i)) = 0 := by
        calc
          (∑ i, a r i * (t * d i)) = t * ∑ i, a r i * d i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = 0 := by rw [hrow r, mul_zero]
      rw [hzrow, add_zero]
    · apply hycost.trans
      change (∑ i, (x i + t * d i)) ≤ _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hcost)

end Erdos708.CappedFractional
