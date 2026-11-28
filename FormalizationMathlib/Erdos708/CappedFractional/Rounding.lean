module

public import FormalizationMathlib.Erdos708.CappedFractional.Compression

@[expose] public section


/-!
# Finite capped fractional covering rounds with one additive unit per row

All coefficients may be arbitrary nonnegative elements of a linearly ordered
field. A supplied feasible fractional vector is enough; an optimum is not
required. The result selects a set of distinct physical columns.
-/

set_option linter.unusedSectionVars false
namespace Erdos708.CappedFractional
open scoped BigOperators

variable {K X R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype X] [DecidableEq X] [Fintype R]

/-- Rounding a box vector's positive coordinates costs at most its mass plus
the number of strictly fractional coordinates. -/
theorem positive_support_card_le (y : X → K)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ((Finset.univ.filter (fun i => 0 < y i)).card : K) ≤
      (∑ i, y i) + (fractional y).card := by
  classical
  have hi : ∀ i, (if 0 < y i then (1 : K) else 0) ≤
      y i + if i ∈ fractional y then 1 else 0 := by
    intro i
    by_cases hp : 0 < y i
    · by_cases hlt : y i < 1
      · rw [if_pos hp, if_pos ((mem_fractional y i).mpr ⟨hp,hlt⟩)]
        linarith
      · have heq : y i = 1 := le_antisymm (hy i).2 (le_of_not_gt hlt)
        simp [heq]
    · have heq : y i = 0 := le_antisymm (le_of_not_gt hp) (hy i).1
      simp [heq]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset X)) => hi i)
  simpa only [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter] using hsum

/-- The capped fractional-to-integral bridge, for every finite nonnegative
matrix. Its additive overhead is the number of supplied rows, not columns. -/
theorem exists_rounded_cover (a : R → X → K) (d : R → K) (x : X → K)
    (ha : ∀ r i, 0 ≤ a r i)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hcover : ∀ r, d r ≤ ∑ i, a r i * x i) :
    ∃ C : Finset X,
      (C.card : K) ≤ (∑ i, x i) + Fintype.card R ∧
      ∀ r, d r ≤ ∑ i ∈ C, a r i := by
  classical
  obtain ⟨y, hy, hrow, hcost, hfrac⟩ := exists_compressed a x hx
  let C := Finset.univ.filter (fun i => 0 < y i)
  refine ⟨C, ?_, ?_⟩
  · exact (positive_support_card_le y hy).trans
      (add_le_add hcost (Nat.cast_le.mpr hfrac))
  · intro r
    apply (hcover r).trans
    rw [← hrow r]
    calc
      (∑ i, a r i * y i) = ∑ i ∈ C, a r i * y i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ C)
        intro i _ hi
        have hn : ¬ 0 < y i := by simpa only [C, Finset.mem_filter,
          Finset.mem_univ, true_and] using hi
        have hz : y i = 0 := le_antisymm (le_of_not_gt hn) (hy i).1
        rw [hz, mul_zero]
      _ ≤ ∑ i ∈ C, a r i := Finset.sum_le_sum (fun i _ =>
        by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hy i).2 (ha r i))

end Erdos708.CappedFractional
