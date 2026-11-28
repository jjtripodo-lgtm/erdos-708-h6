module

public import FormalizationMathlib.Erdos708.CappedFractional.SourceSplit

@[expose] public section


/-!
# Explicit budgets for the small-prime-base fractional reduction

These are finite conditional theorems. In particular, the existence of cheap
fractional weights is not inferred from the accounting identities.
-/

namespace Erdos708.CappedFractional
open scoped BigOperators

/-- The number of prime values at most L, written as a literal finite count. -/
def smallPrimeCount (L : Nat) : Nat :=
  ((Finset.range (L + 1)).filter Nat.Prime).card

/-- Source identities are partitioned exactly into the core and rough parts. -/
theorem smallCore_card_add_roughSources (A : Finset Nat) (L : Nat) :
    (smallCore A L).card + (roughSources A L).card = A.card := by
  simpa only [roughSources, Nat.add_comm] using
    Finset.card_sdiff_add_card_eq_card (smallCore_subset A L)

/-- Only prime bases below the cutoff cost a row in the rounded core. -/
theorem core_prime_card_le (A : Finset Nat) (L : Nat)
    (hA : ∀ a ∈ A, a ≠ 0) :
    (∏ a ∈ smallCore A L, a).primeFactors.card ≤ smallPrimeCount L := by
  apply Finset.card_le_card
  intro p hp
  have hmem := Nat.mem_primeFactors.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (core_product_prime_le A L hA p hmem.1 hmem.2.1)), hmem.1⟩

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A uniform linear-plus-slack fractional core estimate propagates to the
full original source product with only the finite small-prime count added.
The coefficient must be at least two to pay the rough sources. -/
theorem source_cover_of_linear_core_bound
    (A : Finset Nat) (M L H : Nat) (start : Int) (c slack : K)
    (x : (Finset.Ico start (start + (M : Int))) → K)
    (hA : ∀ a ∈ A, 0 < a)
    (hM : ∀ a ∈ A, a ≤ M)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hcover : ∀ p ∈ (∏ a ∈ smallCore A L, a).primeFactors,
      ((∑ a ∈ smallCore A L, a.factorization p : Nat) : K) ≤
        ∑ t : (Finset.Ico start (start + (M : Int))),
          (t.val.natAbs.factorization p : K) * x t)
    (hc : 2 ≤ c)
    (hcost : (∑ t, x t) ≤ c * (smallCore A L).card + slack)
    (threshold : H ≤ L)
    (budget : c * A.card + slack + smallPrimeCount L ≤ (H : K)) :
    ∃ B : Finset Int,
      (∀ t ∈ B, start ≤ t ∧ t < start + (M : Int)) ∧
      B.card ≤ H ∧
      ((∏ a ∈ A, a : Nat) : Int) ∣ ∏ t ∈ B, t := by
  apply source_cover_of_small_core_fractional A M L H start x hA hM hx hcover threshold
  have hrows : ((∏ a ∈ smallCore A L, a).primeFactors.card : K) ≤ smallPrimeCount L := by
    exact_mod_cast core_prime_card_le A L (fun a ha => Nat.ne_of_gt (hA a ha))
  have hcards : ((smallCore A L).card : K) + (roughSources A L).card = A.card := by
    exact_mod_cast smallCore_card_add_roughSources A L
  have hrough : 2 * ((roughSources A L).card : K) ≤ c * (roughSources A L).card :=
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  nlinarith

/-- The exact two-times-source-count conclusion needs a row-compensated
fractional bound. An unqualified cost <= 2*|core| is not silently enough. -/
theorem source_cover_two_of_row_compensated_bound
    (A : Finset Nat) (M L : Nat) (start : Int)
    (x : (Finset.Ico start (start + (M : Int))) → K)
    (hA : ∀ a ∈ A, 0 < a)
    (hM : ∀ a ∈ A, a ≤ M)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hcover : ∀ p ∈ (∏ a ∈ smallCore A L, a).primeFactors,
      ((∑ a ∈ smallCore A L, a.factorization p : Nat) : K) ≤
        ∑ t : (Finset.Ico start (start + (M : Int))),
          (t.val.natAbs.factorization p : K) * x t)
    (threshold : 2 * A.card ≤ L)
    (hcost : (∑ t, x t) + (∏ a ∈ smallCore A L, a).primeFactors.card ≤
      2 * ((smallCore A L).card : K)) :
    ∃ B : Finset Int,
      (∀ t ∈ B, start ≤ t ∧ t < start + (M : Int)) ∧
      B.card ≤ 2 * A.card ∧
      ((∏ a ∈ A, a : Nat) : Int) ∣ ∏ t ∈ B, t := by
  apply source_cover_of_small_core_fractional A M L (2 * A.card) start x
    hA hM hx hcover threshold
  have hcards : ((smallCore A L).card : K) + (roughSources A L).card = A.card := by
    exact_mod_cast smallCore_card_add_roughSources A L
  push_cast
  linarith

end Erdos708.CappedFractional
