module

public import FormalizationMathlib.Erdos708.CappedFractional.Product
public import FormalizationMathlib.Erdos708.PrimeBaseTransfer.Transfer

@[expose] public section


/-!
# Capped fractional core covers composed with prime-base restoration

The cheap feasible fractional vector is an explicit hypothesis. This module
proves the downstream physical product-cover accounting, including shared
core/rough sites and the fresh cofactor sites, without asserting that cheap
weights always exist.
-/

namespace Erdos708.CappedFractional
open scoped BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Compose actual capped valuation rounding with the verified rough-source
restoration. The additive overhead is one site per core prime base plus two
per rough source; the threshold and final integer budget are explicit. -/
theorem prime_base_cover_of_fractional
    {R : Type} [Fintype R]
    (P L H : Nat) (start M : Int)
    (x : (Finset.Ico start (start + M)) → K)
    (prime exponent factor : R → Nat)
    (hP : P ≠ 0)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hcover : ∀ p ∈ P.primeFactors,
      (P.factorization p : K) ≤
        ∑ t : (Finset.Ico start (start + M)),
          (t.val.natAbs.factorization p : K) * x t)
    (core_small : ∀ p, Nat.Prime p → p ∣ P → p ≤ L)
    (prime_is_prime : ∀ r, Nat.Prime (prime r))
    (exponent_pos : ∀ r, 0 < exponent r)
    (rough_large : ∀ r, L < prime r)
    (factor_pos : ∀ r, 0 < factor r)
    (source_distinct : Function.Injective (fun r => prime r ^ exponent r * factor r))
    (source_le : ∀ r, ((prime r ^ exponent r * factor r : Nat) : Int) ≤ M)
    (threshold : H ≤ L)
    (budget : (∑ t, x t) + P.primeFactors.card + 2 * Fintype.card R ≤ (H : K)) :
    ∃ B : Finset Int,
      (∀ t ∈ B, start ≤ t ∧ t < start + M) ∧
      B.card ≤ H ∧
      ((P * ∏ r, (prime r ^ exponent r * factor r) : Nat) : Int) ∣
        ∏ t ∈ B, t := by
  classical
  obtain ⟨C, hsub, hcard, hprod⟩ := exists_target_cover P _ x hP hx hcover
  have hbudget : C.card + 2 * Fintype.card R ≤ H := by
    have hcast : ((C.card + 2 * Fintype.card R : Nat) : K) ≤ H := by
      push_cast
      linarith
    exact_mod_cast hcast
  exact PrimeBaseTransfer.prime_base_transfer P L H C prime exponent factor start M
    (fun t ht => Finset.mem_Ico.mp (hsub ht)) hprod core_small prime_is_prime
    exponent_pos rough_large factor_pos source_distinct source_le threshold hbudget

end Erdos708.CappedFractional
