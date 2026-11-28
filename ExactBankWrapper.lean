module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import FormalizationMathlib.Erdos708.CappedFractional.Budget
public import BankAdapter

@[expose] public section


/-! Uncompiled integration candidate. Use the exact audited bank on the
same toolchain as this file; do not substitute differently scoped old
capped rounding or infer cheap feasibility from bookkeeping. -/

open scoped BigOperators
open Finset

namespace Erdos708.H6

/-- The actual original H6 covering conclusion, conditional solely on
the exact missing cheap fractional core for this A and signed interval. -/
theorem original_cover_of_cheap_core_six
    (A : Finset ℕ) (M : ℕ) (start : ℤ)
    (hA : ∀ a ∈ A, 0 < a) (hM : ∀ a ∈ A, a ≤ M)
    (hcheap :
      let L := 12*A.card
      let F := Erdos708.CappedFractional.smallCore A L
      let I := Finset.Ico start (start + (M : ℤ))
      ∃ w : (t : I) → ℝ,
        (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧
        (∀ p ∈ (∏ a ∈ F, a).primeFactors,
          ((∑ a ∈ F, a.factorization p : ℕ) : ℝ) ≤
            ∑ t : I, (t.val.natAbs.factorization p : ℝ)*w t) ∧
        (∑ t : I, w t) ≤ 6*(F.card : ℝ)) :
    ∃ S : Finset ℤ, S ⊆ Finset.Ico start (start+(M:ℤ)) ∧
      S.card ≤ 6*A.card + Erdos708.CappedFractional.smallPrimeCount (12*A.card) ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ t ∈ S, t := by
  let L := 12*A.card
  let H := 6*A.card + Erdos708.CappedFractional.smallPrimeCount L
  have hcount : Erdos708.CappedFractional.smallPrimeCount L ≤ 6*A.card :=
    small_prime_count_12_le_6 A.card
  have hth : H ≤ L := by
    dsimp [L] at hcount
    dsimp [H,L]
    omega
  obtain ⟨w,hcap,hcovers,hcost⟩ := hcheap
  have hbudget : (6:ℝ)*A.card+0+Erdos708.CappedFractional.smallPrimeCount L ≤ (H:ℝ) := by
    dsimp [H]
    push_cast <;> simp
  obtain ⟨S,hs,hsc,hsd⟩ := Erdos708.CappedFractional.source_cover_of_linear_core_bound
    A M L H start (6:ℝ) 0 w hA hM hcap hcovers (by
      exact_mod_cast (show (2:ℕ) ≤ 6 by decide))
    (by simpa using hcost) hth hbudget
  refine ⟨S,?_ ,hsc,hsd⟩
  intro t ht
  exact Finset.mem_Ico.mpr (hs t ht)

end Erdos708.H6

#print axioms Erdos708.H6.original_cover_of_cheap_core_six

#print axioms Erdos708.CappedFractional.source_cover_of_linear_core_bound

