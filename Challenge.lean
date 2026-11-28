module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section
open scoped BigOperators

/-- Erdős–Surányi interval product cover. For any finite set of positive
integers at most M, every M-term interval of consecutive integers has a
subset whose product is divisible by the product of the original set.
The size bound is 6 times the number of originals plus the number of
primes at most 12 times that number. This is an at-most selection bound,
not the conjectural coefficient two. -/
theorem Erdos708.cover_six (A : Finset ℕ) (M : ℕ) (L : ℤ)
    (hpos : ∀ a ∈ A, 0 < a) (hle : ∀ a ∈ A, a ≤ M) :
    ∃ S : Finset ℤ, S ⊆ Finset.Ioc L (L + (M : ℤ)) ∧
      S.card ≤ 6 * A.card + ((Finset.range (12 * A.card + 1)).filter Nat.Prime).card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ x ∈ S, x := by
  sorry
