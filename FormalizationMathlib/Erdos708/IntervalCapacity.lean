module

public import FormalizationMathlib.Erdos708.SingletonMatching

@[expose] public section


/-!
# Unbounded interval capacity for ordinary request factors

A positive factor q with n*q≤M has at least n distinct multiples in every
M-entry integer interval. The proof explicitly shifts the n positive
multiples q,2q,...,nq. No phase enumeration or floor approximation is used.
-/

namespace Erdos708.IntervalCapacity

/-- Every translated M-entry interval contains at least n multiples of q
when n*q≤M, including negative intervals and those containing zero. -/
theorem multiples_card_ge (start M q : Int) (n : Nat)
    (positive : 0 < q) (capacity : (n : Int) * q ≤ M) :
    n ≤ ((Finset.Ico start (start + M)).filter (fun x => q ∣ x)).card := by
  classical
  rw [← Finset.card_range n]
  let translate (i : Nat) := SingletonMatching.shiftMultiple start q (((i : Int) + 1) * q)
  apply Finset.card_le_card_of_injOn translate
  · intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have step_pos : 0 < (i : Int) + 1 := by omega
    have step_le : (i : Int) + 1 ≤ (n : Int) := by omega
    have value_pos := Int.mul_pos step_pos positive
    have value_le : ((i : Int) + 1) * q ≤ M :=
      (Int.mul_le_mul_of_nonneg_right step_le (Int.le_of_lt positive)).trans capacity
    have spec := SingletonMatching.shiftMultiple_spec start M q _ positive value_pos value_le
      (Int.dvd_mul_left ((i : Int) + 1) q)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨spec.1, spec.2.1⟩, spec.2.2⟩
  · intro i _ j _ equal
    have products := SingletonMatching.shiftMultiple_injective start q equal
    have indices := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt positive) products
    omega

#print axioms multiples_card_ge

end Erdos708.IntervalCapacity
