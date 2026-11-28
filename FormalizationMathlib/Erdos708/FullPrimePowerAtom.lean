module

public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section


/-! # Metadata retained on every full prime-power atom -/

namespace Erdos708

/-- A positive power of a natural prime. In a label decomposition the exponent
will be the full multiplicity `Nat.factorization label base`. -/
structure FullPrimePowerAtom where
  base : Nat
  exponent : Nat
  prime : Nat.Prime base
  exponent_pos : 0 < exponent
  deriving DecidableEq

namespace FullPrimePowerAtom

def value (a : FullPrimePowerAtom) : Nat := a.base ^ a.exponent

theorem value_ge_two (a : FullPrimePowerAtom) : 2 ≤ a.value :=
  a.prime.two_le.trans (Nat.le_pow a.exponent_pos)

theorem base_dvd_value (a : FullPrimePowerAtom) : a.base ∣ a.value :=
  dvd_pow_self _ (Nat.ne_of_gt a.exponent_pos)

theorem base_eq_of_value_eq (a b : FullPrimePowerAtom) (h : a.value = b.value) :
    a.base = b.base := by
  have hd : a.base ∣ b.base ^ b.exponent := by
    change a.base ∣ b.value
    rw [← h]
    exact a.base_dvd_value
  exact (Nat.prime_dvd_prime_iff_eq a.prime b.prime).mp (a.prime.dvd_of_dvd_pow hd)

theorem values_coprime (a b : FullPrimePowerAtom) (h : a.base ≠ b.base) :
    Nat.Coprime a.value b.value :=
  ((Nat.coprime_primes a.prime b.prime).mpr h).pow _ _

#print axioms value_ge_two
#print axioms base_dvd_value
#print axioms base_eq_of_value_eq
#print axioms values_coprime

end FullPrimePowerAtom
end Erdos708
