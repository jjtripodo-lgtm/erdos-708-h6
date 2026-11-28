module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Lean.Elab.Tactic.Omega

@[expose] public section


/-! Uncompiled adapter candidate, to be paired with the archived
capped prime-base consumer on one common verified toolchain. -/

namespace Erdos708.H6

/-- Exactly the archived smallPrimeCount(12*n), by its unfolding.
Membership includes 2 and otherwise only odd primes, including n=0. -/
theorem small_prime_count_12_le_6 (n : ℕ) :
    ((Finset.range (12*n+1)).filter Nat.Prime).card ≤ 6*n := by
  let S := (Finset.range (12*n+1)).filter Nat.Prime
  let f (p : ℕ) := if p=2 then 0 else p/2
  have hS (p : ℕ) (h : p ∈ S) : p ≤ 12*n ∧ Nat.Prime p := by
    have e := Finset.mem_filter.mp h
    exact ⟨by have := Finset.mem_range.mp e.1; omega,e.2⟩
  calc
    S.card ≤ (Finset.range (6*n)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro p hp
        change p ∈ S at hp
        change f p ∈ Finset.range (6*n)
        rw [Finset.mem_range]
        obtain ⟨hpb,hpp⟩ := hS p hp
        rcases hpp.eq_two_or_odd with h2 | ho
        · subst p
          change 0 < 6*n
          omega
        · have hne : p ≠ 2 := by omega
          simp [f,hne] <;> omega
      · intro p hp q hq he
        change p ∈ S at hp
        change q ∈ S at hq
        have hpp := (hS p hp).2
        have hqp := (hS q hq).2
        have hp2 := hpp.two_le
        have hq2 := hqp.two_le
        by_cases ht : p = 2 <;> by_cases hu : q = 2
        · omega
        · simp [f,ht,hu] at he
          omega
        · simp [f,ht,hu] at he
          omega
        · have hpo := hpp.eq_two_or_odd.resolve_left ht
          have hqo := hqp.eq_two_or_odd.resolve_left hu
          simp [f,ht,hu] at he
          omega
    _ = 6*n := Finset.card_range _

/-- Same signed physical integer sites, not merely matching counts. -/
theorem signed_window_endpoint_shift (b : ℤ) (M : ℕ) :
    Finset.Ioc b (b + (M : ℤ)) =
      Finset.Ico (b+1) ((b+1) + (M : ℤ)) := by
  ext x
  simp only [Finset.mem_Ioc, Finset.mem_Ico]
  omega

end Erdos708.H6

#print axioms Erdos708.H6.small_prime_count_12_le_6
#print axioms Erdos708.H6.signed_window_endpoint_shift
