module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Divisibility.Basic

@[expose] public section


/-!
# Prime-specific singleton matching in arbitrary integer intervals

The labels are distinct positive integers at most M. A request attached to
label a is any power of a fixed positive base dividing a. Every interval of
M consecutive integers simultaneously supplies distinct physical multiples
for all requests. Neither exponents, label count, M, nor phase are bounded.

Hall's condition follows by translating the original labels using the
smallest exponent in each subset. This avoids any factorization assumption.
-/

namespace Erdos708.SingletonMatching

/-- Shift a positive multiple into an arbitrarily translated interval. -/
def shiftMultiple (start modulus value : Int) : Int :=
  value + ((start - 1) - (start - 1) % modulus)

/-- The shift is a multiple of the modulus and retains the M-entry interval
bounds for every positive input multiple at most M. -/
theorem shiftMultiple_spec (start M modulus value : Int)
    (positive : 0 < modulus) (value_pos : 0 < value)
    (value_le : value ≤ M) (multiple : modulus ∣ value) :
    start ≤ shiftMultiple start modulus value ∧
    shiftMultiple start modulus value < start + M ∧
    modulus ∣ shiftMultiple start modulus value := by
  have rem_nonneg := Int.emod_nonneg (start - 1) (Int.ne_of_gt positive)
  have rem_lt := Int.emod_lt_of_pos (start - 1) positive
  have modulus_le := Int.le_of_dvd value_pos multiple
  refine ⟨?_, ?_, ?_⟩
  · unfold shiftMultiple
    omega
  · unfold shiftMultiple
    omega
  · exact Int.dvd_add multiple Int.dvd_self_sub_emod

/-- The interval shift never identifies two different original labels. -/
theorem shiftMultiple_injective (start modulus : Int) :
    Function.Injective (shiftMultiple start modulus) := by
  intro a b h
  unfold shiftMultiple at h
  omega

/-- Full prime-specific matching, in fact valid for powers of any positive
integer base. Label identity and all exponents are retained. -/
theorem full_power_matching
    {ι : Type} [Finite ι]
    (label : ι → Int) (distinct : Function.Injective label)
    (base M start : Int) (base_pos : 0 < base)
    (exponent : ι → Nat)
    (label_pos : ∀ i, 0 < label i)
    (label_le : ∀ i, label i ≤ M)
    (power_divides : ∀ i, base ^ exponent i ∣ label i) :
    ∃ f : ι → Int, Function.Injective f ∧
      ∀ i, start ≤ f i ∧ f i < start + M ∧ base ^ exponent i ∣ f i := by
  classical
  let choices (i : ι) : Finset Int :=
    (Finset.Ico start (start + M)).filter (fun x => base ^ exponent i ∣ x)
  have hall : ∀ s : Finset ι, s.card ≤ (s.biUnion choices).card := by
    intro s
    by_cases nonempty : s.Nonempty
    · obtain ⟨i, hi, least⟩ := s.exists_min_image exponent nonempty
      let q := base ^ exponent i
      have qpos : 0 < q := Int.pow_pos base_pos
      let translate := fun j => shiftMultiple start q (label j)
      apply Finset.card_le_card_of_injOn translate
      · intro j hj
        have qdvd : q ∣ label j :=
          (pow_dvd_pow base (least j hj)).trans (power_divides j)
        have spec := shiftMultiple_spec start M q (label j) qpos
          (label_pos j) (label_le j) qdvd
        apply Finset.mem_biUnion.mpr
        refine ⟨i, hi, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨spec.1, spec.2.1⟩, spec.2.2⟩
      · intro a _ b _ equal
        exact distinct (shiftMultiple_injective start q equal)
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  obtain ⟨f, injective, member⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  refine ⟨f, injective, ?_⟩
  intro i
  have hi := Finset.mem_filter.mp (member i)
  have bounds := Finset.mem_Ico.mp hi.1
  exact ⟨bounds.1, bounds.2, hi.2⟩

#print axioms full_power_matching

end Erdos708.SingletonMatching
