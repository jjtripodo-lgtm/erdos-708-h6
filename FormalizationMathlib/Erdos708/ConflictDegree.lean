module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


/-!
# The occurrence-five conflict-degree bound

Requests carry an original-label owner and a finite prime support. Each
request support is contained in its owner's support; each owner contributes
at most one request containing any prime. These are precisely the invariants
of partitioning each label's full prime-power atoms into disjoint blocks.
The maximum original-label prime occurrence five then gives at most four
other requests per prime and at most four times the request support size
in total. This is derived rather than postulated as a degree assumption.
-/

namespace Erdos708.ConflictDegree

variable {R O Prime : Type} [Fintype R] [Fintype O]
  [DecidableEq R] [DecidableEq Prime]

/-- Requests conflict only when distinct and sharing at least one prime. -/
def Conflict (support : R → Finset Prime) (r s : R) : Prop :=
  s ≠ r ∧ ¬ Disjoint (support r) (support s)

instance (support : R → Finset Prime) (r s : R) : Decidable (Conflict support r s) :=
  inferInstanceAs (Decidable (s ≠ r ∧ ¬ Disjoint (support r) (support s)))

omit [DecidableEq R] in
/-- The per-prime request count cannot exceed the original-label count. -/
theorem requests_per_prime_le_five
    (owner : R → O) (support : R → Finset Prime) (originalSupport : O → Finset Prime)
    (support_inherited : ∀ r, support r ⊆ originalSupport (owner r))
    (unique_per_owner : ∀ r s p, p ∈ support r → p ∈ support s → owner r = owner s → r = s)
    (occurrence : ∀ p, (Finset.univ.filter (fun o => p ∈ originalSupport o)).card ≤ 5)
    (p : Prime) :
    (Finset.univ.filter (fun r => p ∈ support r)).card ≤ 5 := by
  apply Nat.le_trans _ (occurrence p)
  apply Finset.card_le_card_of_injOn owner
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, support_inherited r (Finset.mem_filter.mp hr).2⟩
  · intro r hr s hs same
    exact unique_per_owner r s p (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2 same

/-- Each prime in a request conflicts with at most four other requests. -/
theorem other_requests_per_prime_le_four
    (owner : R → O) (support : R → Finset Prime) (originalSupport : O → Finset Prime)
    (support_inherited : ∀ r, support r ⊆ originalSupport (owner r))
    (unique_per_owner : ∀ r s p, p ∈ support r → p ∈ support s → owner r = owner s → r = s)
    (occurrence : ∀ p, (Finset.univ.filter (fun o => p ∈ originalSupport o)).card ≤ 5)
    (r : R) (p : Prime) (member : p ∈ support r) :
    ((Finset.univ.filter (fun s => p ∈ support s)).erase r).card ≤ 4 := by
  have bound := requests_per_prime_le_five owner support originalSupport
    support_inherited unique_per_owner occurrence p
  rw [Finset.card_erase_of_mem (by simp [member])]
  omega

/-- The ordinary-request bound is derived from original-label occurrence,
not from counting repeated copies of a physical point. -/
theorem conflict_degree_le_four_support
    (owner : R → O) (support : R → Finset Prime) (originalSupport : O → Finset Prime)
    (support_inherited : ∀ r, support r ⊆ originalSupport (owner r))
    (unique_per_owner : ∀ r s p, p ∈ support r → p ∈ support s → owner r = owner s → r = s)
    (occurrence : ∀ p, (Finset.univ.filter (fun o => p ∈ originalSupport o)).card ≤ 5)
    (r : R) :
    (Finset.univ.filter (Conflict support r)).card ≤ 4 * (support r).card := by
  let others (p : Prime) := (Finset.univ.filter (fun s => p ∈ support s)).erase r
  have cover : Finset.univ.filter (Conflict support r) ⊆ (support r).biUnion others := by
    intro s hs
    obtain ⟨_, different, shared⟩ := Finset.mem_filter.mp hs
    obtain ⟨p, hpr, hps⟩ := Finset.not_disjoint_iff.mp shared
    exact Finset.mem_biUnion.mpr ⟨p, hpr, Finset.mem_erase.mpr
      ⟨different, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hps⟩⟩⟩
  have union_bound := Finset.card_biUnion_le_card_mul (support r) others 4 (by
    intro p hp
    exact other_requests_per_prime_le_four owner support originalSupport
      support_inherited unique_per_owner occurrence r p hp)
  exact (Finset.card_le_card cover).trans (by simpa [Nat.mul_comm] using union_bound)

#print axioms conflict_degree_le_four_support

end Erdos708.ConflictDegree
