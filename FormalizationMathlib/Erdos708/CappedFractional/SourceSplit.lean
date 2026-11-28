module

public import FormalizationMathlib.Erdos708.CappedFractional.PrimeBase

@[expose] public section


/-!
# Automatic literal source partition by prime base

The source set is partitioned inside Lean. Every rough source supplies a
chosen prime base above the cutoff, its full prime-power multiplicity, and
its positive cofactor. All matching and product accounting are downstream
of the supplied capped fractional core certificate.
-/

namespace Erdos708.CappedFractional
open scoped BigOperators

/-- Sources all of whose prime bases are at most the cutoff. -/
def smallCore (A : Finset Nat) (L : Nat) : Finset Nat :=
  A.filter (fun a => ∀ p ∈ a.primeFactors, p ≤ L)

/-- The complementary original source labels, without losing identities. -/
def roughSources (A : Finset Nat) (L : Nat) : Finset Nat := A \ smallCore A L

theorem smallCore_subset (A : Finset Nat) (L : Nat) : smallCore A L ⊆ A :=
  Finset.filter_subset _ _

theorem roughSources_subset (A : Finset Nat) (L : Nat) : roughSources A L ⊆ A :=
  Finset.sdiff_subset

/-- A rough label has an actual prime divisor above the cutoff. -/
theorem exists_large_prime_of_mem_rough {A : Finset Nat} {L a : Nat}
    (ha : a ∈ roughSources A L) :
    ∃ p, Nat.Prime p ∧ p ∣ a ∧ L < p := by
  have hnot : ¬ ∀ p ∈ a.primeFactors, p ≤ L := by
    intro h
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, h⟩)
  push Not at hnot
  obtain ⟨p, hp, hL⟩ := hnot
  exact ⟨p, (Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1, hL⟩

/-- The full core product, not just each source separately, has small support. -/
theorem core_product_prime_le (A : Finset Nat) (L : Nat)
    (hA : ∀ a ∈ A, a ≠ 0) :
    ∀ p, Nat.Prime p → p ∣ ∏ a ∈ smallCore A L, a → p ≤ L := by
  intro p hp hd
  have hF : ∀ a ∈ smallCore A L, a ≠ 0 :=
    fun a ha => hA a (smallCore_subset A L ha)
  have hpos := hp.factorization_pos_of_dvd (Finset.prod_ne_zero_iff.mpr hF) hd
  rw [Nat.factorization_prod_apply hF] at hpos
  obtain ⟨a, ha, hap⟩ := Finset.sum_pos_iff.mp hpos
  have hpMem : p ∈ a.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact Nat.ne_of_gt hap
  exact (Finset.mem_filter.mp ha).2 p hpMem

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Complete literal #708 reduction to the supplied small-core fractional
certificate. Source partition, full prime-power decomposition, and all
physical-site restoration are proved, rather than input assumptions. -/
theorem source_cover_of_small_core_fractional
    (A : Finset Nat) (M L H : Nat) (start : Int)
    (x : (Finset.Ico start (start + (M : Int))) → K)
    (hA : ∀ a ∈ A, 0 < a)
    (hM : ∀ a ∈ A, a ≤ M)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hcover : ∀ p ∈ (∏ a ∈ smallCore A L, a).primeFactors,
      ((∑ a ∈ smallCore A L, a.factorization p : Nat) : K) ≤
        ∑ t : (Finset.Ico start (start + (M : Int))),
          (t.val.natAbs.factorization p : K) * x t)
    (threshold : H ≤ L)
    (budget : (∑ t, x t) + (∏ a ∈ smallCore A L, a).primeFactors.card +
      2 * (roughSources A L).card ≤ (H : K)) :
    ∃ B : Finset Int,
      (∀ t ∈ B, start ≤ t ∧ t < start + (M : Int)) ∧
      B.card ≤ H ∧
      ((∏ a ∈ A, a : Nat) : Int) ∣ ∏ t ∈ B, t := by
  classical
  let R := roughSources A L
  have hprime : ∀ r : R, ∃ p, Nat.Prime p ∧ p ∣ r.val ∧ L < p :=
    fun r => exists_large_prime_of_mem_rough r.property
  choose prime hprime using hprime
  let exponent (r : R) := r.val.factorization (prime r)
  let factor (r : R) := r.val / prime r ^ exponent r
  have heq : ∀ r, prime r ^ exponent r * factor r = r.val := by
    intro r
    exact Nat.mul_div_cancel' (Nat.ordProj_dvd r.val (prime r))
  have hpos : ∀ r : R, 0 < r.val :=
    fun r => hA r.val (roughSources_subset A L r.property)
  have hfactor : ∀ r, 0 < factor r := by
    intro r
    apply Nat.pos_of_ne_zero
    intro hz
    have he := heq r
    rw [hz, Nat.mul_zero] at he
    exact (Nat.ne_of_gt (hpos r)) he.symm
  have hF : ∀ a ∈ smallCore A L, a ≠ 0 :=
    fun a ha => Nat.ne_of_gt (hA a (smallCore_subset A L ha))
  obtain ⟨B, hB, hcard, hprod⟩ := prime_base_cover_of_fractional
    (∏ a ∈ smallCore A L, a) L H start (M : Int) x prime exponent factor
    (Finset.prod_ne_zero_iff.mpr hF) hx (by
      intro p hp
      rw [Nat.factorization_prod_apply hF]
      exact hcover p hp)
    (core_product_prime_le A L (fun a ha => Nat.ne_of_gt (hA a ha)))
    (fun r => (hprime r).1)
    (fun r => (hprime r).1.factorization_pos_of_dvd (Nat.ne_of_gt (hpos r)) (hprime r).2.1)
    (fun r => (hprime r).2.2) hfactor
    (by intro r s h; apply Subtype.ext; simpa only [heq] using h)
    (by intro r; rw [heq]; exact_mod_cast hM r.val (roughSources_subset A L r.property))
    threshold (by simpa only [Fintype.card_coe] using budget)
  have hproduct : (∏ a ∈ smallCore A L, a) *
      ∏ r : R, (prime r ^ exponent r * factor r) = ∏ a ∈ A, a := by
    simp_rw [heq]
    rw [Finset.prod_coe_sort R (fun a : Nat => a), Nat.mul_comm]
    exact Finset.prod_sdiff (smallCore_subset A L)
  refine ⟨B, hB, hcard, ?_⟩
  simpa only [hproduct] using hprod

end Erdos708.CappedFractional
