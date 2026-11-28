module

public import FormalizationMathlib.Erdos708.CappedFractional.Rounding
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section


/-!
# Capped fractional covers of literal signed integer products

Valuations are the natural factorization of the absolute value of each
physical integer. Products use every selected site exactly once. The
fractional hypothesis is a supplied feasible capped vector, not an asserted
optimizer or an unproved universal fractional-cost inequality.
-/

namespace Erdos708.CappedFractional
open scoped BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Absolute value commutes with a finite product, including negative sites. -/
theorem natAbs_prod (C : Finset Int) :
    (∏ t ∈ C, t).natAbs = ∏ t ∈ C, t.natAbs := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.prod_insert ha, Int.natAbs_mul, ih]

/-- Sufficient valuation inequalities recover the full natural target in a
literal signed product. All target exponents are retained. -/
theorem target_dvd_of_valuation_cover (P : Nat) (C : Finset Int)
    (hP : P ≠ 0) (hzero : 0 ∉ C)
    (hcover : ∀ p ∈ P.primeFactors,
      P.factorization p ≤ ∑ t ∈ C, t.natAbs.factorization p) :
    (P : Int) ∣ ∏ t ∈ C, t := by
  have hnonzero : ∀ t ∈ C, t.natAbs ≠ 0 := by
    intro t ht
    apply Int.natAbs_ne_zero.mpr
    intro heq
    exact hzero (heq ▸ ht)
  apply Int.natCast_dvd.mpr
  rw [natAbs_prod]
  apply (Nat.factorization_le_iff_dvd hP (Finset.prod_ne_zero_iff.mpr hnonzero)).mp
  intro p
  rw [Nat.factorization_prod_apply hnonzero]
  by_cases hp : p ∈ P.primeFactors
  · exact hcover p hp
  · have hz : P.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
    rw [hz]
    exact Nat.zero_le _

/-- Finite capped valuation rounding for an arbitrary nonzero natural target
on a zero-free signed physical-site set. The output has no repeated sites. -/
theorem exists_target_cover_of_zero_free (P : Nat) (I : Finset Int)
    (x : I → K) (hP : P ≠ 0) (hzero : 0 ∉ I)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hcover : ∀ p ∈ P.primeFactors,
      (P.factorization p : K) ≤
        ∑ t : I, (t.val.natAbs.factorization p : K) * x t) :
    ∃ C : Finset Int, C ⊆ I ∧
      (C.card : K) ≤ (∑ t : I, x t) + P.primeFactors.card ∧
      (P : Int) ∣ ∏ t ∈ C, t := by
  classical
  obtain ⟨S, hcard, hrows⟩ := exists_rounded_cover
    (fun (p : P.primeFactors) (t : I) => (t.val.natAbs.factorization p.val : K))
    (fun p : P.primeFactors => (P.factorization p.val : K)) x
    (fun _ _ => Nat.cast_nonneg _) hx (fun p => hcover p.val p.property)
  let C := S.image (fun t : I => t.val)
  have hsub : C ⊆ I := by
    intro t ht
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
    exact s.property
  refine ⟨C, hsub, ?_, ?_⟩
  · have hc : C.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    simpa only [hc, Fintype.card_coe] using hcard
  · apply target_dvd_of_valuation_cover P C hP (fun hz => hzero (hsub hz))
    intro p hp
    have hrow := hrows ⟨p, hp⟩
    have hsum : (∑ t ∈ C, t.natAbs.factorization p : Nat) =
        ∑ t ∈ S, t.val.natAbs.factorization p :=
      Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)
    rw [hsum]
    exact_mod_cast hrow

/-- The literal target-cover theorem also handles zero-containing physical
sets. The target one uses no sites; every other target has a nonempty prime
support, so the singleton zero fits the same additive-row budget. -/
theorem exists_target_cover (P : Nat) (I : Finset Int)
    (x : I → K) (hP : P ≠ 0)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hcover : ∀ p ∈ P.primeFactors,
      (P.factorization p : K) ≤
        ∑ t : I, (t.val.natAbs.factorization p : K) * x t) :
    ∃ C : Finset Int, C ⊆ I ∧
      (C.card : K) ≤ (∑ t : I, x t) + P.primeFactors.card ∧
      (P : Int) ∣ ∏ t ∈ C, t := by
  classical
  have hmass : 0 ≤ ∑ t : I, x t := Finset.sum_nonneg (fun t _ => (hx t).1)
  by_cases hone : P = 1
  · subst P
    refine ⟨∅, Finset.empty_subset I, ?_, ?_⟩
    · simpa using hmass
    · simp
  by_cases hzero : 0 ∈ I
  · have hsupport : P.primeFactors.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hempty
      exact (Nat.primeFactors_eq_empty.mp hempty).elim hP hone
    have honecard : (1 : K) ≤ P.primeFactors.card := by
      exact_mod_cast Finset.one_le_card.mpr hsupport
    refine ⟨{0}, Finset.singleton_subset_iff.mpr hzero, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      linarith
    · simp
  · exact exists_target_cover_of_zero_free P I x hP hzero hx hcover

/-- The row demands are now the sums of the full valuations of the actual
signed source labels. No distinctness of absolute values is assumed: both
a and -a, when present, contribute their complete separate multiplicities. -/
theorem exists_signed_source_cover (A I : Finset Int) (x : I → K)
    (hA : ∀ a ∈ A, a ≠ 0)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hcover : ∀ p ∈ (∏ a ∈ A, a.natAbs).primeFactors,
      ((∑ a ∈ A, a.natAbs.factorization p : Nat) : K) ≤
        ∑ t : I, (t.val.natAbs.factorization p : K) * x t) :
    ∃ C : Finset Int, C ⊆ I ∧
      (C.card : K) ≤ (∑ t : I, x t) + (∏ a ∈ A, a.natAbs).primeFactors.card ∧
      (∏ a ∈ A, a) ∣ ∏ t ∈ C, t := by
  have hnonzero : ∀ a ∈ A, a.natAbs ≠ 0 :=
    fun a ha => Int.natAbs_ne_zero.mpr (hA a ha)
  obtain ⟨C, hsub, hcard, hprod⟩ := exists_target_cover (∏ a ∈ A, a.natAbs) I x
    (Finset.prod_ne_zero_iff.mpr hnonzero) hx (by
      intro p hp
      rw [Nat.factorization_prod_apply hnonzero]
      exact hcover p hp)
  refine ⟨C, hsub, hcard, Int.natAbs_dvd.mp ?_⟩
  simpa only [natAbs_prod] using hprod

/-- Natural source labels are the common #708 specialization. The original
source set and all full prime multiplicities occur literally in the result. -/
theorem exists_natural_source_cover (A : Finset Nat) (I : Finset Int) (x : I → K)
    (hA : ∀ a ∈ A, a ≠ 0)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hcover : ∀ p ∈ (∏ a ∈ A, a).primeFactors,
      ((∑ a ∈ A, a.factorization p : Nat) : K) ≤
        ∑ t : I, (t.val.natAbs.factorization p : K) * x t) :
    ∃ C : Finset Int, C ⊆ I ∧
      (C.card : K) ≤ (∑ t : I, x t) + (∏ a ∈ A, a).primeFactors.card ∧
      ((∏ a ∈ A, a : Nat) : Int) ∣ ∏ t ∈ C, t := by
  apply exists_target_cover (∏ a ∈ A, a) I x (Finset.prod_ne_zero_iff.mpr hA) hx
  intro p hp
  rw [Nat.factorization_prod_apply hA]
  exact hcover p hp

end Erdos708.CappedFractional
