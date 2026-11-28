module

public import FormalizationMathlib.Erdos708.PrimeBaseTransfer.FreshPlacement
public import FormalizationMathlib.Erdos708.PlacedProduct

@[expose] public section


/-!
# Product accounting for overlapping physical covers

Only the required target products must be coprime. The physical covers may
overlap, and surplus prime valuations on their sites are unrestricted.
-/

namespace Erdos708.PrimeBaseTransfer

/-- Two coprime natural target products may share arbitrary integer sites. -/
theorem coprime_cover_union
    (P Q : Nat) (C U : Finset Int) (coprime : Nat.Coprime P Q)
    (core : (P : Int) ∣ ∏ t ∈ C, t)
    (rough : (Q : Int) ∣ ∏ t ∈ U, t) :
    ((P * Q : Nat) : Int) ∣ ∏ t ∈ C ∪ U, t := by
  apply Int.ofNat_dvd_left.mpr
  apply coprime.mul_dvd_of_dvd_of_dvd
  · apply Int.ofNat_dvd_left.mp
    exact core.trans (Finset.prod_dvd_prod_of_subset C (C ∪ U) id
      Finset.subset_union_left)
  · apply Int.ofNat_dvd_left.mp
    exact rough.trans (Finset.prod_dvd_prod_of_subset U (C ∪ U) id
      Finset.subset_union_right)

/-- Prime-base separation guarantees exactly the coprimality needed by
`coprime_cover_union`, without any restriction on surplus valuations. -/
theorem coprime_of_base_separation
    (P Q L : Nat)
    (core : ∀ p, Nat.Prime p → p ∣ P → p ≤ L)
    (rough : ∀ p, Nat.Prime p → p ∣ Q → L < p) :
    Nat.Coprime P Q := by
  apply Nat.coprime_of_dvd
  intro p hp hpP hpQ
  have hsmall := core p hp hpP
  have hlarge := rough p hp hpQ
  omega

/-- Core and rough-atom covers can overlap; all remaining cofactors are
placed on fresh distinct sites. Cardinalities refer to actual site finsets. -/
theorem physical_transfer
    {R : Type} [Fintype R]
    (P Q : Nat) (C U : Finset Int) (factor : R → Nat)
    (start M : Int) (H : Nat)
    (core_bounds : ∀ t ∈ C, start ≤ t ∧ t < start + M)
    (rough_bounds : ∀ t ∈ U, start ≤ t ∧ t < start + M)
    (core : (P : Int) ∣ ∏ t ∈ C, t)
    (rough : (Q : Int) ∣ ∏ t ∈ U, t)
    (coprime : Nat.Coprime P Q)
    (positive : ∀ r, 0 < factor r)
    (capacity : ∀ r, (H : Int) * (factor r : Int) ≤ M)
    (budget : C.card + U.card + Fintype.card R ≤ H) :
    ∃ B : Finset Int,
      (∀ t ∈ B, start ≤ t ∧ t < start + M) ∧
      B.card ≤ H ∧
      (((P * Q) * ∏ r, factor r : Nat) : Int) ∣ ∏ t ∈ B, t := by
  classical
  have union_budget : (C ∪ U).card + Fintype.card R ≤ H := by
    have h := Finset.card_union_le C U
    omega
  obtain ⟨f, injective, hf⟩ :=
    fresh_integer_multiples (C ∪ U) factor start M H positive capacity union_budget
  let D := Finset.univ.image f
  have hd_bounds : ∀ t ∈ D, start ≤ t ∧ t < start + M := by
    intro t ht
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(hf r).1, (hf r).2.1⟩
  have disjoint : Disjoint (C ∪ U) D := by
    apply Finset.disjoint_left.mpr
    intro t ht hd
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hd
    exact (hf r).2.2.2 ht
  have d_cover : ((∏ r, factor r : Nat) : Int) ∣ ∏ t ∈ D, t := by
    apply PlacedProduct.product_dvd_image factor f (fun r => (hf r).2.2.1)
    intro r s ne equal
    exact False.elim (ne (injective equal))
  refine ⟨(C ∪ U) ∪ D, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with hcu | hd
    · rcases Finset.mem_union.mp hcu with hc | hu
      · exact core_bounds t hc
      · exact rough_bounds t hu
    · exact hd_bounds t hd
  · have hc := Finset.card_union_le (C ∪ U) D
    have hd : D.card ≤ Fintype.card R := Finset.card_image_le
    omega
  · rw [Finset.prod_union disjoint]
    simpa only [Nat.cast_mul] using
      mul_dvd_mul (coprime_cover_union P Q C U coprime core rough) d_cover

#print axioms coprime_cover_union
#print axioms coprime_of_base_separation
#print axioms physical_transfer

end Erdos708.PrimeBaseTransfer
