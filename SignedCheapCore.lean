module

public import SignedMass
public import PriceToCheap
public import PriceThreshold

@[expose] public section


/-! Verified signed H6-to-cheap-core adapter. Never changes physical
columns; a zero-containing interval uses the separate zero-site branch. -/

open scoped BigOperators
open Finset

namespace Erdos708.H6

theorem exists_cheap_signed_core_of_nested
    (hh : NestedHingeSix) (F : Finset ℤ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (M : ℕ) (hM : 0 < M) (L : ℤ)
    (hF : F ⊆ sourcePrefix M) (hno0 : 0 ∉ window L M) :
    ∃ w : (x : window L M) → ℝ,
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ p ∈ P, (∑ a ∈ F, (a.natAbs.factorization p : ℝ)) ≤
        ∑ x : window L M, (x.val.natAbs.factorization p : ℝ)*w x) ∧
      (∑ x : window L M, w x) ≤ 6*(F.card : ℝ) := by
  classical
  let k := 6*F.card
  let V (p : P) (x : window L M) : ℝ := (x.val.natAbs.factorization p.val : ℝ)
  let D (p : P) : ℝ := ∑ a ∈ F, (a.natAbs.factorization p.val : ℝ)
  let extend (z : (p : P) → ℝ) (p : ℕ) : ℝ := if h : p ∈ P then z ⟨p,h⟩ else 0
  have hnonneg (z : (p : P) → ℝ) (hz : ∀ p, 0 ≤ z p) (p : ℕ) (hpP : p ∈ P) :
      0 ≤ extend z p := by simpa [extend,hpP] using hz ⟨p,hpP⟩
  have hBase (z : (p : P) → ℝ) (x : ℤ) :
      (∑ p : P, z p * (x.natAbs.factorization p.val : ℝ)) =
        scoreNatBases P (extend z) x := by
    calc
      _ = ∑ p : P, (x.natAbs.factorization p.val : ℝ)*extend z p.val := by
        apply Finset.sum_congr rfl
        intro p _
        simp [extend,p.property,mul_comm]
      _ = _ := Finset.sum_coe_sort P (fun p => (x.natAbs.factorization p : ℝ)*extend z p)
  have hD (z : (p : P) → ℝ) :
      price z D = ∑ a ∈ F, scoreNatBases P (extend z) a := by
    unfold price D
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => hBase z a)
  have hW (z : (p : P) → ℝ) (x : window L M) :
      siteScore V z x = scoreNatBases P (extend z) x.val := hBase z x.val
  have hG (z : (p : P) → ℝ) (g : ℝ → ℝ) :
      (∑ x : window L M, g (siteScore V z x)) =
        ∑ x ∈ window L M, g (scoreNatBases P (extend z) x) := by
    simp_rw [hW]
    exact Finset.sum_coe_sort (window L M) (fun x : ℤ => g (scoreNatBases P (extend z) x))
  have hzBase (p : P) (x : window L M) : 0 ≤ V p x := Nat.cast_nonneg _
  have hkZero : k = 0 → ∀ p, D p = 0 := by
    intro h p
    have hc : F.card = 0 := by dsimp [k] at h; omega
    have he := Finset.card_eq_zero.mp hc
    simp [D,he]
  have hmass (z : (p : P) → ℝ) (hz : ∀ p, 0 ≤ z p) :
      price z D ≤ ∑ x : window L M, siteScore V z x := by
    rw [hD]
    have hpos (x : ℤ) : 0 ≤ scoreNatBases P (extend z) x :=
      Finset.sum_nonneg (fun p hpP => mul_nonneg (Nat.cast_nonneg _) (hnonneg z hz p hpP))
    calc
      (∑ x ∈ F, scoreNatBases P (extend z) x) ≤
          ∑ x ∈ sourcePrefix M, scoreNatBases P (extend z) x :=
        Finset.sum_le_sum_of_subset_of_nonneg hF (fun x _ _ => hpos x)
      _ ≤ ∑ x ∈ window L M, scoreNatBases P (extend z) x :=
        real_valuation_mass_prefix_le_window P hp (extend z) (hnonneg z hz) M L hno0
      _ = _ := (hG z id).symm
  have hth (z : (p : P) → ℝ) (hz : ∀ p, 0 ≤ z p) (lambda : ℝ) (hl : 0 < lambda) :
      price z D ≤ (k : ℝ)*lambda +
        ∑ x : window L M, max (siteScore V z x-lambda) 0 := by
    have hScale (x : ℤ) : scoreNatBases P (fun p => extend z p/lambda) x =
        scoreNatBases P (extend z) x /lambda := by
      unfold scoreNatBases
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p _
      rw [mul_div_assoc]
    have hA := realValuation_hinge_six_of_nested hh P hp (fun p => extend z p/lambda)
      (fun p hpP => div_nonneg (hnonneg z hz p hpP) hl.le) M hM L hno0
    change Hinge (sourcePrefix M) (window L M) (scoreNatBases P (fun p => extend z p/lambda)) 6 at hA
    unfold Hinge at hA
    simp_rw [hScale] at hA
    have h := scaled_threshold_objective F (sourcePrefix M) (window L M)
      (scoreNatBases P (extend z)) hF lambda hl hA
    rw [hD,hG z (fun w => max (w-lambda) 0)]
    simpa [k,Nat.cast_mul] using h
  obtain ⟨w, hw, hRows⟩ := exists_capped_fractional_of_thresholds V D k
    hzBase hkZero hmass hth
  refine ⟨w,hw.1,?_,?_⟩
  · intro p hpP
    simpa [D,rowMass,V] using hRows ⟨p,hpP⟩
  · simpa [k,Nat.cast_mul] using hw.2

end Erdos708.H6

#print axioms Erdos708.H6.exists_cheap_signed_core_of_nested
