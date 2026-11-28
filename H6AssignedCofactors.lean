module

public import H6RoundedRows
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6AssignedCofactors
open Erdos708.H6 Erdos708.H6AnnulusLabels Erdos708.H6SignedAnnulus
open Erdos708.H6LiteralLocalization Erdos708.H6RoundedRows

/-- Every original source is charged once to a carrier. For one carrier,
    cofactor transport preserves the exact sources and their charges. -/
theorem cofactor_charge_sum (S : Finset ℕ) (P : ℕ)
    (hP : ∀ k∈S,P∣k) (f : ℕ → ℝ) :
    (∑ k ∈ S, f k) = ∑ n ∈ S.image (fun k => k/P), f (P*n) := by
  classical
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.mul_div_cancel' (hP k hk)]
  · intro k hk l hl hh
    have he := congrArg (fun z => P*z) hh
    rwa [Nat.mul_div_cancel' (hP k hk),Nat.mul_div_cancel' (hP l hl)] at he

theorem literal_cofactor_in_prefix (k M r : ℕ) (C : Finset ℕ) (hC:C⊆r.primeFactors)
    (hk : 0<k) (hkM : k≤M)
    (hl : ∀ p∈C,k.factorization p=r.factorization p) :
    let P := carrierProduct r C
    0 < k/P ∧ k/P ≤ M/P ∧ ∀ p∈C,¬ p∣k/P := by
  classical
  let P := carrierProduct r C
  have hk0 : (k:ℤ)≠0 := by exact_mod_cast hk.ne'
  have hI : (k:ℤ)∈siteWindow 0 M := by
    change (k:ℤ)∈Finset.Ioc (0:ℤ) (0+(M:ℤ))
    simp only [Finset.mem_Ioc,zero_add]
    exact ⟨by exact_mod_cast hk,by exact_mod_cast hkM⟩
  have hBank := (annulus_iff_labels r C hC (k:ℤ) 0 M hk0).2
    ⟨hI,fun p hp => by simpa using hl p hp⟩
  simp only [anchoredBank,Finset.mem_filter,one_dvd,true_and,Finset.mem_toList] at hBank
  have hDcast : (P:ℤ)∣(k:ℤ) := hBank.2.1
  have hd : P∣k := by exact_mod_cast hDcast
  have hpos : 0 < k/P := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hc := Nat.mul_div_cancel' hd
    rw [hz,mul_zero] at hc
    omega
  have hnd : ∀ p∈C,¬p∣k/P := by
    intro p hp
    simpa only [←Int.natCast_ediv,Int.natAbs_natCast] using hBank.2.2 p hp
  exact ⟨hpos,Nat.div_le_div_right hkM,hnd⟩

theorem outside_eval_in_cofactor (a : PrimeTable) (C : Finset ℕ) (θ : ℝ) (L k r : ℕ)
    (hC : C⊆r.primeFactors) (hk : 0<k)
    (hl : ∀ p∈C,k.factorization p=r.factorization p) :
    (outsideTable a C θ L).eval (k:ℤ) =
      (outsideTable a C θ L).eval ((k/carrierProduct r C:ℕ):ℤ) := by
  let P := carrierProduct r C
  have hP := product_pos r C hC
  have hkn : k≠0 := hk.ne'
  have hPk : P∣k := by
    apply (Nat.factorization_le_iff_dvd hP.ne' hkn).1
    intro p
    rw [product_factorizations r C hC p]
    by_cases hm : p∈C
    · rw [ite_eq_left hm,hl p hm]
    · simp [hm]
  have hz : k/P≠0 := by
    intro h
    have hh := Nat.mul_div_cancel' hPk
    rw [h,mul_zero] at hh
    omega
  change (∑ p∈a.bases\C,Erdos708.H6ActualTrim.component (outsideTable a C θ L) p (k:ℤ)) =
    ∑ p∈a.bases\C,Erdos708.H6ActualTrim.component (outsideTable a C θ L) p ((k/P:ℕ):ℤ)
  apply Finset.sum_congr rfl
  intro p hp
  have hpa := Finset.mem_sdiff.mp hp
  have hpPrime := a.bases_prime p hpa.1
  apply same_label_same_component _ p hpPrime _ _
    (by exact_mod_cast hkn) (by exact_mod_cast hz)
  have he := factorization_at_quotient (k:ℤ) P (by exact_mod_cast hkn) hP
    (by exact_mod_cast hPk) p
  rw [show P.factorization p=0 by
    dsimp [P]
    rw [product_factorizations r C hC p,ite_eq_right hpa.2],zero_add] at he
  simpa only [←Int.natCast_ediv,Int.natAbs_natCast] using he

end Erdos708.H6AssignedCofactors
#print axioms Erdos708.H6AssignedCofactors.cofactor_charge_sum
#print axioms Erdos708.H6AssignedCofactors.literal_cofactor_in_prefix
#print axioms Erdos708.H6AssignedCofactors.outside_eval_in_cofactor
