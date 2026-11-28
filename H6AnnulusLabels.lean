module

public import H6LiteralLocalization
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import H6SignedAnnulus

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6AnnulusLabels
open Erdos708.H6 Erdos708.H6LiteralLocalization Erdos708.H6ActualCarriers
open Erdos708.H6SignedAnnulus

theorem product_pos (k : ℕ) (C : Finset ℕ) (hC : C⊆k.primeFactors) :
    0 < carrierProduct k C := by
  unfold carrierProduct
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hC hp)).ne_zero))

theorem product_factorizations (k : ℕ) (C : Finset ℕ) (hC : C⊆k.primeFactors) (p : ℕ) :
    (carrierProduct k C).factorization p = if p∈C then k.factorization p else 0 := by
  classical
  unfold carrierProduct
  rw [Nat.factorization_prod (g := full k) (fun q hq => pow_ne_zero _
      (Nat.prime_of_mem_primeFactors (hC hq)).ne_zero),Finsupp.finsetSum_apply]
  have he (q : ℕ) (hq : q∈C) :
      (full k q).factorization p = if q=p then k.factorization p else 0 := by
    rw [full,(Nat.prime_of_mem_primeFactors (hC hq)).factorization_pow,Finsupp.single_apply]
    by_cases h : q=p
    · subst q; simp
    · simp [h]
  calc
    _ = ∑ q ∈ C, if q=p then k.factorization p else 0 := Finset.sum_congr rfl he
    _ = _ := by simp

theorem factorization_at_quotient (x : ℤ) (P : ℕ) (hx : x≠0) (hP : 0<P)
    (hd : (P:ℤ)∣x) (p : ℕ) :
    x.natAbs.factorization p = P.factorization p + (x/(P:ℤ)).natAbs.factorization p := by
  have hf : x.natAbs = P*(x/(P:ℤ)).natAbs := by
    calc
      x.natAbs = ((P:ℤ)*(x/(P:ℤ))).natAbs :=
        congrArg Int.natAbs (Int.mul_ediv_cancel_of_dvd hd).symm
      _ = _ := by simp [Int.natAbs_mul]
  have hn : (x/(P:ℤ)).natAbs ≠ 0 := by
    intro h
    rw [h,mul_zero] at hf
    exact hx (by simpa using hf)
  nth_rw 1 [hf]
  rw [Nat.factorization_mul hP.ne' hn,Finsupp.add_apply]

/-- The actual signed target annulus means equality of the original
    p-adic exponents on selected carrier labels, not merely relaxed
    activation of a coprime cofactor. -/
theorem annulus_iff_labels (k : ℕ) (C : Finset ℕ) (hC : C⊆k.primeFactors)
    (x L : ℤ) (M : ℕ) (hx : x≠0) :
    x∈anchoredBank L M (carrierProduct k C) 1 C.toList ↔
      x∈siteWindow L M ∧ ∀ p∈C, x.natAbs.factorization p = k.factorization p := by
  classical
  let P := carrierProduct k C
  have hP : 0<P := product_pos k C hC
  have hxN : x.natAbs ≠ 0 := by simpa using hx
  simp only [anchoredBank,Finset.mem_filter,one_dvd,true_and,Finset.mem_toList]
  constructor
  · rintro ⟨hI,hd,hfree⟩
    refine ⟨hI,fun p hp => ?_⟩
    have hEq := factorization_at_quotient x P hx hP hd p
    rw [product_factorizations k C hC p, ite_eq_left hp,
      Nat.factorization_eq_zero_of_not_dvd (hfree p hp),add_zero] at hEq
    exact hEq
  · rintro ⟨hI,hlabels⟩
    have hf : P.factorization ≤ x.natAbs.factorization := by
      intro p
      rw [product_factorizations k C hC p]
      by_cases hp : p∈C
      · rw [ite_eq_left hp,hlabels p hp]
      · simp [hp]
    have hdN : P ∣ x.natAbs := (Nat.factorization_le_iff_dvd hP.ne' hxN).1 hf
    have hd : (P:ℤ)∣x := by
      rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
      exact hdN
    refine ⟨hI,hd,?_⟩
    intro p hp hdvd
    have hEq := factorization_at_quotient x P hx hP hd p
    rw [product_factorizations k C hC p,ite_eq_left hp,hlabels p hp] at hEq
    have hzf : (x/(P:ℤ)).natAbs.factorization p = 0 := by omega
    have hzN : (x/(P:ℤ)).natAbs ≠ 0 := by
      intro h
      have hh : x/(P:ℤ)=0 := by simpa using h
      have hback := Int.mul_ediv_cancel_of_dvd hd
      rw [hh,mul_zero] at hback
      exact hx hback.symm
    have hpf := (Nat.prime_of_mem_primeFactors (hC hp)).factorization_pos_of_dvd hzN hdvd
    omega

theorem same_label_same_component (a : PrimeTable) (p : ℕ) (hp : p.Prime)
    (x y : ℤ) (hx : x≠0) (hy : y≠0)
    (h : x.natAbs.factorization p = y.natAbs.factorization p) :
    Erdos708.H6ActualTrim.component a p x = Erdos708.H6ActualTrim.component a p y := by
  unfold Erdos708.H6ActualTrim.component
  apply Finset.sum_congr rfl
  intro j hj
  simp only [active_iff_lt_factorization hp hx,active_iff_lt_factorization hp hy,h]

noncomputable def outsideWeight (rs : List (ℕ×ℝ)) (x : ℤ) : ℝ :=
  (rs.map fun r => if (r.1:ℤ)∣x then r.2 else 0).sum

theorem weightedAnnulus_is_actual (L : ℤ) (M P : ℕ) (ps : List ℕ)
    (rs : List (ℕ×ℝ)) (hc : ∀ r∈rs,r.1.Coprime P) :
    weightedAnnulus L M P ps rs =
      ∑ x ∈ anchoredBank L M P 1 ps, outsideWeight rs x := by
  induction rs with
  | nil => simp [weightedAnnulus,outsideWeight]
  | cons r rs ih =>
    have hp := hc r (by simp)
    have htail := ih (fun q hq => hc q (by simp [hq]))
    unfold weightedAnnulus at *
    simp only [List.map_cons,List.sum_cons]
    rw [htail]
    unfold outsideWeight
    simp only [List.map_cons,List.sum_cons]
    rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
      outsideBank_eq_filter L M P r.1 ps hp,mul_comm r.2]

theorem signed_actual_payment (L : ℤ) (M P : ℕ) (K lam : ℝ) (ps : List ℕ)
    (rs : List (ℕ×ℝ)) (hc : ∀ r∈rs,r.1.Coprime P) :
    (∑ x ∈ anchoredBank L M P 1 ps, lam*(1-outsideWeight rs x/K)) =
      lam*(((anchoredBank L M P 1 ps).card:ℝ) - weightedAnnulus L M P ps rs/K) := by
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    weightedAnnulus_is_actual L M P ps rs hc]
  simp only [div_eq_mul_inv,Finset.sum_mul]

end Erdos708.H6AnnulusLabels
#print axioms Erdos708.H6AnnulusLabels.product_factorizations
#print axioms Erdos708.H6AnnulusLabels.factorization_at_quotient
#print axioms Erdos708.H6AnnulusLabels.annulus_iff_labels
#print axioms Erdos708.H6AnnulusLabels.same_label_same_component

#print axioms Erdos708.H6AnnulusLabels.weightedAnnulus_is_actual
#print axioms Erdos708.H6AnnulusLabels.signed_actual_payment
