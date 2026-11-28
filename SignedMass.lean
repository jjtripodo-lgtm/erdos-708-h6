module

public import HingeOverflow

@[expose] public section


/-! Verified adapter for the zero-threshold score case.  It is separate
from the H6 assertion: sums of arbitrary nonnegative prices of actual
finite valuations are dominated by every zero-free signed window. -/

open scoped BigOperators
open Finset

namespace Erdos708.H6

def scoreNatBases (P : Finset ℕ) (z : ℕ → ℝ) (x : ℤ) : ℝ :=
  ∑ p ∈ P, (x.natAbs.factorization p : ℝ)*z p

theorem real_valuation_mass_prefix_le_window
    (P : Finset ℕ) (hp : ∀ p ∈ P,p.Prime) (z : ℕ → ℝ)
    (hz : ∀ p ∈ P,0≤z p) (M : ℕ) (L : ℤ) (hno0 : 0 ∉ window L M) :
    (∑ x ∈ sourcePrefix M, scoreNatBases P z x) ≤
      ∑ x ∈ window L M, scoreNatBases P z x := by
  let J := sourcePrefix M ∪ window L M
  let D := ∑ x ∈ J, ∑ p ∈ P,x.natAbs.factorization p
  let a : PrimeTable := ⟨P,hp,D,fun p _ => z p⟩
  have ha : a.Nonneg := by
    intro p hp j hj
    exact hz p hp
  have hb (x : ℤ) (hx : x ∈ J) (hxn : x ≠ 0) :
      a.eval x = scoreNatBases P z x := by
    change (∑ p ∈ P, ∑ j ∈ Finset.range D, if active p j x then z p else 0) =
      ∑ p ∈ P, (x.natAbs.factorization p : ℝ)*z p
    apply Finset.sum_congr rfl
    intro p hpP
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    change (depthCount p D x : ℝ)*z p = (x.natAbs.factorization p : ℝ)*z p
    have h₁ : x.natAbs.factorization p ≤ ∑ q ∈ P, x.natAbs.factorization q :=
      Finset.single_le_sum (f := fun q => x.natAbs.factorization q) (fun _ _ => Nat.zero_le _) hpP
    have h₂ : (∑ q ∈ P, x.natAbs.factorization q) ≤ D :=
      Finset.single_le_sum (f := fun y => ∑ q ∈ P, y.natAbs.factorization q)
        (fun _ _ => Nat.zero_le _) hx
    have hd := le_trans h₁ h₂
    rw [depthCount_eq_factorization (hp p hpP) hxn hd]
  have hs : (∑ x ∈ sourcePrefix M, a.eval x) = ∑ x ∈ sourcePrefix M, scoreNatBases P z x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hpos : 0 < x := (Finset.mem_Ioc.mp hx).1
    exact hb x (Finset.mem_union.mpr (Or.inl hx)) (ne_of_gt hpos)
  have ht : (∑ x ∈ window L M, a.eval x) = ∑ x ∈ window L M, scoreNatBases P z x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hb x (Finset.mem_union.mpr (Or.inr hx)) (fun e => hno0 (e ▸ hx))
  have h := atom_sum_prefix_le_window a ha M L
  rwa [hs,ht] at h

end Erdos708.H6

#print axioms Erdos708.H6.real_valuation_mass_prefix_le_window
