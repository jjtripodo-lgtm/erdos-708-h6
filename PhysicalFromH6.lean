module

public import ExactBankWrapper
public import SignedCheapCore

@[expose] public section


/-! Uncompiled full physical-chain candidate conditional on the original
nested H6 proposition. This is not the universal H6 analytic proof.
The final physical consumer is the previously audited JLM bank. -/

open scoped BigOperators
open Finset

namespace Erdos708.H6

theorem original_cover_of_nested_hinge_six (hh : NestedHingeSix)
    (A : Finset ℕ) (M : ℕ) (b : ℤ)
    (hA : ∀ a ∈ A, 0 < a) (hM : ∀ a ∈ A, a ≤ M) :
    ∃ S : Finset ℤ, S ⊆ window b M ∧
      S.card ≤ 6*A.card + Erdos708.CappedFractional.smallPrimeCount (12*A.card) ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ t ∈ S, t := by
  classical
  by_cases he : A = ∅
  · refine ⟨∅,Finset.empty_subset _,by simp,by simp [he]⟩
  have hne : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  by_cases hz : 0 ∈ window b M
  · refine ⟨{0},Finset.singleton_subset_iff.mpr hz,?_,by simp⟩
    rw [Finset.card_singleton]
    omega
  have hM0 : 0 < M := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hne
    exact lt_of_lt_of_le (hA a ha) (hM a ha)
  let L := 12*A.card
  let F := Erdos708.CappedFractional.smallCore A L
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  let Fz := F.map e
  let P := (∏ a ∈ F, a).primeFactors
  have hFc : Fz.card = F.card := by simp [Fz]
  have hzF : Fz ⊆ sourcePrefix M := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    have hAs := Erdos708.CappedFractional.smallCore_subset A L ha
    apply Finset.mem_Ioc.mpr
    change (0 : ℤ) < (a : ℤ) ∧ (a : ℤ) ≤ (M : ℤ)
    exact ⟨by exact_mod_cast hA a hAs,by exact_mod_cast hM a hAs⟩
  have hp (p : ℕ) (hP : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors hP
  have hsums (p : ℕ) : (∑ a ∈ Fz,(a.natAbs.factorization p : ℝ)) =
      ∑ a ∈ F,(a.factorization p : ℝ) := by
    unfold Fz
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a _
    change ((a : ℤ).natAbs.factorization p : ℝ) = (a.factorization p : ℝ)
    rw [Int.natAbs_natCast]
  have hcheap := exists_cheap_signed_core_of_nested hh Fz P hp M hM0 b hzF hz
  have hwin : window b M = Finset.Ico (b+1) ((b+1)+(M:ℤ)) :=
    signed_window_endpoint_shift b M
  rw [hwin] at hcheap
  obtain ⟨w,hw,hrows,hcost⟩ := hcheap
  have hcheap' :
      ∃ w : (t : Finset.Ico (b+1) ((b+1)+(M:ℤ))) → ℝ,
        (∀ t,0≤w t ∧ w t≤1) ∧
        (∀ p ∈ P, ((∑ a ∈ F, a.factorization p : ℕ) : ℝ) ≤
          ∑ t : Finset.Ico (b+1) ((b+1)+(M:ℤ)),
            (t.val.natAbs.factorization p : ℝ)*w t) ∧
        (∑ t : Finset.Ico (b+1) ((b+1)+(M:ℤ)), w t) ≤ 6*(F.card : ℝ) := by
    refine ⟨w,hw,?_,?_⟩
    · intro p hpP
      have h := hrows p hpP
      rw [hsums] at h
      exact_mod_cast h
    · simpa only [hFc] using hcost
  rw [hwin]
  exact original_cover_of_cheap_core_six A M (b+1) hA hM hcheap'

end Erdos708.H6

#print axioms Erdos708.H6.original_cover_of_nested_hinge_six
