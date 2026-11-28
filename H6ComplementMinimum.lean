module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Find

@[expose] public section

open scoped BigOperators

namespace Erdos708.H6ComplementMinimum

def Admitted (C X : Finset ℕ) (j : ℕ) : Prop :=
  X.card=j ∧ ∀ p ∈ X, p.Prime ∧ p∉C

theorem fresh_prime (C : Finset ℕ) : ∃ p, p.Prime ∧ p∉C := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes ((C.sup id)+1)
  refine ⟨p,hprime,?_⟩
  intro hm
  have hb : p ≤ C.sup id := Finset.le_sup (f := id) hm
  omega

theorem admitted_exists (C : Finset ℕ) (j : ℕ) : ∃ X, Admitted C X j := by
  induction j with
  | zero => exact ⟨∅, by simp [Admitted]⟩
  | succ j ih =>
    obtain ⟨X,hcard,hX⟩ := ih
    obtain ⟨p,hp,hf⟩ := fresh_prime (C∪X)
    have hnC : p∉C := fun h => hf (Finset.mem_union_left _ h)
    have hnX : p∉X := fun h => hf (Finset.mem_union_right _ h)
    refine ⟨insert p X, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnX,hcard]
    · intro q hq
      rcases Finset.mem_insert.mp hq with he | he
      · exact he ▸ ⟨hp,hnC⟩
      · exact hX q he

theorem candidate_exists (C : Finset ℕ) (j : ℕ) :
    ∃ m : ℕ, ∃ X : Finset ℕ, Admitted C X j ∧ m = ∏ p ∈ X, p := by
  obtain ⟨X,hX⟩ := admitted_exists C j
  exact ⟨_,X,hX,rfl⟩

noncomputable def complement (C : Finset ℕ) (j : ℕ) : ℕ := by
  classical
  exact Nat.find (candidate_exists C j)

theorem complement_witness (C : Finset ℕ) (j : ℕ) :
    ∃ X : Finset ℕ, Admitted C X j ∧ complement C j = ∏ p ∈ X, p := by
  classical
  unfold complement
  exact Nat.find_spec (candidate_exists C j)

theorem complement_le_product (C X : Finset ℕ) (j : ℕ) (hX : Admitted C X j) :
    complement C j ≤ ∏ p ∈ X, p := by
  classical
  unfold complement
  exact Nat.find_min' (candidate_exists C j) ⟨X,hX,rfl⟩

theorem complement_pos (C : Finset ℕ) (j : ℕ) : 0 < complement C j := by
  classical
  obtain ⟨X,hX,h⟩ := complement_witness C j
  rw [h]
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp => (hX.2 p hp).1.ne_zero))

theorem complement_le_larger_product (C X : Finset ℕ) (j : ℕ)
    (hj : j ≤ X.card) (hX : ∀ p∈X, p.Prime ∧ p∉C) :
    complement C j ≤ ∏ p ∈ X, p := by
  obtain ⟨Y,hYX,hY⟩ := Finset.exists_subset_card_eq hj
  have hY' : Admitted C Y j := ⟨hY,fun p hp => hX p (hYX hp)⟩
  refine (complement_le_product C Y j hY').trans ?_
  have hprod : (∏ p ∈ X\Y, p) * (∏ p ∈ Y, p) = ∏ p ∈ X, p := by
    simpa only [id_eq] using (Finset.prod_sdiff hYX (f := id))
  rw [← hprod]
  have hp : 1 ≤ ∏ p ∈ X\Y, p := by
    apply Nat.pos_of_ne_zero
    exact Finset.prod_ne_zero_iff.mpr (fun p pm => (hX p (Finset.mem_sdiff.mp pm).1).1.ne_zero)
  exact Nat.le_mul_of_pos_left _ hp

theorem complement_mono {C D : Finset ℕ} {j k : ℕ} (hCD : C ⊆ D) (hjk : j ≤ k) :
    complement C j ≤ complement D k := by
  obtain ⟨X,hX,hProd⟩ := complement_witness D k
  rw [hProd]
  refine complement_le_larger_product C X j (by rw [hX.1]; exact hjk) ?_
  intro p hp
  exact ⟨(hX.2 p hp).1, fun h => (hX.2 p hp).2 (hCD h)⟩

end Erdos708.H6ComplementMinimum

#print axioms Erdos708.H6ComplementMinimum.admitted_exists
#print axioms Erdos708.H6ComplementMinimum.complement_pos
#print axioms Erdos708.H6ComplementMinimum.complement_le_larger_product
#print axioms Erdos708.H6ComplementMinimum.complement_mono
