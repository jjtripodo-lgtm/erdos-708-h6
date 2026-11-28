module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section


/-! Verified finite scalar price consumption; no LP or
old physical restoration is reproduced here. -/

open scoped BigOperators
open Finset

namespace Erdos708.H6

variable {X : Type*} [DecidableEq X]

lemma exists_ordered_top_subset (I : Finset X) (W : X → ℝ) (k : ℕ)
    (hk : k ≤ I.card) :
    ∃ S : Finset X, S ⊆ I ∧ S.card = k ∧
      ∀ x ∈ S, ∀ y ∈ I, y ∉ S → W y ≤ W x := by
  induction k generalizing I with
  | zero =>
    refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    simp
  | succ k ih =>
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image I W hne
    have hsc := Finset.card_erase_of_mem ha
    obtain ⟨S,hS,hcard,hcmp⟩ := ih (I.erase a) (by omega)
    have hnot : a ∉ S := by
      intro h
      exact (Finset.mem_erase.mp (hS h)).1 rfl
    refine ⟨insert a S,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hs
      · exact ha
      · exact (Finset.mem_erase.mp (hS hs)).2
    · rw [Finset.card_insert_of_notMem hnot,hcard]
    · intro x hx y hy hnoty
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hmax y hy
      · have hya : y ≠ a := by
          rintro rfl
          exact hnoty (Finset.mem_insert_self _ _)
        have hyS : y ∉ S := fun h => hnoty (Finset.mem_insert_of_mem h)
        exact hcmp x hx y (Finset.mem_erase.mpr ⟨hya,hy⟩) hyS

/-- Exact physical price consumer. The positive threshold condition
will be supplied by scaled additive H6, while a zero threshold uses
the separate signed prefix mass bound. -/
theorem exists_literal_score_payment (I : Finset X) (W : X → ℝ)
    (D : ℝ) (k : ℕ)
    (hwn : ∀ x ∈ I, 0 ≤ W x)
    (h0 : k=0 → D≤0)
    (hmass : D ≤ ∑ x ∈ I, W x)
    (hth : ∀ lambda : ℝ, 0 < lambda →
      D ≤ (k : ℝ)*lambda + ∑ x ∈ I, max (W x-lambda) 0) :
    ∃ S : Finset X, S ⊆ I ∧ S.card ≤ k ∧ D ≤ ∑ x ∈ S, W x := by
  by_cases hk : I.card ≤ k
  · exact ⟨I,fun _ hx => hx,hk,hmass⟩
  by_cases hk0 : k=0
  · exact ⟨∅,Finset.empty_subset _,by simp,by simpa using h0 hk0⟩
  obtain ⟨S,hS,hcard,hcmp⟩ := exists_ordered_top_subset I W k (by omega)
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image S W hne
  have hn : 0 ≤ W w := hwn w (hS hw)
  have hout (x : X) (hx : x ∈ I) (hnot : x ∉ S) : W x ≤ W w :=
    hcmp w hw x hx hnot
  refine ⟨S,hS,hcard.le,?_⟩
  by_cases hpos : 0 < W w
  · have hsum : (∑ x ∈ S, max (W x-W w) 0) =
        ∑ x ∈ S, (W x-W w) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact max_eq_left (sub_nonneg.mpr (hmin x hx))
    have hin : (∑ x ∈ S, max (W x-W w) 0) =
        ∑ x ∈ I, max (W x-W w) 0 :=
      Finset.sum_subset hS (fun x hx hnot => max_eq_right (sub_nonpos.mpr (hout x hx hnot)))
    have h := hth (W w) hpos
    rw [← hin,hsum,Finset.sum_sub_distrib] at h
    simp only [Finset.sum_const,nsmul_eq_mul,hcard] at h
    linarith
  · have he : W w = 0 := le_antisymm (le_of_not_gt hpos) hn
    have hsums : (∑ x ∈ S, W x) = ∑ x ∈ I, W x := by
      apply Finset.sum_subset hS
      intro x hx hnot
      exact le_antisymm (he ▸ hout x hx hnot) (hwn x hx)
    rwa [hsums]

end Erdos708.H6

#print axioms Erdos708.H6.exists_literal_score_payment
