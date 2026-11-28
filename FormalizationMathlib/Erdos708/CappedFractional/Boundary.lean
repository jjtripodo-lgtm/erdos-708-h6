module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# A finite box-preserving boundary step

This is a purely algebraic perturbation lemma. A nonzero direction supported
on strictly fractional coordinates can be followed to the first box boundary.
No compactness, optimizer, oracle, or assumed extreme point is used.
-/

set_option linter.unusedSectionVars false
namespace Erdos708.CappedFractional
open scoped BigOperators

variable {K X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype X] [DecidableEq X]

/-- The coordinates strictly between the two physical-site capacity bounds. -/
def fractional (x : X → K) : Finset X :=
  Finset.univ.filter (fun i => 0 < x i ∧ x i < 1)

@[simp] theorem mem_fractional (x : X → K) (i : X) :
    i ∈ fractional x ↔ 0 < x i ∧ x i < 1 := by simp [fractional]

/-- Follow a nonzero fractional-coordinate direction until one coordinate hits
zero or one, without moving an already integral coordinate. -/
theorem exists_boundary_step (x d : X → K)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hsupport : ∀ i, d i ≠ 0 → i ∈ fractional x)
    (hne : ∃ i, d i ≠ 0) :
    ∃ t : K, 0 < t ∧
      (∀ i, 0 ≤ x i + t * d i ∧ x i + t * d i ≤ 1) ∧
      ∃ i, d i ≠ 0 ∧ (x i + t * d i = 0 ∨ x i + t * d i = 1) := by
  classical
  let S := Finset.univ.filter (fun i => d i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let bound (i : X) : K := if 0 < d i then (1 - x i) / d i else x i / (-d i)
  have hpos : ∀ i ∈ S, 0 < bound i := by
    intro i hi
    have hdi : d i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hxi := (mem_fractional x i).mp (hsupport i hdi)
    by_cases hd : 0 < d i
    · simpa only [bound, if_pos hd] using div_pos (sub_pos.mpr hxi.2) hd
    · have hn : 0 < -d i := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hd) hdi)
      simpa only [bound, if_neg hd] using div_pos hxi.1 hn
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S bound hS
  refine ⟨bound i, hpos i hi, ?_, i, (Finset.mem_filter.mp hi).2, ?_⟩
  · intro j
    by_cases hd0 : d j = 0
    · simpa only [hd0, mul_zero, add_zero] using hx j
    have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hd0⟩
    have hb := hmin j hj
    have ht : 0 ≤ bound i := (hpos i hi).le
    by_cases hd : 0 < d j
    · have hmul : bound i * d j ≤ 1 - x j := by
        apply (le_div_iff₀ hd).mp
        simpa only [bound, if_pos hd] using hb
      have hnonneg := mul_nonneg ht hd.le
      constructor <;> linarith [(hx j).1]
    · have hn : 0 < -d j := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hd) hd0)
      have hmul : bound i * (-d j) ≤ x j := by
        apply (le_div_iff₀ hn).mp
        simpa only [bound, if_neg hd] using hb
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hd)
      constructor <;> nlinarith [(hx j).2]
  · have hdi : d i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_cases hd : 0 < d i
    · right
      dsimp only [bound]
      rw [if_pos hd, div_mul_cancel₀ _ hdi]
      ring
    · left
      dsimp only [bound]
      rw [if_neg hd]
      have h : x i / (-d i) * (-d i) = x i := div_mul_cancel₀ _ (neg_ne_zero.mpr hdi)
      nlinarith

/-- A boundary step strictly decreases the number of fractional coordinates. -/
theorem fractional_step_card_lt (x d : X → K) (t : K)
    (hsupport : ∀ i, d i ≠ 0 → i ∈ fractional x)
    (hboundary : ∃ i, d i ≠ 0 ∧ (x i + t * d i = 0 ∨ x i + t * d i = 1)) :
    (fractional (fun i => x i + t * d i)).card < (fractional x).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro j hj
    by_cases hd : d j = 0
    · rw [mem_fractional] at hj ⊢
      simpa only [hd, mul_zero, add_zero] using hj
    · exact hsupport j hd
  · obtain ⟨i, hi, hb⟩ := hboundary
    intro heq
    have hm := heq.symm ▸ hsupport i hi
    have hfrac := (mem_fractional (fun j => x j + t * d j) i).mp hm
    rcases hb with hb | hb <;> rw [hb] at hfrac <;> linarith [hfrac.1, hfrac.2]

end Erdos708.CappedFractional
