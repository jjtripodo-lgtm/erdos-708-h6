module

public import H6HeavyTrim
public import HingeOverflow
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


open scoped BigOperators

namespace Erdos708.H6ActualTrim
open Erdos708.H6

def component (a : PrimeTable) (p : ℕ) (x : ℤ) : ℝ :=
  ∑ j ∈ Finset.range a.depth, if active p j x then a.inc p j else 0

def trim (a : PrimeTable) (M : ℕ) : PrimeTable := by
  classical
  exact { a with inc := fun p j => if p^(j+1) ≤ M/30030 then a.inc p j else 0 }

theorem component_nonneg (a : PrimeTable) (h : a.Nonneg) (p : ℕ) (hp : p∈a.bases) (x : ℤ) :
    0 ≤ component a p x := by
  unfold component
  apply Finset.sum_nonneg
  intro j hj
  split
  · exact h p hp j hj
  · rfl

theorem component_le_one (a : PrimeTable) (hn : a.Nonneg) (hc : a.Capped)
    (p : ℕ) (hp : p∈a.bases) (x : ℤ) :
    component a p x ≤ 1 := by
  unfold component
  apply le_trans _ (hc p hp)
  apply Finset.sum_le_sum
  intro j hj
  split
  · rfl
  · exact hn p hp j hj

theorem component_positive_divides (a : PrimeTable) (p k : ℕ)
    (h : 0 < component a p (k : ℤ)) : p ∣ k := by
  by_contra hnd
  have hz : component a p (k:ℤ) = 0 := by
    unfold component
    apply Finset.sum_eq_zero
    intro j hj
    apply ite_eq_right
    intro ha
    have hd : ((p:ℤ)^j * (p:ℤ)) ∣ (k:ℤ) := by simpa only [active, pow_succ] using ha
    have hn : (p:ℤ) ∣ (k:ℤ) := dvd_trans (dvd_mul_left _ _) hd
    exact hnd (by exact_mod_cast hn)
  rw [hz] at h
  exact lt_irrefl _ h

theorem trim_nonneg (a : PrimeTable) (h : a.Nonneg) (M : ℕ) : (trim a M).Nonneg := by
  intro p hp j hj
  change 0 ≤ (if p^(j+1)≤M/30030 then a.inc p j else 0)
  split
  · exact h p hp j hj
  · rfl

theorem trim_capped (a : PrimeTable) (h : a.Nonneg) (hc : a.Capped) (M : ℕ) :
    (trim a M).Capped := by
  intro p hp
  apply le_trans _ (hc p hp)
  apply Finset.sum_le_sum
  intro j hj
  change (if p^(j+1)≤M/30030 then a.inc p j else 0) ≤ a.inc p j
  split
  · rfl
  · exact h p hp j hj

theorem trim_eval_le (a : PrimeTable) (h : a.Nonneg) (M : ℕ) (x : ℤ) :
    (trim a M).eval x ≤ a.eval x := by
  unfold PrimeTable.eval
  change (∑ p ∈ a.bases, ∑ j ∈ Finset.range a.depth,
            if active p j x then (if p^(j+1)≤M/30030 then a.inc p j else 0) else 0) ≤ _
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro j hj
  by_cases ha : active p j x
  · simp only [ha,ite_true]
    split
    · rfl
    · exact h p hp j hj
  · simp [ha]

theorem eval_le_support (a : PrimeTable) (h : a.Nonneg) (hc : a.Capped) (x : ℤ) :
    a.eval x ≤ ((a.bases.filter (fun p => 0 < component a p x)).card : ℝ) := by
  classical
  have hs : a.eval x = ∑ p ∈ a.bases.filter (fun p => 0 < component a p x), component a p x := by
    change (∑ p ∈ a.bases, component a p x) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have h0 := component_nonneg a h p hp x
    split
    · rfl
    · linarith
  rw [hs]
  calc
    _ ≤ ∑ _p ∈ a.bases.filter (fun p => 0 < component a p x), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact component_le_one a h hc p (Finset.mem_filter.mp hp).1 x
    _ = _ := by simp

/-- At a truly hot positive source, every nonzero active atom already lies
    within the 30030 cutoff. The proof extracts six distinct other
    genuine prime bases from the hot finite support. -/
theorem hot_large_atom_zero (a : PrimeTable) (hn : a.Nonneg) (hc : a.Capped)
    (k M : ℕ) (hk : 0 < k) (hkM : k ≤ M)
    (hhot : 6 < a.eval (k:ℤ)) (p j : ℕ) (hp : p∈a.bases)
    (_hj : j ∈ Finset.range a.depth) (ha : active p j (k:ℤ))
    (hbig : M/30030 < p^(j+1)) :
    a.inc p j = 0 := by
  classical
  by_contra hne
  let support := a.bases.filter (fun q => 0 < component a q (k:ℤ))
  have hcard : 6 < support.card := by
    have hh := hhot.trans_le (eval_le_support a hn hc (k:ℤ))
    exact_mod_cast hh
  have hs_card : 6 ≤ (support.erase p).card := by
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  let others := (support.erase p).toList.take 6
  have hlen : others.length = 6 := by
    simp [others, Nat.min_eq_left hs_card]
  have hnd : others.Nodup :=
    (Finset.nodup_toList _).sublist (List.take_sublist 6 _)
  have hr : ∀ q ∈ others, q.Prime ∧ q ≠ p ∧ q ∣ k := by
    intro q hq
    have hq' : q∈support.erase p := by simpa using List.mem_of_mem_take hq
    obtain ⟨hqne,hqs⟩ := Finset.mem_erase.mp hq'
    have hq0 := Finset.mem_filter.mp hqs
    exact ⟨a.bases_prime q hq0.1,hqne,component_positive_divides a q k hq0.2⟩
  have had : p^(j+1) ∣ k := by
    have hcast : ((p^(j+1):ℕ):ℤ) ∣ (k:ℤ) := by simpa only [Nat.cast_pow, active] using ha
    exact_mod_cast hcast
  exact Erdos708.H6HeavyTrim.no_six_outside_of_large_primepower p (j+1) k M
    (a.bases_prime p hp) hk hkM hbig had others hlen hnd hr

theorem trim_source_hinge (a : PrimeTable) (hn : a.Nonneg) (hc : a.Capped)
    (k M : ℕ) (hk : 0 < k) (hkM : k ≤ M) :
    max ((trim a M).eval (k:ℤ)-6) 0 = max (a.eval (k:ℤ)-6) 0 := by
  by_cases hh : 6 < a.eval (k:ℤ)
  · congr 2
    unfold PrimeTable.eval
    change (∑ p ∈ a.bases, ∑ j ∈ Finset.range a.depth,
      if active p j (k:ℤ) then (if p^(j+1)≤M/30030 then a.inc p j else 0) else 0) = _
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro j hj
    by_cases ha : active p j (k:ℤ)
    · simp only [ha, ite_true]
      split
      · rfl
      · symm
        exact hot_large_atom_zero a hn hc k M hk hkM hh p j hp hj ha (by omega)
    · simp [ha]
  · have ht := (trim_eval_le a hn M (k:ℤ)).trans (le_of_not_gt hh)
    rw [max_eq_right (sub_nonpos.mpr ht), max_eq_right (sub_nonpos.mpr (le_of_not_gt hh))]

end Erdos708.H6ActualTrim
#print axioms Erdos708.H6ActualTrim.trim_capped
#print axioms Erdos708.H6ActualTrim.trim_eval_le
#print axioms Erdos708.H6ActualTrim.eval_le_support
#print axioms Erdos708.H6ActualTrim.hot_large_atom_zero
#print axioms Erdos708.H6ActualTrim.trim_source_hinge
