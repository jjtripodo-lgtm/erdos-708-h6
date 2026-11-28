module

public import H6DenseTransport
public import PrefixMoment

@[expose] public section


/-! Apply the grouped moment to the literal capped table, closing the dense H6 branch. -/

open Finset
open scoped BigOperators Nat

namespace Erdos708.H6DenseTransport
open Erdos708.H6 Erdos708.H6RationalAnalytic

noncomputable section


def intCastEmbed : ℕ ↪ ℤ :=
  ⟨fun n => (n : ℤ), fun _ _ h => Int.ofNat.inj h⟩

private theorem sourcePrefix_map (M : ℕ) :
    (Ioc 0 M).map intCastEmbed = sourcePrefix M := by
  ext x
  simp only [sourcePrefix, mem_map, mem_Ioc]
  change (∃ n : ℕ, (0 < n ∧ n ≤ M) ∧ (n:ℤ)=x) ↔ 0 < x ∧ x ≤ (M:ℤ)
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
  · intro hx
    have hi := Int.toNat_of_nonneg hx.1.le
    refine ⟨x.toNat, ⟨?_,?_⟩,hi⟩
    · exact_mod_cast (show (0:ℤ) < (x.toNat:ℤ) by simpa only [hi] using hx.1)
    · exact_mod_cast (show (x.toNat:ℤ) ≤ (M:ℤ) by simpa only [hi] using hx.2)

private theorem eval_nat_cast (v : PrimeTable) (n : ℕ) :
    (groupedHits v.bases.toList v.depth v.inc n).sum = v.eval (n : ℤ) := by
  unfold groupedHits PrimeTable.eval
  rw [Finset.sum_map_toList]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro j hj
  simp only [active, ← Nat.cast_pow, Int.natCast_dvd_natCast]

private theorem recMass_list (v : PrimeTable) :
    (groupedMasses v.bases.toList v.depth v.inc).sum = recMass v := by
  unfold groupedMasses recMass
  exact Finset.sum_map_toList ..

private theorem groupedHits_cube (v : PrimeTable) (hv : v.Nonneg) (hc : v.Capped) (n : ℕ) :
    ∀ x ∈ groupedHits v.bases.toList v.depth v.inc n, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  obtain ⟨p,hp,hpx⟩ := List.mem_map.1 hx
  have hp' : p ∈ v.bases := by simpa using hp
  rw [← hpx]
  constructor
  · apply sum_nonneg
    intro j hj
    split
    · exact hv p hp' j hj
    · rfl
  · apply le_trans _ (hc p hp')
    apply sum_le_sum
    intro j hj
    split
    · rfl
    · exact hv p hp' j hj

private theorem primeTable_coprime (v : PrimeTable) : v.bases.toList.Pairwise Nat.Coprime := by
  refine List.Pairwise.imp_of_mem ?_ v.bases.nodup_toList
  intro p q hp hq hn
  have hp' : p ∈ v.bases := by simpa using hp
  have hq' : q ∈ v.bases := by simpa using hq
  exact (Nat.coprime_primes (v.bases_prime _ hp') (v.bases_prime _ hq')).2 hn

theorem seventh_moment_actual (v : PrimeTable) (hv : v.Nonneg) (hc : v.Capped) (M : ℕ) :
    (∑ x ∈ sourcePrefix M, max (v.eval x-6) 0) ≤ (M:ℝ)*(recMass v)^7/5040 := by
  have hx (m : ℕ) : max (v.eval (m:ℤ)-6) 0 ≤
      elemSym (groupedHits v.bases.toList v.depth v.inc m) 7 := by
    rw [← eval_nat_cast v m]
    have hh := all_order_cube 6 7 7 (by omega) (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) _
      (groupedHits_cube v hv hc m)
    norm_num [chooseRatio, Nat.choose_self] at hh
    exact max_le (by linarith only [hh.1]) hh.2
  have hn : ∀ p ∈ v.bases.toList, 0 < p := fun p hp =>
    (v.bases_prime p (by simpa using hp)).pos
  have hn' : ∀ p ∈ v.bases.toList, ∀ j ∈ range v.depth, 0 ≤ v.inc p j :=
    fun p hp j hj => hv p (by simpa using hp) j hj
  have hbound := factorial_mul_groupedMoment_le v.bases.toList v.depth v.inc M 1 7 (by omega)
    hn hn' (primeTable_coprime v) (fun p _ => Nat.coprime_one_left p)
  rw [recMass_list] at hbound
  norm_num [groupedMoment, Nat.factorial] at hbound
  rw [← sourcePrefix_map, sum_map]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<5040)).2
  have hsum := Finset.sum_le_sum (s := Ioc 0 M) (fun m _ => hx m)
  change (∑ x ∈ Ioc 0 M, max (v.eval (x:ℤ)-6) 0)*5040 ≤ (M:ℝ)*(recMass v)^7
  linarith only [hbound,hsum]

/-- Dense branch closed on literal original signed intervals; no moment
hypothesis remains. Only the defining trim and high reciprocal mass remain. -/
theorem heavy_hinge_actual (a : PrimeTable) (M : ℕ) (L : ℤ)
    (hna : a.Nonneg) (hcap : a.Capped)
    (hcut : ∀ p ∈ a.bases, ∀ j ∈ Finset.range a.depth,
      M/30030 < p^(j+1) → a.inc p j = 0)
    (hh : (1025/1024:ℝ) ≤ recMass a) :
    Hinge (sourcePrefix M) (window L M) a.eval 6 := by
  apply heavy_of_seventh_moment a M L hna hcap hcut hh
  intro v hv hc hmass
  simpa only [hmass] using seventh_moment_actual v hv hc M

#print axioms Erdos708.H6DenseTransport.seventh_moment_actual
#print axioms Erdos708.H6DenseTransport.heavy_hinge_actual

end

end Erdos708.H6DenseTransport
