module

public import HotPrefixMoment
public import H6DensityPayment
public import MaxRankSemantics
public import Mathlib.Data.Rat.BigOperators

@[expose] public section


open Finset
open scoped BigOperators

namespace Erdos708.H6HotPrefix
open Erdos708.H6SignedAnnulus Erdos708.H6RationalAnalytic Erdos708.H6ComplementMinimum
open Erdos708.H6PrimorialMinimum

/-- Real interpretation of the exact same finite-checker D product.
No stronger hardcoded density and no underflowed natural truncation. -/
theorem checkedD_real_value (h j : ℕ) :
    (((H6Finite.D H6Finite.primes h j).value : ℚ):ℝ) =
      product (fun p => (p:ℝ)) (H6Finite.primes.take j) *
      product d ((H6Finite.primes.drop j).take h) := by
  have hp (p : ℕ) (hh : p∈H6Finite.primes) : 2≤p := ((mem_checked_primes p).1 hh).2.two_le
  rw [H6Finite.D_value_eq H6Finite.primes hp h j, ← List.map_take]
  change (((((H6Finite.primes.take j).foldl Nat.mul 1:ℕ):ℚ) *
    (((H6Finite.primes.drop j).take h).map (fun p : ℕ => ((p-1:ℕ):ℚ)/(p:ℚ))).prod : ℚ):ℝ) = _
  simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_list_prod,List.map_map,Function.comp_def]
  congr 1
  · change (((H6Finite.primes.take j).foldl (fun x y : ℕ => x*y) 1 : ℕ):ℝ) = _
    rw [← _root_.List.prod_eq_foldl]
    exact (Erdos708.H6HeavyTrim.product_cast _).symm
  · unfold product
    congr 1
    apply List.map_congr_left
    intro p hm
    have hp' := hp p (List.mem_of_mem_drop (List.mem_of_mem_take hm))
    have hs : 1≤p := by omega
    have hp0 : (p:ℝ)≠0 := by exact_mod_cast (show p≠0 by omega)
    simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one,Nat.cast_sub hs,Nat.cast_one,d]
    field_simp

theorem checkedD_actual_lower (C : Finset ℕ) (j : ℕ)
    (hC : ∀ p∈C,p.Prime) (hlen : j+C.card ≤ H6Finite.primes.length) :
    0 < (((H6Finite.D H6Finite.primes C.card j).value:ℚ):ℝ) ∧
      (((H6Finite.D H6Finite.primes C.card j).value:ℚ):ℝ) ≤ density C.toList*(complement C j:ℝ) := by
  constructor
  · exact_mod_cast H6Finite.actual_D_positive C.card j
  · rw [checkedD_real_value]
    exact Erdos708.H6DensityPayment.literal_density_compare C j hC hlen

/-- Finite source coefficient directly parameterized by the compiled
certificate's joint primorial-density product. The predecessor charge,
hot support, and reciprocal bounds still belong to a literal carrier. -/
theorem checked_hot_source_coefficient (C : Finset ℕ) (S : Finset ℤ) (ps : List ℕ)
    (depth : ℕ) (w : ℕ→ℕ→ℝ) (r v N : ℕ)
    (hpC : ∀ c∈C, c.Prime) (hp : ∀ p∈ps, p.Prime ∧ p∉C)
    (hw : ∀ p∈ps, ∀ j∈range depth, 0≤w p j) (hnd : ps.Nodup)
    (hcap : ∀ p∈ps, (∑ j∈range depth,w p j)≤1)
    (hS : S⊆siteWindow 0 N) (hC : ∀ x∈S, ∀ c∈C, ¬ c ∣ x.natAbs)
    (θ a H : ℝ) (hθ : 0≤θ)
    (hH : (groupedMasses ps depth w).sum ≤ H)
    (hr : 2≤r) (ha : (r:ℝ)-1≤a) (hrv : r≤v) (hav : a≤(v:ℝ))
    (hl : ((r:ℝ)-1)*(v:ℝ)≤(r:ℝ)*a)
    (hu : (r:ℝ)*a≤((r:ℝ)-1)*((v:ℝ)+1))
    (hh : ∀ x∈S, a < (groupedHits ps depth w x.natAbs).sum)
    (hrange : (Nat.floor a+1-r)+C.card ≤ H6Finite.primes.length)
    (charge : ℤ→ℝ)
    (hc : ∀ x∈S, charge x ≤ θ*((groupedHits ps depth w x.natAbs).sum-a)) :
    let D : ℝ := ((H6Finite.D H6Finite.primes C.card (Nat.floor a+1-r)).value:ℚ)
    (∑ x∈S, charge x) ≤ (N:ℝ)*density C.toList*epsilon θ a H D C.card r v := by
  obtain ⟨hpos,hprim⟩ := checkedD_actual_lower C _ hpC hrange
  exact hot_source_coefficient C S ps depth w r v N hpC hp hw hnd hcap hS hC
    θ a _ H hθ hpos hprim hH hr ha hrv hav hl hu hh charge hc

end Erdos708.H6HotPrefix

#print axioms Erdos708.H6HotPrefix.checkedD_real_value
#print axioms Erdos708.H6HotPrefix.checkedD_actual_lower
#print axioms Erdos708.H6HotPrefix.checked_hot_source_coefficient

namespace Erdos708.H6HotPrefix

theorem checker_fact_eq_factorial (n : ℕ) : H6Finite.fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [H6Finite.fact,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Nat.factorial_succ,mul_comm] using congrArg (fun x => x*(n+1)) ih

/-- Head-cell order uses exactly the same factorial and rounded coefficient
as the mathematical source; it does not change when the carrier rank is lower. -/
theorem epsilon_eq_checked_moment (θ a : H6Finite.Q) (h m r v : ℕ) (hv : r≤v) :
    epsilon (θ.value:ℝ) (a.value:ℝ) ((H6Finite.Hstar.value:ℝ)/(θ.value:ℝ))
      ((H6Finite.D H6Finite.primes h (m-r)).value:ℝ) h r v =
    ((H6Finite.momentAtRank (H6Finite.momentBaseValue θ a r v) (m-r) h : ℚ):ℝ) := by
  rw [epsilon_eq_factorial _ _ _ _ _ _ _ hv]
  simp only [H6Finite.momentAtRank,H6Finite.momentBaseValue,H6Finite.dCorrection,
    checker_fact_eq_factorial,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,
    Rat.cast_add,Rat.cast_one,Rat.cast_natCast,Rat.cast_ofNat]
  ring

/-- Real head-cell floor of each nonnegative extracted certificate Q. -/
theorem actual_Q_natFloor (x : H6Finite.Q) (hx : 0<x.d) :
    Nat.floor (x.value:ℝ) = H6Finite.qfloor x := by
  have hd : (0:ℝ)<(x.d:ℝ) := by exact_mod_cast hx
  have hz : 0≤(x.value:ℝ) := by unfold H6Finite.Q.value; positivity
  apply (Nat.floor_eq_iff hz).2
  simp only [H6Finite.Q.value,Rat.cast_div,Rat.cast_natCast]
  constructor
  · apply (le_div_iff₀ hd).2
    exact_mod_cast Nat.div_mul_le_self x.n x.d
  · apply (div_lt_iff₀ hd).2
    rw [← Nat.cast_one,← Nat.cast_add]
    have hn : x.n < (H6Finite.qfloor x+1)*x.d := by
      simpa only [H6Finite.qfloor,Nat.mul_comm] using Nat.lt_mul_div_succ x.n hx
    exact_mod_cast hn

end Erdos708.H6HotPrefix

#print axioms Erdos708.H6HotPrefix.checker_fact_eq_factorial
#print axioms Erdos708.H6HotPrefix.epsilon_eq_checked_moment
#print axioms Erdos708.H6HotPrefix.actual_Q_natFloor
