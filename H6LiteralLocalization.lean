module

public import H6ComplementMinimum
public import H6ActualCarriers
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6LiteralLocalization
open Erdos708.H6ComplementMinimum Erdos708.H6ActualCarriers

def carrierProduct (k : ℕ) (C : Finset ℕ) : ℕ := ∏ p ∈ C, full k p

theorem carrier_product_dvd (k : ℕ) (C : Finset ℕ) (h : C ⊆ k.primeFactors) :
    carrierProduct k C ∣ k := by
  unfold carrierProduct
  rw [← Finset.prod_map_toList]
  exact full_bundle_dvd k C.toList (Finset.nodup_toList _) (fun p hp => h (Finset.mem_toList.mp hp))

theorem prime_le_full (k p : ℕ) (hp : p∈k.primeFactors) : p ≤ full k p := by
  obtain ⟨hpr,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have hpow : 1 ≤ k.factorization p :=
    hpr.factorization_pos_of_dvd hn hd
  unfold full
  simpa using (Nat.pow_le_pow_right hpr.pos hpow)

theorem complement_le_full (k : ℕ) (C X : Finset ℕ) (j : ℕ)
    (hCX : Disjoint C X) (hX : X ⊆ k.primeFactors) (hj : j ≤ X.card) :
    complement C j ≤ carrierProduct k X := by
  have hsrc : ∀ p∈X, p.Prime ∧ p∉C := by
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors (hX hp),
      fun h => Finset.disjoint_left.mp hCX h hp⟩
  apply (complement_le_larger_product C X j hj hsrc).trans
  unfold carrierProduct
  apply Finset.prod_le_prod
  exact fun p hp => prime_le_full k p (hX hp)

/-- At a true source k≤M, the cutoff retains every full power of an
    extra base provided at least j other genuine outside bases exist.
    The selected carrier remains a true factorization bundle. -/
theorem retained_full_of_many_others (k M : ℕ) (C X : Finset ℕ) (p j : ℕ)
    (hk : 0 < k) (hkM : k ≤ M) (hC : C ⊆ k.primeFactors) (hX : X ⊆ k.primeFactors)
    (hp : p ∈ k.primeFactors) (hCX : Disjoint C X) (hpC : p∉C) (hpX : p∉X)
    (hj : j ≤ X.card) :
    full k p ≤ M/(carrierProduct k C * complement C j) := by
  have hP : 0 < carrierProduct k C := by
    unfold carrierProduct
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun q hq =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hC hq)).ne_zero))
  have hR := complement_pos C j
  have hf := complement_le_full k C X j hCX hX hj
  have hmem : insert p (C∪X) ⊆ k.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · exact h ▸ hp
    · rcases Finset.mem_union.mp h with h | h
      · exact hC h
      · exact hX h
  have hnot : p∉C∪X := fun h =>
    (Finset.mem_union.mp h).elim hpC hpX
  have hdiv := carrier_product_dvd k (insert p (C∪X)) hmem
  unfold carrierProduct at hdiv ⊢
  rw [Finset.prod_insert hnot,Finset.prod_union hCX] at hdiv
  have hcap := (Nat.le_of_dvd hk hdiv).trans hkM
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hP hR)).2
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf)).trans hcap

/-- If m0 distinct positive outside labels are present, retain any actual
    outside base and also retain every chosen carrier factor whenever a
    numerically maximal full factor is outside the carrier. -/
theorem retained_full_from_positive_outside (k M : ℕ) (C O : Finset ℕ) (p m0 : ℕ)
    (hk : 0 < k) (hkM : k ≤ M) (hC : C ⊆ k.primeFactors) (hO : O ⊆ k.primeFactors)
    (hp : p ∈ k.primeFactors) (hCO : Disjoint C O) (hpC : p∉C)
    (hnum : m0 ≤ O.card) :
    full k p ≤ M/(carrierProduct k C * complement C (m0-1)) := by
  have hnum' : m0-1 ≤ (O.erase p).card := by
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  refine retained_full_of_many_others k M C (O.erase p) p (m0-1) hk hkM hC
      (fun _ hq => hO ((Finset.mem_erase.mp hq).2)) hp ?_ hpC (Finset.notMem_erase _ _) hnum'
  exact Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.disjoint_left.mp hCO ha ((Finset.mem_erase.mp hb).2)

theorem sum_capped_at_card {I : Type*} (C : Finset I) (w : I → ℝ) (θ : ℝ)
    (hb : ∀ i∈C, w i ≤ θ) :
    (∑ i ∈ C, w i) ≤ (C.card:ℝ)*θ := by
  calc
    _ ≤ ∑ _i ∈ C, θ := Finset.sum_le_sum hb
    _ = _ := by simp

theorem enough_positive_outside {I : Type*} (C : Finset I) (w : I → ℝ) (θ : ℝ)
    (hθ : 0 < θ) (hb : ∀ i∈C, w i ≤ θ)
    (hh : ((96/17:ℝ)-2)/θ < (∑ i ∈ C, w i)/θ) :
    Nat.floor (((96/17:ℝ)-2)/θ)+1 ≤ C.card := by
  have ha := sum_capped_at_card C w θ hb
  have hdiv := (div_le_iff₀ hθ).2 ha
  have hx : 0 ≤ ((96/17:ℝ)-2)/θ := div_nonneg (by norm_num) hθ.le
  have hy := (Nat.floor_lt hx).2 (hh.trans_le hdiv)
  omega

theorem complement_le_source_cofactor (k M : ℕ) (C O : Finset ℕ) (j : ℕ)
    (hk : 0<k) (hkM:k≤M) (hC:C⊆k.primeFactors) (hO:O⊆k.primeFactors)
    (hd:Disjoint C O) (hj:j≤O.card) :
    complement C j ≤ M / carrierProduct k C := by
  have hP : 0 < carrierProduct k C := by
    unfold carrierProduct
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun q hq =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hC hq)).ne_zero))
  have hCO : C ∪ O ⊆ k.primeFactors := Finset.union_subset hC hO
  have hh := carrier_product_dvd k (C∪O) hCO
  have hdiv : carrierProduct k C * carrierProduct k O ∣ k := by
    unfold carrierProduct at hh ⊢
    rwa [Finset.prod_union hd] at hh
  have hbound := (Nat.le_of_dvd hk hdiv).trans hkM
  apply (Nat.le_div_iff_mul_le hP).2
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ (complement_le_full k C O j hd hO hj)).trans hbound

theorem list_capped_le_length {I : Type*} (l : List I) (w : I → ℝ) (θ : ℝ)
    (hb : ∀ i ∈ l, w i ≤ θ) :
    Erdos708.H6SourceCrossing.weightSum w l ≤ (l.length:ℝ)*θ := by
  induction l with
  | nil => simp [Erdos708.H6SourceCrossing.weightSum]
  | cons a l ih =>
    have h₁ := hb a (by simp)
    have h₂ := ih (fun x hx => hb x (by simp [hx]))
    simp only [Erdos708.H6SourceCrossing.weightSum,List.map_cons,List.sum_cons,
      List.length_cons,Nat.cast_add,Nat.cast_one] at *
    nlinarith only [h₁,h₂]

/-- Direct actual cutoff realization for a picked source carrier. The top
    label can have zero weight; it is still a genuine distinct prime factor
    and therefore contributes a physical factor to the argument. -/
theorem literal_source_cutoffs
    (a : Erdos708.H6.PrimeTable) (k M top t : ℕ) (pre post : List ℕ)
    (hk : 0 < k) (hkM : k ≤ M) (hna : a.Nonneg) (hca : a.Capped)
    (htop : top ∈ k.primeFactors) (hmax : ∀ q ∈ k.primeFactors, full k q ≤ full k top)
    (hhot : (96/17:ℝ) < score a k)
    (hcross : orderedExcept a k top = pre++[t]++post)
    (ht : 0 < rounded a k t)
    (hmass : Erdos708.H6SourceCrossing.weightSum (rounded a k) pre ≤ 1)
    (hnd : (pre++[t]++post).Nodup)
    (hmag : ∀ p ∈ pre++[t]++post, p∈k.primeFactors ∧ p≠top) :
    let C := (pre++[t]).toFinset
    let d := Nat.floor (((96/17:ℝ)-2)/(rounded a k t))
    let L := M/(carrierProduct k C * complement C d)
    (∀ p ∈ C, full k p ≤ L) ∧
    (∀ p ∈ k.primeFactors, p∉C → full k p ≤ L) ∧
    complement C (d+1) ≤ M / carrierProduct k C := by
  classical
  let C := (pre++[t]).toFinset
  let O := (top::post).toFinset
  let θ := rounded a k t
  let d := Nat.floor (((96/17:ℝ)-2)/θ)
  have hθ : 0 < θ := ht
  have hbound := original_carrier_charge a k top t pre post hna hca hhot hcross ht hmass
  dsimp at hbound
  have hU := hbound.2.1.trans_lt hbound.2.2
  have hs : Erdos708.H6SourceCrossing.weightSum
      (fun i => min (rounded a k i) θ) (top::post) ≤ ((top::post).length:ℝ)*θ :=
    list_capped_le_length _ _ θ (fun _ _ => min_le_right _ _)
  have hdiv := (div_le_iff₀ hθ).2 hs
  have hlmass : ((96/17:ℝ)-2)/θ < ((top::post).length:ℝ) := by
    apply lt_of_lt_of_le _ hdiv
    simpa [Erdos708.H6SourceCrossing.weightSum,θ] using hU
  have hmn : d+1 ≤ (top::post).length := by
    apply Nat.succ_le_iff.mpr
    exact (Nat.floor_lt (div_nonneg (by norm_num) hθ.le)).2 hlmass
  have hnd' := List.nodup_append.mp hnd
  have htopPost : top ∉ post := fun h =>
    (hmag top (by simp [h])).2 rfl
  have hOnd : (top::post).Nodup := List.nodup_cons.mpr ⟨htopPost,hnd'.2.1⟩
  have hOcard : O.card = (top::post).length := List.toFinset_card_of_nodup hOnd
  have hCO : Disjoint C O := Finset.disjoint_left.mpr fun p hpC hpO => by
    have hc : p∈pre++[t] := List.mem_toFinset.mp hpC
    have ho : p∈top::post := List.mem_toFinset.mp hpO
    rcases List.mem_cons.mp ho with ht | hp
    · exact (hmag p (List.mem_append.mpr (Or.inl hc))).2 ht
    · exact (hnd'.2.2 p hc p hp) rfl
  have hC : C ⊆ k.primeFactors := fun p hp => (hmag p (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hp)))).1
  have hO : O ⊆ k.primeFactors := fun p hp => by
    rcases List.mem_cons.mp (List.mem_toFinset.mp hp) with he | hm
    · exact he ▸ htop
    · exact (hmag p (by simp [hm])).1
  have hd : d+1 ≤ O.card := by rw [hOcard]; exact hmn
  have hret (p : ℕ) (hp : p∈k.primeFactors) (hpC : p∉C) :
    full k p ≤ M/(carrierProduct k C * complement C d) := by
    simpa using retained_full_from_positive_outside k M C O p (d+1) hk hkM hC hO hp hCO hpC hd
  have htopC : top∉C := fun hc => (hmag top (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hc)))).2 rfl
  exact ⟨fun p hp => (hmax p (hC hp)).trans (hret top htop htopC),hret,
    complement_le_source_cofactor k M C O (d+1) hk hkM hC hO hCO hd⟩

end Erdos708.H6LiteralLocalization
#print axioms Erdos708.H6LiteralLocalization.carrier_product_dvd
#print axioms Erdos708.H6LiteralLocalization.retained_full_of_many_others
#print axioms Erdos708.H6LiteralLocalization.retained_full_from_positive_outside
#print axioms Erdos708.H6LiteralLocalization.enough_positive_outside

#print axioms Erdos708.H6LiteralLocalization.literal_source_cutoffs

#print axioms Erdos708.H6LiteralLocalization.complement_le_source_cofactor
