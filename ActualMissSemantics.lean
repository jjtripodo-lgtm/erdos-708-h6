module

public import HeadBinSemantics
public import H6RationalProduct
public import H6RationalConstantsCore
public import Mathlib.Tactic.Ring

@[expose] public section


/-! Exact finite common-law outside miss products in the actual H6 bins.
This does not construct the physical eligible list or its cap comparison. -/

namespace H6Finite
open Erdos708

def cappedMass (theta : Rat) (xs : List Rat) : Rat :=
  (xs.map (fun x => min x theta)).sum

def eligibleProbabilityCoordinate (b x : Rat) : Rat := min (x/b) 1

def actualOutsideMiss (b : Band) (xs : List Rat) : Rat :=
  (xs.map (fun x => 1-b.α.value*eligibleProbabilityCoordinate (bandLower b) x)).prod

private theorem eligibleCoordinate_as_cap {b x : Rat} (hb : 0 < b) :
    eligibleProbabilityCoordinate b x = min x b / b := by
  unfold eligibleProbabilityCoordinate
  by_cases hx : x ≤ b
  · rw [min_eq_left hx,min_eq_left ((div_le_one hb).2 hx)]
  · have hx' : b ≤ x := le_of_not_ge hx
    rw [min_eq_right hx',min_eq_right ((le_div_iff₀ hb).2 (by simpa using hx'))]
    exact (div_self hb.ne').symm

private theorem eligible_mass_bound (xs : List Rat) {b theta : Rat} (hb : 0 < b) (ht : b ≤ theta) :
    H6RationalProduct.mass (xs.map (eligibleProbabilityCoordinate b)) ≤ cappedMass theta xs/b := by
  induction xs with
  | nil => simp [H6RationalProduct.mass,cappedMass]
  | cons x xs ih =>
    change eligibleProbabilityCoordinate b x + H6RationalProduct.mass
      (xs.map (eligibleProbabilityCoordinate b)) ≤ (min x theta+cappedMass theta xs)/b
    rw [add_div,eligibleCoordinate_as_cap hb]
    exact add_le_add (div_le_div_of_nonneg_right (min_le_min_left x ht) hb.le) ih

private theorem eligible_coordinates_unit (xs : List Rat) (hx : ∀ x∈xs, 0 ≤ x) {b : Rat}
    (hb : 0 < b) :
    ∀ y ∈ xs.map (eligibleProbabilityCoordinate b), 0 ≤ y ∧ y ≤ 1 := by
  intro y hy
  obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hy
  unfold eligibleProbabilityCoordinate
  exact ⟨le_min (div_nonneg (hx x hx') hb.le) (by norm_num), min_le_right _ _⟩

private theorem miss_is_list_product (b : Band) (xs : List Rat) :
    H6RationalProduct.miss b.α.value (xs.map (eligibleProbabilityCoordinate (bandLower b))) =
      actualOutsideMiss b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (1-b.α.value*eligibleProbabilityCoordinate (bandLower b) x)*
        H6RationalProduct.miss b.α.value (xs.map (eligibleProbabilityCoordinate (bandLower b))) =
      (1-b.α.value*eligibleProbabilityCoordinate (bandLower b) x)*actualOutsideMiss b xs
    rw [ih]

private theorem exact_grid_for_band (b : Band)
    (hb : b ∈ [band0,band1,band2,band3,band4]) :
    H6RationalConstants.gridEndpoints b.α.value (rootQ b).value = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h | h | h | h | h <;> subst b
  · exact H6RationalConstants.exact_five_grids.1
  · exact H6RationalConstants.exact_five_grids.2.1
  · exact H6RationalConstants.exact_five_grids.2.2.1
  · exact H6RationalConstants.exact_five_grids.2.2.2.1
  · exact H6RationalConstants.exact_five_grids.2.2.2.2

private theorem band_numeric_inputs (b : Band)
    (hb : b ∈ [band0,band1,band2,band3,band4]) :
    0 < bandLower b ∧ 0 < (binDen b:Rat) ∧ 0 ≤ b.α.value ∧ b.α.value ≤ 1 ∧
      0 < (rootQ b).value ∧ (binDen b:Rat)*bandLower b = 16 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h | h | h | h | h <;> subst b <;> decide +kernel

/-- At the actual k of the finite bin, the outside product of miss
probabilities is at least the same rational power used by the checker. -/
theorem actual_bin_miss_lower (b : Band) (hb : b ∈ [band0,band1,band2,band3,band4])
    (theta u : Rat) (hθ : bandLower b ≤ theta) (xs : List Rat)
    (hxs : ∀ x ∈ xs, 0 ≤ x) (hc : cappedMass theta xs ≤ u)
    (k : Nat) (hu : u < ((k+1:Nat):Rat)/(binDen b:Rat)) :
    (rootQ b).value^(k+1) ≤ actualOutsideMiss b xs := by
  obtain ⟨hB,hD,hα0,hα1,hRoot,hEq⟩ := band_numeric_inputs b hb
  have hMul := (lt_div_iff₀ hD).1 hu
  have hu' : u/(bandLower b) ≤ ((k+1:Nat):Rat)/16 := by
    apply (div_le_div_iff₀ hB (by norm_num : (0:Rat)<16)).2
    calc
      u*16 = u*((binDen b:Rat)*bandLower b) := by rw [hEq]
      _ = (u*(binDen b:Rat))*bandLower b := by ring
      _ ≤ ((k+1:Nat):Rat)*bandLower b := mul_le_mul_of_nonneg_right hMul.le hB.le
  have hsum := (eligible_mass_bound xs hB hθ).trans
    ((div_le_div_of_nonneg_right hc hB.le).trans hu')
  have hgrid := exact_grid_for_band b hb
  rw [← miss_is_list_product]
  exact H6RationalProduct.grid16_bound hα0 hα1 hRoot.le _ (eligible_coordinates_unit xs hxs hB)
    (k+1) (fun j hj => H6RationalConstants.gridEndpoints_sound hgrid j hj) hsum

private theorem replace_inverse_with_actual (b : Band) (hb : b ∈ [band0,band1,band2,band3,band4])
    (xs : List Rat) (k : Nat) {head O : Rat} (hh : 0 ≤ head)
    (hm : (rootQ b).value^(k+1) ≤ actualOutsideMiss b xs)
    (hchk : head * ((rootQ b).value)⁻¹^(k+1) ≤ O) :
    head*(actualOutsideMiss b xs)⁻¹ ≤ O := by
  have hR := (band_numeric_inputs b hb).2.2.2.2.1
  have hP : 0 < (rootQ b).value^(k+1) := pow_pos hR _
  have hM : 0 < actualOutsideMiss b xs := lt_of_lt_of_le hP hm
  have hInv := (inv_le_inv₀ hM hP).2 hm
  rw [← inv_pow] at hInv
  exact (mul_le_mul_of_nonneg_left hInv hh).trans hchk

/-- Consume the actual bin from the verified finite table, then use the
literal eligible-coordinate outside miss product in the inverse ratio. -/
theorem checked_bin_with_actual_miss
    (b : Band) (hb : b ∈ [band0,band1,band2,band3,band4]) (hBand : bandCheck b = true)
    (g O : Nat) (hg : 0 < g) (hBins : allBinsOK b g O = true)
    (theta u : Rat) (hθ : bandLower b ≤ theta) (xs : List Rat)
    (hxs : ∀ x ∈ xs, 0 ≤ x) (hc : cappedMass theta xs ≤ u)
    (hu0 : 0 ≤ u) (huK : u < b.K.value) :
    ∃ k : Nat, k < nBins b ∧
      (k:Rat)/(binDen b:Rat) ≤ u ∧ u < ((k+1:Nat):Rat)/(binDen b:Rat) ∧
      (rootQ b).value^(k+1) ≤ actualOutsideMiss b xs ∧
      (1-u/b.K.value)/(scaled g+u) * (actualOutsideMiss b xs)⁻¹ ≤
        (O:Rat)/(fixedScale:Rat) := by
  obtain ⟨k,hk,hlo,hhi,hcheck⟩ := checked_outside_bin_bound b hb hBand g O hg hBins u hu0 huK
  have hm := actual_bin_miss_lower b hb theta u hθ xs hxs hc k hhi
  have hK : 0 < b.K.value := lt_of_le_of_lt hu0 huK
  have hn : 0 ≤ 1-u/b.K.value :=
    sub_nonneg.mpr ((div_le_one hK).2 huK.le)
  have hs : 0 ≤ scaled g+u := by unfold scaled; positivity
  exact ⟨k,hk,hlo,hhi,hm,replace_inverse_with_actual b hb xs k (div_nonneg hn hs) hm hcheck⟩

/-- The real source carrier routes to its checked finite band and cell; the
outward ratio bound uses the literal rational miss product of the eligible
outside coordinates, not a separately chosen probability or bin. -/
theorem actual_carrier_with_miss
    (t : DyadicLabel) (ls : List DyadicLabel)
    (ht : t.valid) (hcut : (1:Rat)/32 ≤ t.value)
    (hvalid : ∀ d∈ls, d.valid) (hmin : ∀ d∈ls, t.value ≤ d.value)
    (hprev : (ls.map DyadicLabel.value).sum ≤ 1)
    (hcross : 1 < (ls.map DyadicLabel.value).sum+t.value) :
    ∃ (b : Band) (d : Nat) (cells : List Cell) (c : Cell),
      b ∈ [band0,band1,band2,band3,band4] ∧ bandCheck b = true ∧
      bandLower b ≤ t.value ∧
      (t.value < 2*bandLower b ∨ bandLower b = (1:Rat)/2 ∧ t.value=1) ∧
      c ∈ cells ∧ c.w = (ls.map DyadicLabel.coin).sum ∧
      ls.length+1 ≤ heightAt d c.w ∧ cellCheck primes b t.coin d c = true ∧
      ∀ (xs : List Rat), (∀ x∈xs, 0 ≤ x) → ∀ (u:Rat),
        cappedMass t.value xs ≤ u → 0≤u → u<b.K.value →
        ∃ k : Nat, k < nBins b ∧
          (k:Rat)/(binDen b:Rat) ≤ u ∧ u < ((k+1:Nat):Rat)/(binDen b:Rat) ∧
          (rootQ b).value^(k+1) ≤ actualOutsideMiss b xs ∧
          (1-u/b.K.value)/((ls.map DyadicLabel.value).sum+t.value-1+u) *
            (actualOutsideMiss b xs)⁻¹ ≤ (c.outsideCeil:Rat)/(fixedScale:Rat) := by
  obtain ⟨b,d,cells,c,hb,hBand,hθ,hup,hc,hw,hRank,hCell,hbin⟩ :=
    actual_carrier_checked_outside t ls ht hcut hvalid hmin hprev hcross
  refine ⟨b,d,cells,c,hb,hBand,hθ,hup,hc,hw,hRank,hCell,?_⟩
  intro xs hxs u hcap hu0 huK
  obtain ⟨k,hk,hlo,hhi,hcheck⟩ := hbin u hu0 huK
  have hm := actual_bin_miss_lower b hb t.value u hθ xs hxs hcap k hhi
  have hK : 0 < b.K.value := lt_of_le_of_lt hu0 huK
  have hn : 0 ≤ 1-u/b.K.value := sub_nonneg.mpr ((div_le_one hK).2 huK.le)
  have hs : 0 ≤ (ls.map DyadicLabel.value).sum+t.value-1+u := by linarith
  exact ⟨k,hk,hlo,hhi,hm,replace_inverse_with_actual b hb xs k (div_nonneg hn hs) hm hcheck⟩

#print axioms actual_bin_miss_lower
#print axioms checked_bin_with_actual_miss
#print axioms actual_carrier_with_miss

end H6Finite
