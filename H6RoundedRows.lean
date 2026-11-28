module

public import H6AnnulusLabels
public import H6RealCarrierGrid
public import H6ReciprocalRound
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6RoundedRows
open Erdos708.H6 Erdos708.H6ActualTrim Erdos708.H6DenseTransport
open Erdos708.H6ActualCarriers Erdos708.H6ReciprocalRound

noncomputable def profile (a : PrimeTable) (p n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min n a.depth), a.inc p j

theorem profile_zero (a : PrimeTable) (p : ℕ) : profile a p 0 = 0 := by simp [profile]

theorem profile_bounds (a : PrimeTable) (p : ℕ) (hp : p∈a.bases)
    (hna : a.Nonneg) (hca : a.Capped) (n : ℕ) :
    0 ≤ profile a p n ∧ profile a p n ≤ 1 := by
  unfold profile
  have hs : Finset.range (min n a.depth) ⊆ Finset.range a.depth :=
    Finset.range_mono (min_le_right n a.depth)
  refine ⟨Finset.sum_nonneg (fun j hj => hna p hp j (hs hj)),?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun j hj _ => hna p hp j hj)).trans (hca p hp)

theorem profile_mono (a : PrimeTable) (p : ℕ) (hp : p∈a.bases)
    (hna : a.Nonneg) : Monotone (profile a p) := by
  intro i j hij
  unfold profile
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_min_right _ hij))
  intro q hq _
  exact hna p hp q (Finset.range_mono (min_le_right _ _) hq)

theorem profile_succ_sub (a : PrimeTable) (p j : ℕ) (hj : j<a.depth) :
    profile a p (j+1)-profile a p j = a.inc p j := by
  unfold profile
  rw [min_eq_left (by omega : j+1≤a.depth),min_eq_left hj.le,Finset.sum_range_succ]
  ring

def valuationDepth (a : PrimeTable) (p : ℕ) (x : ℤ) : ℕ :=
  if x=0 then a.depth else min a.depth (x.natAbs.factorization p)

theorem active_indices (a : PrimeTable) (p : ℕ) (hp : p.Prime) (x : ℤ) :
    (Finset.range a.depth).filter (fun j => active p j x) =
       Finset.range (valuationDepth a p x) := by
  classical
  ext j
  by_cases h : x=0
  · subst x
    simp [active,valuationDepth]
  · simp only [Finset.mem_filter,Finset.mem_range,active_iff_lt_factorization hp h,
      valuationDepth,ite_eq_right h,lt_min_iff]

theorem component_eq_profile (a : PrimeTable) (p : ℕ) (hp : p.Prime) (x : ℤ) :
    component a p x = profile a p (valuationDepth a p x) := by
  unfold component profile
  rw [←Finset.sum_filter,active_indices a p hp x]
  have hh : valuationDepth a p x ≤ a.depth := by
    unfold valuationDepth
    split
    · exact le_rfl
    · exact min_le_left _ _
  rw [min_eq_left hh]

noncomputable def capped (a : PrimeTable) (p : ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
    min (Erdos708.H6RealRound.round (profile a p n)) θ

theorem capped_zero (a : PrimeTable) (p : ℕ) (θ : ℝ) (hθ : 0≤θ) :
    capped a p θ 0=0 := by
  have hzero : Erdos708.H6RealRound.round 0=0 := by simp [Erdos708.H6RealRound.round]
  rw [capped,profile_zero,hzero,min_eq_left hθ]

theorem capped_mono (a : PrimeTable) (p : ℕ) (hp : p∈a.bases) (θ : ℝ)
    (hna : a.Nonneg) (hca : a.Capped) : Monotone (capped a p θ) := by
  unfold capped
  intro i j hij
  exact min_le_min_right _ (round_trajectory_monotone (profile a p)
    (profile_mono a p hp hna) (profile_bounds a p hp hna hca) hij)

theorem telescoping (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (j+1)-f j)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

/-- Retained outside rows are genuine finite nonnegative increments at
    actual prime powers, not rounded values at independently chosen sites. -/
noncomputable def outsideTable (a : PrimeTable) (C : Finset ℕ) (θ : ℝ) (L : ℕ) : PrimeTable where
  bases := a.bases \ C
  bases_prime := fun p hp => a.bases_prime p (Finset.mem_sdiff.mp hp).1
  depth := a.depth
  inc := fun p j =>
    if p^(j+1) ≤ L then capped a p θ (j+1)-capped a p θ j else 0

theorem outside_nonneg (a : PrimeTable) (C : Finset ℕ) (θ : ℝ) (L : ℕ)
    (hna : a.Nonneg) (hca : a.Capped) : (outsideTable a C θ L).Nonneg := by
  intro p hp j hj
  change 0 ≤ (if p^(j+1) ≤ L then capped a p θ (j+1)-capped a p θ j else 0)
  have hpa : p∈a.bases := (Finset.mem_sdiff.mp hp).1
  split
  · exact sub_nonneg.mpr (capped_mono a p hpa θ hna hca (by omega))
  · rfl

theorem outside_component_le_cap (a : PrimeTable) (C : Finset ℕ) (θ : ℝ) (L : ℕ)
    (hna : a.Nonneg) (hca : a.Capped) (hθ : 0≤θ) (p : ℕ) (hp : p∈a.bases) (x : ℤ) :
    component (outsideTable a C θ L) p x ≤
        min (Erdos708.H6RealRound.round (component a p x)) θ := by
  classical
  unfold component
  rw [←Finset.sum_filter,←Finset.sum_filter]
  change (∑ j ∈ (Finset.range a.depth).filter (fun j => active p j x),
    if p^(j+1) ≤ L then capped a p θ (j+1)-capped a p θ j else 0) ≤ _
  rw [active_indices a p (a.bases_prime p hp) x]
  have hcap : (∑ j∈Finset.range (valuationDepth a p x), a.inc p j) =
      profile a p (valuationDepth a p x) := by
    unfold profile
    have h : valuationDepth a p x ≤ a.depth := by
      unfold valuationDepth
      split
      · exact le_rfl
      · exact min_le_left _ _
    rw [min_eq_left h]
  rw [hcap]
  change _ ≤ capped a p θ (valuationDepth a p x)
  calc
    _ ≤ ∑ j∈Finset.range (valuationDepth a p x), (capped a p θ (j+1)-capped a p θ j) := by
      apply Finset.sum_le_sum
      intro j hj
      split
      · rfl
      · exact sub_nonneg.mpr (capped_mono a p hp θ hna hca (by omega))
    _ = _ := by rw [telescoping,capped_zero a p θ hθ,sub_zero]

theorem outside_component_exact_if_eligible (a : PrimeTable) (C : Finset ℕ)
    (θ : ℝ) (L : ℕ) (hθ : 0≤θ) (p : ℕ) (hp : p.Prime)
    (x : ℤ) (hx : x≠0) (hfull : full x.natAbs p ≤ L) :
    component (outsideTable a C θ L) p x =
      min (Erdos708.H6RealRound.round (component a p x)) θ := by
  rw [component_eq_profile a p hp]
  change _ = capped a p θ (valuationDepth a p x)
  unfold component
  rw [←Finset.sum_filter]
  change (∑ j ∈ (Finset.range a.depth).filter (fun j => active p j x),
    if p^(j+1) ≤ L then capped a p θ (j+1)-capped a p θ j else 0) = _
  rw [active_indices a p hp x]
  have hb (j : ℕ) (hj : j∈Finset.range (valuationDepth a p x)) : p^(j+1)≤L := by
    have he : j < min a.depth (x.natAbs.factorization p) := by simpa [valuationDepth,hx] using hj
    have hf : j+1 ≤ x.natAbs.factorization p := Nat.succ_le_of_lt (he.trans_le (min_le_right _ _))
    exact (Nat.pow_le_pow_right hp.pos hf).trans hfull
  calc
    _ = ∑ j∈Finset.range (valuationDepth a p x), (capped a p θ (j+1)-capped a p θ j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [hb j hj]
    _ = _ := by rw [telescoping,capped_zero a p θ hθ,sub_zero]

theorem incMass_as_sum (f w : ℕ → ℝ) (n : ℕ) :
    incMass f w n = ∑ j∈Finset.range n, (f (j+1)-f j)*w j := by
  induction n with
  | zero => simp [incMass]
  | succ n ih => rw [incMass, Finset.sum_range_succ,ih]

theorem outside_mass_le (a : PrimeTable) (C : Finset ℕ) (θ : ℝ) (L : ℕ)
    (hna : a.Nonneg) (hca : a.Capped) (hθ : 0≤θ) :
    recMass (outsideTable a C θ L) ≤ recMass a := by
  unfold recMass
  change (∑ p ∈ a.bases\C, ∑ j ∈ Finset.range a.depth,
    (if p^(j+1)≤L then capped a p θ (j+1)-capped a p θ j else 0)/((p:ℝ)^(j+1))) ≤ _
  calc
    _ ≤ ∑ p ∈ a.bases\C, ∑ j∈Finset.range a.depth, a.inc p j/((p:ℝ)^(j+1)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpa := (Finset.mem_sdiff.mp hp).1
      have hh := incMass_mono (capped a p θ) (profile a p) (reciprocalWeights p) a.depth
        (by rw [capped_zero a p θ hθ,profile_zero])
        (fun n => (min_le_left _ _).trans
          (Erdos708.H6RealRound.bounds (profile_bounds a p hpa hna hca n).1
            (profile_bounds a p hpa hna hca n).2).2)
        (reciprocalWeights_nonneg p) (reciprocalWeights_anti (a.bases_prime p hpa).pos)
      have hq : (∑ j ∈ Finset.range a.depth, a.inc p j / ((p:ℝ)^(j+1))) =
          incMass (profile a p) (reciprocalWeights p) a.depth := by
        rw [incMass_as_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [profile_succ_sub a p j (Finset.mem_range.mp hj)]
        rfl
      rw [hq]
      refine le_trans ?_ hh
      rw [incMass_as_sum]
      apply Finset.sum_le_sum
      intro j hj
      simp only [div_eq_mul_inv,reciprocalWeights]
      apply mul_le_mul_of_nonneg_right _ (reciprocalWeights_nonneg p j)
      split
      · rfl
      · exact sub_nonneg.mpr (capped_mono a p hpa θ hna hca (by omega))
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      intro p hp _
      exact Finset.sum_nonneg (fun j hj => div_nonneg (hna p hp j hj)
        (pow_nonneg (by exact_mod_cast Nat.zero_le p) _))

noncomputable def profileRat (a : PrimeTable) (p n : ℕ) : ℚ := by
  classical
  exact if 0 < profile a p n then
    (Erdos708.H6RealRound.realLabel (profile a p n)).value else 0

theorem profileRat_cast (a : PrimeTable) (p n : ℕ)
    (h : 0≤profile a p n) :
    (profileRat a p n : ℝ) = Erdos708.H6RealRound.round (profile a p n) := by
  classical
  by_cases hp : 0 < profile a p n
  · rw [profileRat,ite_eq_left hp,Erdos708.H6RealRound.label_cast hp]
  · have hz : profile a p n=0 := le_antisymm (le_of_not_gt hp) h
    simp [profileRat,hz,Erdos708.H6RealRound.round]

noncomputable def cappedRat (a : PrimeTable) (p : ℕ) (θ : ℚ) (n : ℕ) : ℚ :=
  min (profileRat a p n) θ

theorem cappedRat_cast (a : PrimeTable) (p n : ℕ) (θ : ℚ)
    (h : 0≤profile a p n) : (cappedRat a p θ n : ℝ) = capped a p (θ:ℝ) n := by
  unfold cappedRat capped
  rw [Rat.cast_min,profileRat_cast a p n h]

noncomputable def retainedRat (a : PrimeTable) (θ : ℚ) (L p j : ℕ) : ℚ :=
  if p^(j+1)≤L then cappedRat a p θ (j+1)-cappedRat a p θ j else 0

/-- The genuine finite retained profile has rational increments after the
    verified real rounding. This exact coercion bridge needs no density
    argument or rational restriction on the original inputs. -/
theorem retainedRat_cast (a : PrimeTable) (θ : ℚ) (L : ℕ) (C : Finset ℕ)
    (hna : a.Nonneg) (hca : a.Capped) (p j : ℕ) (hp : p∈a.bases) :
    (retainedRat a θ L p j : ℝ) = (outsideTable a C (θ:ℝ) L).inc p j := by
  unfold retainedRat outsideTable
  by_cases h : p^(j+1)≤L
  · simp only [h,ite_true]
    rw [Rat.cast_sub,cappedRat_cast a p (j+1) θ (profile_bounds a p hp hna hca _).1,
      cappedRat_cast a p j θ (profile_bounds a p hp hna hca _).1]
  · simp [h]

noncomputable def signedRounded (a : PrimeTable) (p : ℕ) (x : ℤ) : ℝ :=
  Erdos708.H6RealRound.round (component a p x)

theorem carrier_and_outside_le_rounded (a : PrimeTable) (C : Finset ℕ)
    (hsub : C⊆a.bases) (θ : ℝ) (L : ℕ) (hθ : 0≤θ)
    (hna : a.Nonneg) (hca : a.Capped) (x : ℤ) :
    (∑ p ∈ C, signedRounded a p x) + (outsideTable a C θ L).eval x ≤
      ∑ p ∈ a.bases, signedRounded a p x := by
  classical
  have hsum := Finset.sum_sdiff hsub (f := fun p => signedRounded a p x)
  rw [← hsum,add_comm (∑ p ∈ a.bases \ C, signedRounded a p x)]
  apply add_le_add le_rfl
  change (∑ p ∈ a.bases\C, component (outsideTable a C θ L) p x) ≤ _
  apply Finset.sum_le_sum
  intro p hp
  exact (outside_component_le_cap a C θ L hna hca hθ p (Finset.mem_sdiff.mp hp).1 x).trans
    (min_le_left _ _)

theorem eligible_outside_sum_le_actual (a : PrimeTable) (C : Finset ℕ)
    (θ : ℝ) (L : ℕ) (hθ : 0≤θ) (hna : a.Nonneg) (hca : a.Capped)
    (x : ℤ) (hx : x≠0)
    (E : Finset ℕ) (hE : E⊆a.bases\C) (he : ∀ p∈E,full x.natAbs p≤L) :
    (∑ p ∈ E, min (signedRounded a p x) θ) ≤ (outsideTable a C θ L).eval x := by
  have h := outside_nonneg a C θ L hna hca
  change _ ≤ ∑ p ∈ a.bases\C, component (outsideTable a C θ L) p x
  calc
    _ = ∑ p ∈ E, component (outsideTable a C θ L) p x := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (outside_component_exact_if_eligible a C θ L hθ p
        (a.bases_prime p ((Finset.mem_sdiff.mp (hE hp)).1)) x hx (he p hp)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hE
      (fun p hp _ => component_nonneg (outsideTable a C θ L) h p hp x)

end Erdos708.H6RoundedRows
#print axioms Erdos708.H6RoundedRows.component_eq_profile
#print axioms Erdos708.H6RoundedRows.outside_nonneg
#print axioms Erdos708.H6RoundedRows.outside_component_le_cap
#print axioms Erdos708.H6RoundedRows.outside_component_exact_if_eligible

#print axioms Erdos708.H6RoundedRows.outside_mass_le

#print axioms Erdos708.H6RoundedRows.retainedRat_cast

#print axioms Erdos708.H6RoundedRows.carrier_and_outside_le_rounded
#print axioms Erdos708.H6RoundedRows.eligible_outside_sum_le_actual
