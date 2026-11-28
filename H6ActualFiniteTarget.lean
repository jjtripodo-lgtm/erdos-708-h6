module

public import H6OriginalSiteCap
public import H6FinitePayment
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6ActualFiniteTarget
open Erdos708.H6 Erdos708.H6RoundedRows Erdos708.H6ActualCarriers H6Finite

noncomputable def signedRat (a : PrimeTable) (p : ℕ) (x : ℤ) : ℚ :=
  profileRat a p (valuationDepth a p x)

theorem signedRat_cast (a : PrimeTable) (p : ℕ) (hp:p∈a.bases)
    (hn:a.Nonneg) (hc:a.Capped) (x : ℤ) :
    (signedRat a p x:ℝ)=signedRounded a p x := by
  rw [signedRat,profileRat_cast _ _ _ (profile_bounds a p hp hn hc _).1]
  unfold signedRounded
  rw [component_eq_profile a p (a.bases_prime p hp) x]

noncomputable def outsideRat (a : PrimeTable) (C : Finset ℕ) (θ : ℚ)
    (L : ℕ) (x : ℤ) : ℚ :=
  ∑ p∈a.bases\C, ∑ j∈Finset.range a.depth,
     if active p j x then retainedRat a θ L p j else 0

theorem outsideRat_eq (a : PrimeTable) (C : Finset ℕ) (θ : ℚ)
    (L : ℕ) (x : ℤ) (hn:a.Nonneg) (hc:a.Capped) :
    (outsideRat a C θ L x:ℝ)=(outsideTable a C (θ:ℝ) L).eval x := by
  unfold outsideRat
  push_cast
  change (∑ p∈a.bases\C, ∑ j∈Finset.range a.depth,
    (((if active p j x then retainedRat a θ L p j else 0):ℚ):ℝ))=_
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : active p j x
  · simp only [h,ite_true]
    exact retainedRat_cast a θ L C hn hc p j (Finset.mem_sdiff.mp hp).1
  · simp [h]

noncomputable def radList {ι : Type*} (E : Finset ι) (f : ι→ℚ) : List ℚ :=
  E.toList.map f

theorem cap_list_cast {ι : Type*} (E : Finset ι) (g : ι→ℚ) (θ : ℚ) :
    (cappedMass θ (radList E g):ℝ)=∑ p∈E,min (g p:ℝ) (θ:ℝ) := by
  unfold radList cappedMass
  rw [List.map_map,Finset.sum_map_toList]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  simp [Rat.cast_min]

theorem miss_list_cast {ι : Type*} (E : Finset ι) (g : ι→ℚ) (b : Band) :
    (actualOutsideMiss b (radList E g):ℝ)=
      ∏ p∈E,(1-(b.α.value:ℝ)*min ((g p:ℝ)/(bandLower b:ℝ)) 1) := by
  unfold radList actualOutsideMiss
  rw [List.map_map,Finset.prod_map_toList]
  push_cast
  apply Finset.prod_congr rfl
  intro p hp
  simp [eligibleProbabilityCoordinate,Rat.cast_min,Rat.cast_div,Rat.cast_mul]

/-- Admits the actual eligible outside signed weights into the rational
    finite checker without changing the physical table or score. -/
theorem original_eligible_finite_cast (a : PrimeTable) (C : Finset ℕ) (θ : ℚ) (L : ℕ)
    (hn:a.Nonneg) (hc:a.Capped) (hθ:0≤θ) (x : ℤ) (hx:x≠0)
    (E : Finset a.bases)
    (hE : ∀ p∈E, p.val∉C ∧ full x.natAbs p.val≤L) :
    let xs := radList E (fun p=> signedRat a p.val x)
    let u := outsideRat a C θ L x
    (∀ y∈xs,0≤y) ∧ 0≤u ∧ cappedMass θ xs≤u := by
  intro xs u
  have hθR : (0:ℝ)≤(θ:ℝ) := by exact_mod_cast hθ
  have hrp (p : a.bases) : (0:ℝ)≤signedRounded a p.val x := by
    have h0 := Erdos708.H6ActualTrim.component_nonneg a hn p.val p.property x
    have h1 := Erdos708.H6ActualTrim.component_le_one a hn hc p.val p.property x
    exact (mul_nonneg (by norm_num) h0).trans (Erdos708.H6RealRound.bounds h0 h1).1
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    have hh := hrp p
    rw [←signedRat_cast a p.val p.property hn hc] at hh
    exact_mod_cast hh
  · have hh : (0:ℝ)≤(u:ℝ) := by
      rw [outsideRat_eq _ _ _ _ _ hn hc]
      exact Erdos708.H6DenseTransport.eval_nonneg _
        (outside_nonneg a C θ L hn hc) _
    exact_mod_cast hh
  · have hh : (cappedMass θ xs:ℝ)≤(u:ℝ) := by
      rw [cap_list_cast, outsideRat_eq _ _ _ _ _ hn hc]
      let e : a.bases↪ℕ := ⟨Subtype.val,Subtype.val_injective⟩
      have hsub : E.map e⊆a.bases\C := by
        intro p hp
        obtain ⟨q,hq,heq⟩ := Finset.mem_map.mp hp
        rw [←heq]
        exact Finset.mem_sdiff.mpr ⟨q.property,(hE q hq).1⟩
      have hf : ∀ p∈E.map e, full x.natAbs p≤L := by
        intro p hp
        obtain ⟨q,hq,heq⟩ := Finset.mem_map.mp hp
        rw [←heq]
        exact (hE q hq).2
      have ha := eligible_outside_sum_le_actual a C θ L hθR hn hc x hx (E.map e) hsub hf
      rw [Finset.sum_map] at ha
      have he :
          (∑ p∈E,min (signedRat a p.val x:ℝ) (θ:ℝ)) =
            ∑ p∈E,min (signedRounded a (e p) x) (θ:ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [signedRat_cast a p.val p.property hn hc]
        rfl
      exact he.le.trans ha
    exact_mod_cast hh

open Erdos708.H6CarrierKeys Erdos708.H6SourceProfiles Erdos708.H6OriginalSiteCap
open Erdos708.H6LiteralLocalization Erdos708.H6ComplementMinimum
open Erdos708.H6CommonPayment

/-- On an actual active signed site, the checked finite payment theorem
is exactly an upper bound on the real signed payment in the common law. -/
theorem original_finite_target
    (a : PrimeTable) (M k : ℕ) (rep : LocalCarrier a k)
    (hk:0<k) (hn:a.Nonneg) (hc:a.Capped) (x : ℤ) (hx:x≠0)
    (hMatch:∀ p∈rep.bases,x.natAbs.factorization p=k.factorization p)
    (b : Band) (t : DyadicLabel) (cell : Cell) (gap : ℚ) (hgap:0≤gap)
    (ht : 0≤t.value) (hθ:(t.value:ℝ)=rounded a k rep.terminal)
    (hg : (gap:ℝ)=Erdos708.H6SourceCrossing.weightSum (rounded a k) rep.pre+
        rounded a k rep.terminal-1)
    (charge : ℝ) (hCharge : 0≤charge)
    (hSource : charge≤(rankSourceMajorant t cell rep.bases.card:ℝ))
    (hUpper : ∀ xs : List ℚ, (∀ y∈xs,0≤y) → ∀ u:ℚ, cappedMass t.value xs≤u → 0≤u →
      ∀ T : ℝ, ((gap+u:ℚ):ℝ)≤T →
      (charge/(rankPayment b t cell rep.bases.card:ℝ))*(1-(u:ℝ)/(b.K.value:ℝ)) ≤
        (((b.billionths:ℚ)/10^9:ℚ):ℝ)*T*
          (((b.α.value^rep.bases.card*actualOutsideMiss b xs:ℚ):ℝ))) :
    let C := rep.bases
    let θ := rounded a k rep.terminal
    let P := carrierProduct k C
    let J := complement C (Nat.floor (((96/17:ℝ)-2)/θ))
    let L := M/(P*J)
    let V := outsideTable a C θ L
    let E := eligibleAt (fun p : a.bases => full x.natAbs p.val) L \ onSupport a C
    let T := max ((∑ p∈a.bases,signedRounded a p x)-1) 0
    (charge/(rankPayment b t cell C.card:ℝ))*(1-V.eval x/(b.K.value:ℝ)) ≤
      (((b.billionths:ℚ)/10^9:ℚ):ℝ)*T*
        ((b.α.value:ℝ)^C.card*
          ∏ p∈E,(1-(b.α.value:ℝ)*min (signedRounded a p.val x/(bandLower b:ℝ)) 1)) := by
  intro C θ P J L V E T
  let xs := radList E (fun p=>signedRat a p.val x)
  let u := outsideRat a C t.value L x
  have hE : ∀ p∈E,p.val∉C ∧ full x.natAbs p.val≤L := by
    intro p hp
    obtain ⟨hsmall,hout⟩ := Finset.mem_sdiff.mp hp
    exact ⟨fun h => hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),
      (Finset.mem_filter.mp hsmall).2⟩
  obtain ⟨hx0,hu0,hcm⟩ := original_eligible_finite_cast a C t.value L hn hc ht x hx E hE
  have hu : (u:ℝ)=V.eval x := by rw [outsideRat_eq a C _ L x hn hc,hθ]
  have hC : C⊆a.bases := fun p hp => (rep.support p hp).1
  have ht0 : 0≤θ := rep.theta_pos.le
  have hPay := carrier_and_outside_le_rounded a C hC θ L ht0 hn hc x
  have hs : (∑ p∈C,signedRounded a p x) = (gap:ℝ)+1 := by
    have hS : (∑ p∈C,signedRounded a p x) = ∑ p∈C,rounded a k p :=
      Finset.sum_congr rfl (fun p hp => label_at_target_weight a k x p hk hx (hC hp) (hMatch p hp))
    rw [hS,←carrier_sum_is_set, hg]
    ring
  have hT : ((gap+u:ℚ):ℝ)≤T := by
    simp only [Rat.cast_add]
    rw [hu]
    apply le_trans _ (le_max_left _ _)
    rw [hs] at hPay
    linarith only [hPay]
  have hh := hUpper xs hx0 u hcm hu0 T hT
  simp only [Rat.cast_mul,Rat.cast_pow] at hh
  rw [hu,miss_list_cast] at hh
  have he :
      (∏ p∈E,(1-(b.α.value:ℝ)*min ((signedRat a p.val x:ℝ)/(bandLower b:ℝ)) 1)) =
        ∏ p∈E,(1-(b.α.value:ℝ)*min (signedRounded a p.val x/(bandLower b:ℝ)) 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [signedRat_cast a p.val p.property hn hc]
  rwa [he] at hh

end Erdos708.H6ActualFiniteTarget
#print axioms Erdos708.H6ActualFiniteTarget.signedRat_cast
#print axioms Erdos708.H6ActualFiniteTarget.outsideRat_eq
#print axioms Erdos708.H6ActualFiniteTarget.miss_list_cast
#print axioms Erdos708.H6ActualFiniteTarget.original_eligible_finite_cast

#print axioms Erdos708.H6ActualFiniteTarget.original_finite_target
