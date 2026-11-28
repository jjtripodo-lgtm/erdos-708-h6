module

public import H6ActualTailRows
public import H6TailGrid
public import H6OriginalSiteCap

@[expose] public section


open scoped BigOperators

namespace Erdos708.H6ActualTailAtSite
open H6 H6ActualTrim H6DenseTransport H6RoundedRows H6ActualCarriers
open H6CarrierKeys H6LiteralLocalization H6ComplementMinimum H6SourceCrossing
open H6OriginalSiteCap H6TailGrid H6DyadicActualPrice H6SourceProfiles H6AnnulusLabels

noncomputable def originalLabel (a : PrimeTable) (r p : ℕ) : H6Finite.DyadicLabel :=
  H6RealRound.realLabel (component a p (r:ℤ))

private theorem label_agrees (a : PrimeTable) (r p : ℕ) (hn : a.Nonneg)
    (hc : a.Capped) (hp : p∈a.bases) (hpos : 0 < rounded a r p) :
    (originalLabel a r p).valid ∧ valueR (originalLabel a r p) = rounded a r p := by
  rw [rounded,ite_eq_left hp] at hpos
  have hraw : 0 < component a p (r:ℤ) := by
    by_contra h
    have hz := le_antisymm (le_of_not_gt h) (component_nonneg a hn p hp _)
    rw [hz] at hpos
    simp [H6RealRound.round] at hpos
  refine ⟨H6RealRound.label_valid hraw (component_le_one a hn hc p hp _),?_⟩
  unfold valueR originalLabel rounded
  rw [ite_eq_left hp,H6RealRound.label_cast hraw]

def supportMap (a : PrimeTable) : a.bases ↪ ℕ :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h⟩

theorem onSupport_map (a : PrimeTable) (C : Finset ℕ) (hC : C⊆a.bases) :
    (onSupport a C).map (supportMap a) = C := by
  ext p
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    exact (Finset.mem_filter.mp hi).2
  · intro hp
    exact Finset.mem_map.mpr ⟨⟨p,hC hp⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩

/-- True pointwise small-terminal payment for an original carrier fibre
on a nonzero signed target with its actual full valuation key. -/
theorem actual_tail_at_site
    (a : PrimeTable) (M r : ℕ) (rep : LocalCarrier a r)
    (hr : 0<r) (hrM : r≤M) (hrHot : (96/17:ℝ)<score a r)
    (hn : a.Nonneg) (hc : a.Capped) (hμ : recMass a≤(1025/1024:ℝ))
    (T : Finset ℕ)
    (hT : ∀ k∈T, 0<k ∧ k≤M ∧ (96/17:ℝ)<score a k ∧
      ∃ c:LocalCarrier a k, c.key=rep.key)
    (hsmall : rounded a r rep.terminal<1/32)
    (x : ℤ) (hx : x≠0)
    (hX : ∀ p∈rep.bases,x.natAbs.factorization p=r.factorization p) :
    let θ := rounded a r rep.terminal
    let P := carrierProduct r rep.bases
    let L := M/(P*complement rep.bases (Nat.floor (((96/17:ℝ)-2)/θ)))
    let c := (∑ k∈T,(score a k-(96/17:ℝ))) /
      (((M/P:ℕ):ℝ)*H6SignedAnnulus.density rep.bases.toList)
    let u := (outsideTable a rep.bases θ L).eval x
    let t := originalLabel a r rep.terminal
    let b := (tailGroup t).lower (t.e-10)
    let C := onSupport a rep.bases
    let Q := H6CommonPayment.eligibleAt (fun p : a.bases => full x.natAbs p.val) L
    let w := fun p : a.bases => signedRounded a p.val x
    pointPay c u ≤ ((tailGroup t).profile (t.e-10):ℝ)*
      max ((∑ p∈a.bases,signedRounded a p x)-1) 0 *
      H6Bernoulli.probability (H6Bernoulli.bandProb (2/5) b w)
        (H6Bernoulli.carrierEvent C Q) := by
  classical
  intro θ P L c u t b C Q w
  let C₀ := rep.bases
  let ls := rep.pre.map (originalLabel a r)
  let s := weightSum (rounded a r) rep.pre+θ
  let Y := max ((∑ p∈a.bases,signedRounded a p x)-1) 0
  have hθpos : 0<θ := rep.theta_pos
  have hsub : C₀⊆a.bases := fun p hp => (rep.support p hp).1
  have hprim : C₀⊆r.primeFactors := fun p hp => (rep.support p hp).2
  have hTmem : rep.terminal ∈ C₀ := by simp [C₀,LocalCarrier.bases]
  obtain ⟨ht,hθ⟩ := label_agrees a r rep.terminal hn hc (hsub hTmem) rep.theta_pos
  change valueR t = θ at hθ
  have labels (p : ℕ) (hp : p∈rep.pre) :
      (originalLabel a r p).valid ∧ valueR (originalLabel a r p)=rounded a r p := by
    have hP : p∈C₀ := List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl hp))
    exact label_agrees a r p hn hc (hsub hP) (hθpos.trans_le (rep.theta_min p hp))
  have hvalid : ∀ d∈ls,d.valid := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact (labels p hp).1
  have hmin : ∀ d∈ls,valueR t ≤ valueR d := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    rw [hθ,(labels p hp).2]
    exact rep.theta_min p hp
  have hLsum : (ls.map valueR).sum = weightSum (rounded a r) rep.pre := by
    unfold ls weightSum
    rw [List.map_map]
    congr 1
    exact List.map_congr_left (fun p hp => (labels p hp).2)
  have hprev : (ls.map valueR).sum ≤ 1 := hLsum ▸ rep.first_before
  have hs : totalR t ls = s := by unfold totalR s; rw [hLsum,hθ]
  have hxCross : 1 < totalR t ls := hs ▸ rep.first_after
  have hcut : valueR t < 1/32 := hθ ▸ hsmall
  have hcCard : C.card = ls.length+1 := by
    have hCmap := onSupport_map a C₀ hsub
    rw [←Finset.card_map (f := supportMap a), show C=onSupport a C₀ from rfl,hCmap]
    unfold C₀ LocalCarrier.bases ls
    rw [List.toFinset_card_of_nodup (List.nodup_append.mp rep.nodup_all).1]
    simp
  have hCwt : ∀ i∈C,valueR t ≤ w i := by
    intro i hi
    have hi0 := (Finset.mem_filter.mp hi).2
    rw [hθ,show w i = signedRounded a i.val x from rfl,
      label_at_target_weight a r x i.val hr hx i.property (hX i.val hi0)]
    exact rep.min_on_bases i.val hi0
  have hCQ : C⊆Q := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hi0 := (Finset.mem_filter.mp hi).2
    change full x.natAbs i.val ≤ L
    rw [label_at_target_full r x i.val (hX i.val hi0)]
    exact cutoff_applies_to_every_base a r M rep hr hrM hn hc hrHot _ i.property
  have hUses : ∀ i : a.bases,0≤w i := by
    intro i
    have h0 := component_nonneg a hn i.val i.property x
    have h1 := component_le_one a hn hc i.val i.property x
    exact (mul_nonneg (by norm_num) h0).trans (H6RealRound.bounds h0 h1).1
  have hμOut := H6RoundedRows.outside_nonneg a C₀ θ L hn hc
  have hu : 0≤u := by
    change 0 ≤ ∑ p∈a.bases\C₀,component (outsideTable a C₀ θ L) p x
    exact Finset.sum_nonneg fun p hp => component_nonneg _ hμOut p hp x
  have hCcap : (∑ i∈Q \ C,min (w i) (valueR t)) ≤ u := by
    rw [hθ]
    let E := (Q \ C).map (supportMap a)
    have hE : E⊆a.bases\C₀ := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      refine Finset.mem_sdiff.mpr ⟨i.property,?_⟩
      intro h
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have he : ∀ p∈E,full x.natAbs p≤L := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    change (∑ i∈Q\C, min (signedRounded a (supportMap a i) x) θ)≤u
    calc
      _ = ∑ p∈E, min (signedRounded a p x) θ :=
        (Finset.sum_map (Q \ C) (supportMap a) (fun p => min (signedRounded a p x) θ)).symm
      _ ≤ _ := eligible_outside_sum_le_actual a C₀ θ L hθpos.le hn hc x hx E hE he
  have hTarget : u < 9/8 → totalR t ls-1+u ≤ Y := by
    intro _
    have h0 := carrier_and_outside_le_rounded a C₀ hsub θ L hθpos.le hn hc x
    have hSum : s=∑ p∈C₀,signedRounded a p x := by
      calc
        _ = ∑ p∈C₀,rounded a r p := carrier_sum_is_set a r rep
        _ = _ := (Finset.sum_congr rfl fun p hp =>
          label_at_target_weight a r x p hr hx (hsub hp) (hX p hp)).symm
    rw [hs, hSum]
    exact (by linarith only [h0] : (∑ p∈C₀,signedRounded a p x)-1+u ≤
      (∑ p∈a.bases,signedRounded a p x)-1).trans (le_max_left _ _)
  have hc0 : 0 ≤ c := by
    have hnum : 0 ≤ ∑ k∈T, (score a k-(96/17:ℝ)) :=
      Finset.sum_nonneg (fun k hk => sub_nonneg.mpr (hT k hk).2.2.1.le)
    have hρp := H6DensityPayment.literal_density_pos C₀
      (fun p hp => Nat.prime_of_mem_primeFactors (hprim hp))
    exact div_nonneg hnum (mul_nonneg (Nat.cast_nonneg _) hρp.le)
  have hcCap : c ≤ chargeCap (sourceIndex (valueR t)) := by
    rw [hθ]
    exact H6ActualTailRows.assigned_group_tail_source a M r rep hr hrM hn hc hμ T hT hsmall
  exact price_actual_rounded_tail_carrier t ls ht hvalid hmin hprev hxCross hcut
    C Q hCQ hcCard w hCwt (fun i _ => hUses i) c u Y hc0 hu hcCap hCcap
    (le_max_right _ _) hTarget

end Erdos708.H6ActualTailAtSite

#print axioms Erdos708.H6ActualTailAtSite.onSupport_map
#print axioms Erdos708.H6ActualTailAtSite.actual_tail_at_site
