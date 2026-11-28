module

public import H6ActualTailAtSite

@[expose] public section


/-! Thin literal-key parameter wrapper for the original small-terminal
branch. It does not reprove the signed interval lower bound. -/

open scoped BigOperators

namespace Erdos708.H6TailLocalPaid
open H6 H6ActualTrim H6DenseTransport H6RoundedRows H6ActualCarriers
open H6CarrierKeys H6LiteralLocalization H6ComplementMinimum H6SignedAnnulus
open H6OriginalSiteCap H6TailGrid H6DyadicActualPrice H6SourceProfiles H6ActualTailAtSite

theorem tail_gain_nonneg (g : TailGroup) (v : ℕ) : 0 ≤ (g.profile v:ℝ) := by
  apply (Rat.cast_nonneg (K := ℝ)).mpr
  unfold TailGroup.profile H6RationalDyadic.groupTail H6RationalDyadic.dyadicTerm
    H6RationalConstants.groupZ H6RationalConstants.groupW H6RationalConstants.qpow
  cases g <;> simp only [TailGroup.C,TailGroup.z,TailGroup.m] <;> positivity

private theorem carrier_terminal_data (a : PrimeTable) (k : ℕ) (rep : LocalCarrier a k)
    (hn:a.Nonneg) (hc:a.Capped) (hSmall:rounded a k rep.terminal<(1:ℝ)/32) :
    let t := originalLabel a k rep.terminal
    let g := tailGroup t
    let v := t.e-10
    let b := g.lower v
    0<b ∧ b≤rounded a k rep.terminal := by
  intro t g v b
  have htC : rep.terminal ∈ rep.bases := by simp [LocalCarrier.bases]
  have hp := (rep.support _ htC).1
  have hRounded : 0 < H6RealRound.round (component a rep.terminal (k:ℤ)) := by
    simpa only [rounded,ite_eq_left hp] using rep.theta_pos
  have hraw : 0 < component a rep.terminal (k:ℤ) := by
    by_contra h
    have hz := le_antisymm (le_of_not_gt h) (component_nonneg a hn _ hp _)
    rw [hz] at hRounded
    simp [H6RealRound.round] at hRounded
  have he : valueR t = rounded a k rep.terminal := by
    unfold t originalLabel valueR rounded
    rw [ite_eq_left hp,H6RealRound.label_cast hraw]
  have hvalid : t.valid := H6RealRound.label_valid hraw (component_le_one a hn hc _ hp _)
  obtain ⟨_,_,_,_,hb,hθ,_⟩ := actual_tail_coordinates t hvalid (he ▸ hSmall)
  exact ⟨hb,he ▸ hθ⟩

/-- Exact common probability expressed in terms of the literal number of
physical carrier bases, not the subtype-cardinality used by the law. -/
theorem tail_original_event_product
    (a : PrimeTable) (M k : ℕ) (rep : LocalCarrier a k)
    (hk:0<k) (hkM:k≤M) (hHot:(96/17:ℝ)<score a k)
    (hn:a.Nonneg) (hc:a.Capped) (hSmall:rounded a k rep.terminal<(1:ℝ)/32)
    (x : ℤ) (hx:x≠0) (hX:∀ p∈rep.bases,x.natAbs.factorization p=k.factorization p) :
    let C := rep.bases
    let θ := rounded a k rep.terminal
    let P := carrierProduct k C
    let J := complement C (Nat.floor (((96/17:ℝ)-2)/θ))
    let L := M/(P*J)
    let t := originalLabel a k rep.terminal
    let b := (tailGroup t).lower (t.e-10)
    let Q := H6CommonPayment.eligibleAt (fun p : a.bases=>full x.natAbs p.val) L
    let E := Q \ onSupport a C
    let w := fun p : a.bases => signedRounded a p.val x
    H6Bernoulli.probability (H6Bernoulli.bandProb (2/5) b w)
      (H6Bernoulli.carrierEvent (onSupport a C) Q) =
      (2/5:ℝ)^C.card * ∏ p∈E,(1-(2/5:ℝ)*min (signedRounded a p.val x/b) 1) := by
  classical
  intro C θ P J L t b Q E w
  obtain ⟨hb,hbθ⟩ := carrier_terminal_data a k rep hn hc hSmall
  have hsub : C ⊆ a.bases := fun p hp => (rep.support p hp).1
  have hcard : (onSupport a C).card = C.card := by
    have h := congrArg Finset.card (onSupport_map a C hsub)
    simpa only [Finset.card_map] using h
  have hQ : onSupport a C ⊆ Q := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hC : i.val ∈ C := (Finset.mem_filter.mp hi).2
    change full x.natAbs i.val ≤ L
    rw [label_at_target_full k x i.val (hX i.val hC)]
    exact cutoff_applies_to_every_base a k M rep hk hkM hn hc hHot _ i.property
  have hW : ∀ i∈onSupport a C,b≤w i := by
    intro i hi
    have hC : i.val ∈ C := (Finset.mem_filter.mp hi).2
    change b≤signedRounded a i.val x
    rw [label_at_target_weight a k x i.val hk hx i.property (hX i.val hC)]
    exact hbθ.trans (rep.min_on_bases _ hC)
  have h := H6Bernoulli.bandCarrierEvent_probability (α := (2/5:ℝ))
    hb w (onSupport a C) Q hQ hW
  rwa [hcard] at h

/-- Fixed original tail per-key parameters and local upper payment. Its
literal parameters K=9/8, lambda=10, alpha=2/5 match the signed interval
proof and the common-band probability aggregate. -/
theorem tail_local_upper
    (a : PrimeTable) (M k : ℕ) (rep : LocalCarrier a k)
    (hk:0<k) (hkM:k≤M) (hHot:(96/17:ℝ)<score a k)
    (hn:a.Nonneg) (hc:a.Capped) (hMass:recMass a≤(1025/1024:ℝ))
    (S : Finset ℕ) (hS:∀ n∈S,0<n ∧ n≤M ∧ (96/17:ℝ)<score a n ∧
      ∃ q : LocalCarrier a n, q.key=rep.key)
    (hSmall:rounded a k rep.terminal<(1:ℝ)/32) :
    let C := rep.bases
    let θ := rounded a k rep.terminal
    let P := carrierProduct k C
    let J := complement C (Nat.floor (((96/17:ℝ)-2)/θ))
    let L := M/(P*J)
    let V := outsideTable a C θ L
    let Q := ∑ n∈S,(score a n-(96/17:ℝ))
    let charge := Q/(((M/P:ℕ):ℝ)*density C.toList)
    let t := originalLabel a k rep.terminal
    let g := tailGroup t
    let v := t.e-10
    let b := g.lower v
    let γ := (g.profile v:ℝ)
    (0<b ∧ b≤θ ∧ 0≤γ) ∧
      ∀ x:ℤ, x≠0 → (∀ p∈C,x.natAbs.factorization p=k.factorization p) →
        let E := H6CommonPayment.eligibleAt (fun p : a.bases=>full x.natAbs p.val) L \ onSupport a C
        let T := max ((∑ p∈a.bases,signedRounded a p x)-1) 0
        10*charge*(1-V.eval x/(9/8:ℝ)) ≤ γ*T*
          ((2/5:ℝ)^C.card*∏ p∈E,(1-(2/5:ℝ)*min (signedRounded a p.val x/b) 1)) := by
  intro C θ P J L V Q charge t g v b γ
  obtain ⟨hb,hbθ⟩ := carrier_terminal_data a k rep hn hc hSmall
  refine ⟨⟨hb,hbθ,tail_gain_nonneg g v⟩,?_⟩
  intro x hx hX E T
  have h := actual_tail_at_site a M k rep hk hkM hHot hn hc hMass S hS hSmall x hx hX
  have hprod := tail_original_event_product a M k rep hk hkM hHot hn hc hSmall x hx hX
  dsimp at h hprod
  rw [hprod] at h
  exact h

end Erdos708.H6TailLocalPaid

#print axioms Erdos708.H6TailLocalPaid.tail_gain_nonneg
#print axioms Erdos708.H6TailLocalPaid.tail_original_event_product
#print axioms Erdos708.H6TailLocalPaid.tail_local_upper
