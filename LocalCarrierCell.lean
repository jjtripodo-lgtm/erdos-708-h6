module

public import H6CarrierKeys
public import FinitePaymentWithRank
public import ActualMissSemantics
public import Mathlib.Data.Rat.BigOperators

@[expose] public section


namespace Erdos708.H6LocalCarrierCell
open Erdos708.H6 Erdos708.H6ActualCarriers Erdos708.H6RoundedRows
open Erdos708.H6CarrierKeys Erdos708.H6SourceCrossing Erdos708.H6RealRound
open H6Finite

noncomputable def originalLabel (a : PrimeTable) (k p : ℕ) : DyadicLabel :=
  realLabel (profile a p (k.factorization p))

noncomputable def terminalLabel {a : PrimeTable} {k : ℕ} (rep : LocalCarrier a k) :
    DyadicLabel := originalLabel a k rep.terminal

noncomputable def precedingLabels {a : PrimeTable} {k : ℕ} (rep : LocalCarrier a k) :
    List DyadicLabel := rep.pre.map (originalLabel a k)

private theorem rounded_profile (a : PrimeTable) (k p : ℕ) (hk : 0<k) (hp : p∈a.bases) :
    rounded a k p = Erdos708.H6RealRound.round (profile a p (k.factorization p)) := by
  have hk' : (k:ℤ)≠0 := by exact_mod_cast hk.ne'
  rw [rounded,ite_eq_left hp,component_eq_profile a p (a.bases_prime p hp)]
  have he : valuationDepth a p (k:ℤ) = min a.depth (k.factorization p) := by
    rw [valuationDepth,ite_eq_right hk',Int.natAbs_natCast]
  rw [he]
  unfold profile
  rw [show min (min a.depth (k.factorization p)) a.depth = min (k.factorization p) a.depth by
    rw [min_eq_left (min_le_left _ _), min_comm]]

theorem originalLabel_of_positive (a : PrimeTable) (k p : ℕ) (hk : 0<k)
    (hn : a.Nonneg) (hc : a.Capped) (h : 0<rounded a k p) :
    (originalLabel a k p).valid ∧
    (originalLabel a k p).value = profileRat a p (k.factorization p) ∧
    ((originalLabel a k p).value:ℝ) = rounded a k p := by
  have hp := (rounded_pos_labels a k p hk hn hc h).1
  have he := rounded_profile a k p hk hp
  have hb := profile_bounds a p hp hn hc (k.factorization p)
  have hpos : 0<profile a p (k.factorization p) := by
    by_contra! hs
    have hh := le_antisymm hs hb.1
    rw [he,hh] at h
    norm_num [Erdos708.H6RealRound.round] at h
  refine ⟨label_valid hpos hb.2,?_,(label_cast hpos).trans he.symm⟩
  simp [profileRat,hpos,originalLabel]

private theorem prefix_cast (a : PrimeTable) (k : ℕ) (p : List ℕ) (hk:0<k)
    (hn:a.Nonneg) (hc:a.Capped) (hp:∀ q∈p,0<rounded a k q) :
    (((p.map (fun q => (originalLabel a k q).value)).sum:ℚ):ℝ) =
      weightSum (rounded a k) p := by
  induction p with
  | nil => simp [weightSum]
  | cons q p ih =>
    have htail := ih (fun r hr => hp r (by simp [hr]))
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,weightSum] at htail ⊢
    rw [(originalLabel_of_positive a k q hk hn hc (hp q (by simp))).2.2,htail]

private theorem full_coins (ls : List DyadicLabel)
    (hd : ∀ d∈ls,d.valid) (hb : ∀ d∈ls,(1:ℚ)/32≤d.value) :
    (ls.map DyadicLabel.value).sum = scaled (ls.map DyadicLabel.coin).sum := by
  induction ls with
  | nil => decide +kernel
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [(finite_coin d (hd d (by simp)) (hb d (by simp))).2,scaled_add]
    rw [ih (fun x hx => hd x (by simp [hx])) (fun x hx => hb x (by simp [hx]))]

/-- The actual ordered physical carrier gives valid terminal and preceding
rational dyadic labels without assuming its unrounded weights are ordered.
The certificate only needs the already-proved rounded order. -/
theorem local_carrier_labels (a : PrimeTable) (k : ℕ) (rep : LocalCarrier a k)
    (hk:0<k) (hn:a.Nonneg) (hc:a.Capped)
    (hcut:(1:ℝ)/32≤rounded a k rep.terminal) :
    let t := terminalLabel rep
    let ls := precedingLabels rep
    t.valid ∧ (1:ℚ)/32≤t.value ∧
    (∀ d∈ls,d.valid) ∧ (∀ d∈ls,t.value≤d.value) ∧
    (ls.map DyadicLabel.value).sum≤1 ∧ (1<(ls.map DyadicLabel.value).sum+t.value) ∧
    (t.value:ℝ)=rounded a k rep.terminal ∧
    (((ls.map DyadicLabel.value).sum:ℚ):ℝ)=weightSum (rounded a k) rep.pre ∧
    rep.bases.card=ls.length+1 := by
  let t := terminalLabel rep
  let ls := precedingLabels rep
  have hp : ∀ p∈rep.pre,0<rounded a k p := fun p h => rep.theta_pos.trans_le (rep.theta_min p h)
  have ht := originalLabel_of_positive a k rep.terminal hk hn hc rep.theta_pos
  change t.valid ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have htR : (t.value:ℝ)=rounded a k rep.terminal := ht.2.2
  have hsR : (((ls.map DyadicLabel.value).sum:ℚ):ℝ)=weightSum (rounded a k) rep.pre := by
    simpa only [ls,precedingLabels,List.map_map,Function.comp_def] using prefix_cast a k rep.pre hk hn hc hp
  refine ⟨ht.1,?_,?_,?_,?_,?_,htR,hsR,?_⟩
  · have hh : ((((1:ℚ)/32:ℚ):ℝ)) ≤ (t.value:ℝ) := by
      simpa only [htR,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hcut
    exact_mod_cast hh
  · intro d h
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp h
    exact (originalLabel_of_positive a k p hk hn hc (hp p hp')).1
  · intro d h
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp h
    have hh : (t.value:ℝ)≤((originalLabel a k p).value:ℝ) := by
      rw [htR,(originalLabel_of_positive a k p hk hn hc (hp p hp')).2.2]
      exact rep.theta_min p hp'
    exact_mod_cast hh
  · have hh : (((ls.map DyadicLabel.value).sum:ℚ):ℝ)≤(1:ℝ) := by
      rw [hsR]
      exact rep.first_before
    exact_mod_cast hh
  · have hh : (1:ℝ)<(((ls.map DyadicLabel.value).sum:ℚ):ℝ)+(t.value:ℝ) := by
      rw [hsR,htR]
      exact rep.first_after
    exact_mod_cast hh
  · have h := List.toFinset_card_of_nodup (List.nodup_append.mp rep.nodup_all).1
    simpa only [LocalCarrier.bases,ls,precedingLabels,List.length_map,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add] using h

/-- Literal identity of terminal and preceding source weights with 512-grid
certificate coordinates. Rank is the size of true carrier bases. -/
theorem local_carrier_coordinates (a : PrimeTable) (k : ℕ) (rep : LocalCarrier a k)
    (hk:0<k) (hn:a.Nonneg) (hc:a.Capped)
    (hcut:(1:ℝ)/32≤rounded a k rep.terminal) :
    let t := terminalLabel rep
    let ls := precedingLabels rep
    0<t.coin ∧
    ((⟨t.coin,tcScale⟩:Q).value:ℝ)=rounded a k rep.terminal ∧
    ((⟨(ls.map DyadicLabel.coin).sum+t.coin,tcScale⟩:Q).value:ℝ)=
      weightSum (rounded a k) rep.pre+rounded a k rep.terminal ∧
    rep.bases.card=ls.length+1 := by
  let t := terminalLabel rep
  let ls := precedingLabels rep
  obtain ⟨htv,htc,hlv,hlm,_,_,htR,hsR,hr⟩ := local_carrier_labels a k rep hk hn hc hcut
  have he := (finite_coin t htv htc).2
  have hs := full_coins ls hlv (fun d hd => htc.trans (hlm d hd))
  have hq : 0<scaled t.coin := by
    rw [← he]
    exact (by norm_num : (0:ℚ)<1/32).trans_le htc
  have hp : 0<t.coin := by
    by_contra! hz
    have hz' : t.coin=0 := by omega
    simp [scaled,hz'] at hq
  have hR : ((⟨t.coin,tcScale⟩:Q).value:ℝ)=rounded a k rep.terminal := by
    change (scaled t.coin:ℝ)=_
    rw [←he,htR]
  have hs' : ((⟨(ls.map DyadicLabel.coin).sum+t.coin,tcScale⟩:Q).value:ℝ)=
      weightSum (rounded a k) rep.pre+rounded a k rep.terminal := by
    change (scaled ((ls.map DyadicLabel.coin).sum+t.coin):ℝ)=_
    rw [scaled_add,←hs,←he,Rat.cast_add,hsR,htR]
  exact ⟨hp,hR,hs',hr⟩

end Erdos708.H6LocalCarrierCell

#print axioms Erdos708.H6LocalCarrierCell.originalLabel_of_positive
#print axioms Erdos708.H6LocalCarrierCell.local_carrier_labels
#print axioms Erdos708.H6LocalCarrierCell.local_carrier_coordinates

namespace Erdos708.H6LocalCarrierCell
open Erdos708.H6 Erdos708.H6ActualCarriers Erdos708.H6CarrierKeys Erdos708.H6SourceCrossing
open H6Finite

/-- Bind the original real carrier to the SAME checked rank, selected
moment cell, and pointwise payment theorem. No two existential band/cell
selections are identified, and no ordering of unrounded prices is assumed. -/
theorem local_checked_finite_payment (a : PrimeTable) (k : ℕ) (rep : LocalCarrier a k)
    (hk:0<k) (hn:a.Nonneg) (hc:a.Capped)
    (hcut:(1:ℝ)/32≤rounded a k rep.terminal) :
    let t := terminalLabel rep
    let ls := precedingLabels rep
    let h := rep.bases.card
    let gap : ℚ := (ls.map DyadicLabel.value).sum+t.value-1
    ∃ (b : Band) (d : Nat) (cells : List Cell) (c : Cell),
      b ∈ [band0,band1,band2,band3,band4] ∧ bandCheck b = true ∧
      bandLower b ≤ t.value ∧
      (t.value < 2*bandLower b ∨ bandLower b = (1:ℚ)/2 ∧ t.value=1) ∧
      c ∈ cells ∧ c.w = (ls.map DyadicLabel.coin).sum ∧
      h = ls.length+1 ∧ h ≤ heightAt d c.w ∧ cellCheck primes b t.coin d c = true ∧
      0<t.coin ∧ (t.value:ℝ)=rounded a k rep.terminal ∧
      ((⟨t.coin,tcScale⟩:Q).value:ℝ)=rounded a k rep.terminal ∧
      ((⟨c.w+t.coin,tcScale⟩:Q).value:ℝ)=weightSum (rounded a k) rep.pre+rounded a k rep.terminal ∧
      (gap:ℝ)=weightSum (rounded a k) rep.pre+rounded a k rep.terminal-1 ∧
      0<rankPayment b t c h ∧
      ∀ (xs : List ℚ), (∀ x∈xs, 0≤x) → ∀ (u:ℚ), cappedMass t.value xs≤u →
        0≤u → ∀ (charge T : ℝ), 0≤charge →
        charge≤(rankSourceMajorant t c h:ℝ) → ((gap+u:ℚ):ℝ)≤T →
        (charge/(rankPayment b t c h:ℝ))*(1-(u:ℝ)/(b.K.value:ℝ)) ≤
        ((((b.billionths:ℚ)/10^9:ℚ):ℝ))*T*
          (((b.α.value^h*actualOutsideMiss b xs : ℚ):ℝ)) := by
  let t := terminalLabel rep
  let ls := precedingLabels rep
  let h := rep.bases.card
  let gap : ℚ := (ls.map DyadicLabel.value).sum+t.value-1
  obtain ⟨htv,htc,hlv,hlm,hpr,hcr,htR,hsR,_⟩ := local_carrier_labels a k rep hk hn hc hcut
  obtain ⟨hCoin,hθ,hs,hR⟩ := local_carrier_coordinates a k rep hk hn hc hcut
  obtain ⟨b,d,cells,c,hb,hBand,hLower,hUpper,hC,hw,hRank,hCell,hPay,hFin⟩ :=
    checked_finite_payment_with_rank t ls htv htc hlv hlm hpr hcr
  have hs' : ((⟨c.w+t.coin,tcScale⟩:Q).value:ℝ)=
      weightSum (rounded a k) rep.pre+rounded a k rep.terminal := by rwa [hw]
  change (t.value:ℝ)=rounded a k rep.terminal at htR
  change (((ls.map DyadicLabel.value).sum:ℚ):ℝ)=weightSum (rounded a k) rep.pre at hsR
  have hg : (gap:ℝ)=weightSum (rounded a k) rep.pre+rounded a k rep.terminal-1 := by
    simp only [gap,Rat.cast_sub,Rat.cast_add,Rat.cast_one,hsR,htR]
  have hr : h=ls.length+1 := hR
  refine ⟨b,d,cells,c,hb,hBand,hLower,hUpper,hC,hw,hr,hr.trans_le hRank,hCell,hCoin,
    htR,hθ,hs',hg,?_,?_⟩
  · simpa only [hR] using hPay
  · simpa only [hR] using hFin

end Erdos708.H6LocalCarrierCell

#print axioms Erdos708.H6LocalCarrierCell.local_checked_finite_payment
