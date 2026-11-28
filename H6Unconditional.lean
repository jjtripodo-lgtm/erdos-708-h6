module

public import H6LocalKeyFramework
public import H6PriceTags
public import H6RemainingLight

@[expose] public section


/-! Unconditional H6 in the literal signed model, and the original
Erdős–Surányi interval product-cover bound. -/

open scoped BigOperators
namespace Erdos708.H6Unconditional
open H6 H6ActualCarriers H6CarrierKeys H6RoundedRows H6LiteralLocalization
open H6ComplementMinimum H6SignedAnnulus H6OriginalSiteCap H6CommonPayment
open H6ActualLedger H6AnnulusLabels H6DenseTransport H6LocalKeyFramework H6PriceTags
open H6DyadicActualPrice H6TailGrid H6ActualTailRows H6ActualIntervalPayment H6ActualTailAtSite

theorem original_key_paid (a : PrimeTable) (M r : ℕ) (L : ℤ)
    (rep : LocalCarrier a r) (hr : 0<r) (hrM : r≤M)
    (hh : (96/17:ℝ)<score a r) (hn:a.Nonneg) (hc:a.Capped)
    (hmass : recMass a≤(1025/1024:ℝ)) (c : Key) (hkey : rep.key=c) :
    let Q := ∑ n∈fibre a M hn hc c,sourceCharge a n
    ∃ (t : PriceTag) (lam K : ℝ),
      tagLower t≤rounded a r rep.terminal ∧
      Q/(16/17:ℝ) ≤ ∑ x∈bank a M r rep L,localPay a M r rep Q K lam x ∧
      ∀ x:ℤ,x≠0 → (∀ p∈rep.bases,x.natAbs.factorization p=r.factorization p) →
        localPay a M r rep Q K lam x ≤
          tagPrice t*targetHinge a x*eventMass a M r rep x (tagAlpha t) (tagLower t) := by
  classical
  intro Q
  let S := fibre a M hn hc c
  have hS := fibre_facts a M hn hc c rep hkey
  by_cases hsmall : rounded a r rep.terminal<(1:ℝ)/32
  · let lbl := originalLabel a r rep.terminal
    let g := tailGroup lbl
    let v := lbl.e-10
    let tt : PriceTag := Sum.inr (g,v)
    have hu := H6TailLocalPaid.tail_local_upper a M r rep hr hrM hh hn hc hmass S hS hsmall
    have hQ : 0≤Q := Finset.sum_nonneg (fun k hk=>sub_nonneg.mpr (hS k hk).2.2.1.le)
    refine ⟨tt,10,9/8,hu.1.2.1,?_,?_⟩
    · exact original_tail_interval_payment a M r L rep hr hrM hn hc hh hmass Q hQ hsmall
    · exact hu.2
  · obtain ⟨b,hb,hbLower,lam,_,hlo,hup⟩ :=
      H6FiniteLocalPaid.finite_local_paid a M r rep hr hrM hh hn hc hmass S hS (le_of_not_gt hsmall)
    obtain ⟨i,hi⟩ := finiteBand_surj b hb
    subst b
    exact ⟨Sum.inl i,lam,((finiteBand i).K.value:ℝ),hbLower,hlo L,hup⟩

/-- Light branch: the checked finite grid and all-scale tail share one
literal signed ledger. Nothing is assumed about a comparison certificate. -/
theorem trimmed_light_hinge : H6RemainingLight.TrimmedLightHinge := by
  classical
  intro a M L hn hc _ _ hmass
  let keys := chargedKeys a M hn hc
  let site (c : keys) : hotSources a M :=
    Classical.choose (charged_actual_source a M hn hc c.val c.property)
  let r (c : keys) := (site c).val
  let rep (c : keys) := carrierAt a M hn hc (site c)
  have rKey (c : keys) : (rep c).key=c.val :=
    Classical.choose_spec (charged_actual_source a M hn hc c.val c.property)
  have rHot (c : keys) : 0<r c ∧ r c≤M ∧ (96/17:ℝ)<score a (r c) :=
    hot_facts a M (site c)
  have paid (c : keys) := original_key_paid a M (r c) L (rep c)
    (rHot c).1 (rHot c).2.1 (rHot c).2.2 hn hc hmass.le c.val (rKey c)
  choose tag lam K hBand hLower hUpper using paid
  exact hinge_of_key_budget a M L hn hc r rep rHot rKey tag tagAlpha tagLower tagPrice
    tagParams any_tag_budget_le_one lam K hBand hLower hUpper

theorem nested_hinge_six : NestedHingeSix :=
  H6RemainingLight.nested_hinge_of_trimmed_light trimmed_light_hinge

/-- An original product of positive integers at most M is divisible into
a product of at most 6n + π(12n) distinct sites of any signed window of
length M. The original input contains no relaxed host or weight model. -/
theorem original_cover_six (A : Finset ℕ) (M : ℕ) (L : ℤ)
    (ha : ∀ a∈A,0<a) (hm : ∀ a∈A,a≤M) :
    ∃ S : Finset ℤ, S ⊆ window L M ∧
      S.card ≤ 6*A.card + Erdos708.CappedFractional.smallPrimeCount (12*A.card) ∧
      ((∏ a∈A,a : ℕ):ℤ) ∣ ∏ x∈S,x :=
  original_cover_of_nested_hinge_six nested_hinge_six A M L ha hm

end Erdos708.H6Unconditional
#print axioms Erdos708.H6Unconditional.original_key_paid
#print axioms Erdos708.H6Unconditional.trimmed_light_hinge
#print axioms Erdos708.H6Unconditional.nested_hinge_six
#print axioms Erdos708.H6Unconditional.original_cover_six
