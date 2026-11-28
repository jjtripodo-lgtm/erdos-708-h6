module

public import H6FiniteLocalPaid
public import H6TailLocalPaid
public import H6ActualLedger

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6LocalKeyFramework
open H6 H6ActualCarriers H6CarrierKeys H6RoundedRows H6LiteralLocalization
open H6ComplementMinimum H6SignedAnnulus H6OriginalSiteCap H6CommonPayment
open H6ActualLedger H6AnnulusLabels H6DenseTransport

theorem hot_facts (a : PrimeTable) (M : ℕ) (k : hotSources a M) :
    0<k.val ∧ k.val≤M ∧ (96/17:ℝ)<score a k.val := by
  have h := Finset.mem_filter.mp k.property
  exact ⟨(Finset.mem_Ioc.mp h.1).1,(Finset.mem_Ioc.mp h.1).2,h.2⟩

noncomputable def fibre (a : PrimeTable) (M : ℕ) (hn : a.Nonneg) (hc : a.Capped)
    (c : Key) : Finset ℕ := by
  classical
  exact ((hotSources a M).attach.filter (fun k => (carrierAt a M hn hc k).key=c)).map
    ⟨Subtype.val,Subtype.val_injective⟩

theorem fibre_facts (a : PrimeTable) (M : ℕ) (hn : a.Nonneg) (hc : a.Capped)
    (c : Key) {r : ℕ} (rep : LocalCarrier a r) (hr : rep.key=c) :
    ∀ n∈fibre a M hn hc c, 0<n ∧ n≤M ∧ (96/17:ℝ)<score a n ∧
      ∃ q : LocalCarrier a n, q.key=rep.key := by
  intro n hn'
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hn'
  have h := hot_facts a M k
  exact ⟨h.1,h.2.1,h.2.2,carrierAt a M hn hc k,(Finset.mem_filter.mp hk).2.trans hr.symm⟩

theorem fibre_charge (a : PrimeTable) (M : ℕ) (hn : a.Nonneg) (hc : a.Capped)
    (c : Key) :
    (∑ k∈fibre a M hn hc c, sourceCharge a k) =
      ∑ k∈(hotSources a M).attach, if (carrierAt a M hn hc k).key=c
        then sourceCharge a k.val else 0 := by
  classical
  unfold fibre
  rw [Finset.sum_map,Finset.sum_filter]
  rfl

noncomputable def outsideCut (a : PrimeTable) (M r : ℕ) (rep : LocalCarrier a r) : ℕ :=
  M/(carrierProduct r rep.bases * complement rep.bases
    (Nat.floor (((96/17:ℝ)-2)/rounded a r rep.terminal)))

noncomputable def eventMass (a : PrimeTable) (M r : ℕ) (rep : LocalCarrier a r)
    (x : ℤ) (α b : ℝ) : ℝ :=
  α^rep.bases.card *
    ∏ p∈ (eligibleAt (fun p : a.bases => full x.natAbs p.val) (outsideCut a M r rep)
        \ onSupport a rep.bases),
      (1-α*min (signedRounded a p.val x/b) 1)

theorem support_card (a : PrimeTable) {r : ℕ} (rep : LocalCarrier a r) :
    (onSupport a rep.bases).card=rep.bases.card := by
  classical
  have h : (onSupport a rep.bases).map
      (⟨Subtype.val,Subtype.val_injective⟩ : a.bases ↪ ℕ)=rep.bases := by
    ext p
    simp only [Finset.mem_map, onSupport,Finset.mem_filter, Finset.mem_univ,true_and]
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro hp
      exact ⟨⟨p,(rep.support p hp).1⟩,hp,rfl⟩
  rw [←Finset.card_map (f := (⟨Subtype.val,Subtype.val_injective⟩ : a.bases ↪ ℕ))
      (s := onSupport a rep.bases),h]

theorem event_cap {K : Type} (a : PrimeTable) (M : ℕ)
    (S : Finset K) (r : K→ℕ) (rep : ∀ c, LocalCarrier a (r c))
    (hn:a.Nonneg) (hc:a.Capped) (x : ℤ) (hx:x≠0)
    (hR : ∀ c∈S,0<r c ∧ r c≤M ∧ (96/17:ℝ)<score a (r c))
    (hX : ∀ c∈S, ∀ p∈(rep c).bases, x.natAbs.factorization p=(r c).factorization p)
    (hKey : ∀ {c d},c∈S → d∈S → (rep c).key=(rep d).key → c=d)
    (α b : ℝ) (hα:0≤α) (hα1:α≤1) (hb:0<b)
    (hBand : ∀ c∈S,b≤rounded a (r c) (rep c).terminal) :
    (∑ c∈S,eventMass a M (r c) (rep c) x α b)≤1 := by
  have h := original_site_probability_cap a M S r rep hn hc x hx hR hX hKey α b hα hα1 hb hBand
  simpa only [eventMass,outsideCut,support_card] using h

noncomputable def bank (a : PrimeTable) (M r : ℕ) (rep : LocalCarrier a r) (L : ℤ) :
    Finset ℤ := anchoredBank L M (carrierProduct r rep.bases) 1 rep.bases.toList

theorem bank_sub_window (a : PrimeTable) (M r : ℕ) (rep : LocalCarrier a r) (L : ℤ) :
    bank a M r rep L ⊆ window L M := by
  intro x hx
  exact (Finset.mem_filter.mp hx).1

theorem zero_not_bank (a : PrimeTable) (M r : ℕ) (rep : LocalCarrier a r) (L : ℤ) :
    0∉bank a M r rep L := by
  intro h
  have hf := (Finset.mem_filter.mp h).2.2.2
  have hi : rep.terminal∈rep.bases.toList := by simp [LocalCarrier.bases]
  exact hf rep.terminal hi (by simp)

theorem bank_labels (a : PrimeTable) (M r : ℕ) (rep : LocalCarrier a r) (L x : ℤ)
    (hx : x∈bank a M r rep L) :
    ∀ p∈rep.bases,x.natAbs.factorization p=r.factorization p := by
  have hx0 : x≠0 := fun h => zero_not_bank a M r rep L (h ▸ hx)
  exact ((annulus_iff_labels r rep.bases (fun p hp=>(rep.support p hp).2) x L M hx0).1 hx).2

noncomputable def localPay (a : PrimeTable) (M r : ℕ) (rep : LocalCarrier a r)
    (Q K lam : ℝ) (x : ℤ) : ℝ :=
  lam*(Q/(((M/carrierProduct r rep.bases:ℕ):ℝ)*density rep.bases.toList))*
    (1-(outsideTable a rep.bases (rounded a r rep.terminal) (outsideCut a M r rep)).eval x/K)

theorem sum_on_bank (a : PrimeTable) (M r : ℕ) (rep : LocalCarrier a r) (L : ℤ) (f : ℤ→ℝ) :
    (∑ x∈window L M,if x∈bank a M r rep L then f x else 0)=∑ x∈bank a M r rep L,f x := by
  rw [←Finset.sum_filter]
  congr 1
  ext x
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨bank_sub_window a M r rep L h,h⟩⟩

end Erdos708.H6LocalKeyFramework

namespace Erdos708.H6LocalKeyFramework
open H6 H6ActualCarriers H6CarrierKeys H6RoundedRows H6LiteralLocalization
open H6ComplementMinimum H6SignedAnnulus H6OriginalSiteCap H6CommonPayment
open H6ActualLedger H6AnnulusLabels H6DenseTransport

/-- Integration of signed payments. Only active carriers enter a site's
probability budget; negative active payments are not discarded. -/
theorem hinge_of_key_budget {τ : Type}
    (a : PrimeTable) (M : ℕ) (L : ℤ) (hn:a.Nonneg) (hc:a.Capped)
    (r : (chargedKeys a M hn hc) → ℕ) (rep : ∀ c,LocalCarrier a (r c))
    (rHot : ∀ c,0<r c ∧ r c≤M ∧ (96/17:ℝ)<score a (r c))
    (rKey : ∀ c,(rep c).key=c.val)
    (tag : chargedKeys a M hn hc→τ)
    (α lower γ : τ→ℝ) (hParam : ∀ t,(0≤α t ∧ α t≤1) ∧ 0<lower t ∧ 0≤γ t)
    (hBudget : ∀ S : Finset τ,(∑ t∈S,γ t)≤1)
    (mult cost : chargedKeys a M hn hc→ℝ)
    (hBand : ∀ c,lower (tag c)≤rounded a (r c) (rep c).terminal)
    (hLower : ∀ c : chargedKeys a M hn hc,
      (∑ k∈fibre a M hn hc c.val,sourceCharge a k)/(16/17:ℝ) ≤
        ∑ x∈bank a M (r c) (rep c) L,
          localPay a M (r c) (rep c) (∑ k∈fibre a M hn hc c.val,sourceCharge a k)
            (cost c) (mult c) x)
    (hUpper : ∀ (c : chargedKeys a M hn hc) (x : ℤ),x≠0 →
      (∀ p∈(rep c).bases,x.natAbs.factorization p=(r c).factorization p) →
      localPay a M (r c) (rep c) (∑ k∈fibre a M hn hc c.val,sourceCharge a k)
          (cost c) (mult c) x ≤
        γ (tag c)*targetHinge a x*eventMass a M (r c) (rep c) x (α (tag c)) (lower (tag c))) :
    Hinge (sourcePrefix M) (window L M) a.eval 6 := by
  classical
  let keys := chargedKeys a M hn hc
  let picked c := bank a M (r c) (rep c) L
  let Q (c : keys) := ∑ k∈fibre a M hn hc c.val,sourceCharge a k
  let f (c : keys) := localPay a M (r c) (rep c) (Q c) (cost c) (mult c)
  let pay (c : Key) (x : ℤ) := if h : c∈keys then if x∈picked ⟨c,h⟩ then f ⟨c,h⟩ x else 0 else 0
  apply integrate_actual_key_payments a M L hn hc pay
  · intro c hc'
    let d : keys := ⟨c,hc'⟩
    have hd : c∈keys := hc'
    simp only [pay,dite_eq_left hd]
    change _ ≤ ∑ x∈window L M,if x∈bank a M (r d) (rep d) L then f d x else 0
    rw [sum_on_bank,←fibre_charge a M hn hc c]
    exact hLower d
  · intro x hx
    rw [←Finset.sum_attach keys]
    simp only [pay,dif_pos (Subtype.property _)]
    by_cases hx0 : x=0
    · subst x
      have hzero : (∑ c∈keys.attach,if 0∈picked c then f c 0 else 0)=0 := by
        apply Finset.sum_eq_zero
        intro c _
        exact if_neg (zero_not_bank a M (r c) (rep c) L)
      rw [hzero]
      exact le_max_right _ _
    rw [←Finset.sum_filter]
    let active := keys.attach.filter (fun c => x∈picked c)
    let tags := active.image tag
    change (∑ c∈active,f c x) ≤ targetHinge a x
    rw [←Finset.sum_fiberwise_of_maps_to (s := active) (t := tags) (g := tag)
      (fun c hc => Finset.mem_image.mpr ⟨c,hc,rfl⟩) (fun c => f c x)]
    have hT : 0≤targetHinge a x := le_max_right _ _
    have locally (t : τ) : (∑ c∈active.filter (fun c=>tag c=t),f c x)≤γ t*targetHinge a x := by
      let subt := active.filter (fun c=>tag c=t)
      change (∑ c∈subt,f c x)≤_
      have hlabel : ∀ c∈subt,∀ p∈(rep c).bases,x.natAbs.factorization p=(r c).factorization p :=
        fun c hc p hp => bank_labels a M (r c) (rep c) L x
          (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 p hp
      have hp := hParam t
      have hcap := event_cap a M subt r rep hn hc x hx0 (fun c _=>rHot c) hlabel
        (fun {c d} _ _ h => Subtype.ext ((rKey c).symm.trans (h.trans (rKey d))))
        (α t) (lower t) hp.1.1 hp.1.2 hp.2.1
        (fun c hm => by rw [←(Finset.mem_filter.mp hm).2]; exact hBand c)
      calc
        _ ≤ ∑ c∈subt,γ t*targetHinge a x*eventMass a M (r c) (rep c) x (α t) (lower t) := by
          apply Finset.sum_le_sum
          intro c hm
          rw [←(Finset.mem_filter.mp hm).2]
          exact hUpper c x hx0 (hlabel c hm)
        _ = (γ t*targetHinge a x)*(∑ c∈subt,eventMass a M (r c) (rep c) x (α t) (lower t)) := by
          rw [Finset.mul_sum]
        _ ≤ γ t*targetHinge a x := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hcap (mul_nonneg hp.2.2 hT)
    calc
      _ ≤ ∑ t∈tags,γ t*targetHinge a x := Finset.sum_le_sum (fun t _ => locally t)
      _ = (∑ t∈tags,γ t)*targetHinge a x := by rw [Finset.sum_mul]
      _ ≤ targetHinge a x := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hBudget tags) hT

end Erdos708.H6LocalKeyFramework
#print axioms Erdos708.H6LocalKeyFramework.hinge_of_key_budget
