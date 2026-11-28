module

public import H6SourceProfiles
public import H6CommonPayment
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6OriginalSiteCap
open Erdos708.H6 Erdos708.H6ActualCarriers Erdos708.H6CarrierKeys Erdos708.H6RoundedRows
open Erdos708.H6LiteralLocalization Erdos708.H6ComplementMinimum Erdos708.H6AnnulusLabels Erdos708.H6SourceProfiles

noncomputable def onSupport (a : PrimeTable) (C : Finset ℕ) : Finset a.bases :=
  Finset.univ.filter (fun p => p.val∈C)

theorem support_subsets (a : PrimeTable) (C D : Finset ℕ) (hC : C⊆a.bases)
    (h : onSupport a C ⊆ onSupport a D) : C⊆D := by
  intro p hp
  let q : a.bases := ⟨p,hC hp⟩
  have hh : q∈onSupport a C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
  exact (Finset.mem_filter.mp (h hh)).2

theorem label_at_target_weight (a : PrimeTable) (r : ℕ) (x : ℤ) (p : ℕ)
    (hr:0<r) (hx:x≠0) (hp:p∈a.bases) (hl:x.natAbs.factorization p=r.factorization p) :
    signedRounded a p x = rounded a r p := by
  unfold signedRounded rounded
  rw [ite_eq_left hp]
  congr 1
  exact same_label_same_component a p (a.bases_prime p hp) x (r:ℤ) hx
    (by exact_mod_cast hr.ne') (by simpa using hl)

theorem label_at_target_full (r : ℕ) (x : ℤ) (p : ℕ)
    (hl:x.natAbs.factorization p=r.factorization p) :
    full x.natAbs p=full r p := by simp [full,hl]

/-- Actual physical per-site probability cap. This checks the hypotheses
of the common law from original active exponent labels. Each label key is
used once, even if many original source sites had that same carrier. -/
theorem original_site_probability_cap {K : Type} (a : PrimeTable) (M : ℕ)
    (S : Finset K) (r : K→ℕ) (rep : ∀ c, LocalCarrier a (r c))
    (hn:a.Nonneg) (hc:a.Capped) (x : ℤ) (hx:x≠0)
    (hR : ∀ c∈S,0<r c ∧ r c≤M ∧ (96/17:ℝ)<score a (r c))
    (hX : ∀ c∈S, ∀ p∈(rep c).bases, x.natAbs.factorization p=(r c).factorization p)
    (hKey : ∀ {c d},c∈S → d∈S → (rep c).key=(rep d).key → c=d)
    (α b : ℝ) (hα:0≤α) (hα1:α≤1) (hb:0<b)
    (hBand : ∀ c∈S,b≤rounded a (r c) (rep c).terminal) :
    let C := fun c => onSupport a (rep c).bases
    let P := fun c => carrierProduct (r c) (rep c).bases
    let J := fun c => complement (rep c).bases
      (Nat.floor (((96/17:ℝ)-2)/rounded a (r c) (rep c).terminal))
    (∑ c∈S,α^(C c).card *
      ∏ i ∈ Erdos708.H6CommonPayment.eligibleAt (fun p : a.bases => full x.natAbs p.val)
        (M/(P c*J c)) \ C c, (1-α*min (signedRounded a i.val x/b) 1))≤1 := by
  classical
  intro C P J
  have hbas (c : K) : (rep c).bases⊆a.bases := fun p hp => ((rep c).support p hp).1
  have hprim (c : K) : (rep c).bases⊆(r c).primeFactors := fun p hp => ((rep c).support p hp).2
  have hPtarget (c : K) (hm:c∈S) :
      P c = carrierProduct x.natAbs (rep c).bases := by
    apply Finset.prod_congr rfl
    intro p hp
    exact (label_at_target_full (r c) x p (hX c hm p hp)).symm
  have hmin (c : K) (hm:c∈S) (p:ℕ) (hp:p∈(rep c).bases) :
      rounded a (r c) (rep c).terminal ≤ signedRounded a p x := by
    rw [label_at_target_weight a (r c) x p (hR c hm).1 hx (hbas c hp) (hX c hm p hp)]
    exact (rep c).min_on_bases p hp
  have hterm (c : K) : (rep c).terminal∈(rep c).bases := by simp [LocalCarrier.bases]
  refine Erdos708.H6CommonPayment.band_actual_factor_budget S C M P J
    (fun p : a.bases => full x.natAbs p.val) ?_ ?_ ?_ ?_ ?_
    hα hα1 hb (fun p => signedRounded a p.val x) ?_ ?_
  · intro c hm
    exact Nat.mul_pos (product_pos (r c) (rep c).bases (hprim c))
      (complement_pos _ _)
  · intro c d hcm hdm hsub
    have hsub' := support_subsets a (rep c).bases (rep d).bases (hbas c) hsub
    rw [hPtarget c hcm,hPtarget d hdm]
    unfold carrierProduct
    apply Finset.prod_le_prod_of_subset_of_one_le hsub'
    intro p hp _
    have he := label_at_target_full (r d) x p (hX d hdm p hp)
    rw [he]
    exact Nat.succ_le_of_lt ((Nat.prime_of_mem_primeFactors (hprim d hp)).pos.trans_le (prime_le_full _ _ (hprim d hp)))
  · intro c d hcm hdm hsub
    have hsub' := support_subsets a (rep c).bases (rep d).bases (hbas c) hsub
    have hh := hmin d hdm (rep c).terminal (hsub' (hterm c))
    rw [label_at_target_weight a (r c) x _ (hR c hcm).1 hx
      (hbas c (hterm c)) (hX c hcm _ (hterm c))] at hh
    apply complement_mono hsub'
    exact Nat.floor_mono (div_le_div_of_nonneg_left (by norm_num) (rep d).theta_pos hh)
  · intro c d hcm hdm heq
    have hsub := support_subsets a _ _ (hbas c) heq.le
    have hsup := support_subsets a _ _ (hbas d) heq.ge
    apply hKey hcm hdm
    ext q
    obtain ⟨p,e⟩ := q
    change (p,e)∈keyOn (r c) (rep c).bases ↔ (p,e)∈keyOn (r d) (rep d).bases
    rw [key_mem,key_mem]
    constructor
    · rintro ⟨hp,hp'⟩
      exact ⟨hsub hp,hp'.trans ((hX c hcm p hp).symm.trans (hX d hdm p (hsub hp)))⟩
    · rintro ⟨hp,hp'⟩
      exact ⟨hsup hp,hp'.trans ((hX d hdm p hp).symm.trans (hX c hcm p (hsup hp)))⟩
  · intro c hm p hp
    have hpC : p.val∈(rep c).bases := (Finset.mem_filter.mp hp).2
    rw [label_at_target_full (r c) x p.val (hX c hm p.val hpC)]
    exact cutoff_applies_to_every_base a (r c) M (rep c)
      (hR c hm).1 (hR c hm).2.1 hn hc (hR c hm).2.2 p.val p.property
  · intro p
    have h0 := Erdos708.H6ActualTrim.component_nonneg a hn p.val p.property x
    have h1 := Erdos708.H6ActualTrim.component_le_one a hn hc p.val p.property x
    have hp := (Erdos708.H6RealRound.bounds h0 h1).1
    exact (mul_nonneg (by norm_num) h0).trans hp
  · intro c hm p hp
    exact (hBand c hm).trans (hmin c hm p.val ((Finset.mem_filter.mp hp).2))

end Erdos708.H6OriginalSiteCap
#print axioms Erdos708.H6OriginalSiteCap.label_at_target_weight
#print axioms Erdos708.H6OriginalSiteCap.original_site_probability_cap
