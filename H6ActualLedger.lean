module

public import H6CarrierKeys
public import H6GlobalPayment
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6ActualLedger
open Erdos708.H6 Erdos708.H6ActualCarriers Erdos708.H6CarrierKeys
open Erdos708.H6RoundedRows Erdos708.H6ReciprocalRound

theorem real_site_round_bounds (a : PrimeTable) (hn:a.Nonneg) (hc:a.Capped) (x:ℤ) :
    (16/17:ℝ)*max (a.eval x-6) 0 ≤
      max ((∑ p∈a.bases,signedRounded a p x)-(96/17:ℝ)) 0 ∧
    max ((∑ p∈a.bases,signedRounded a p x)-1) 0 ≤ max (a.eval x-1) 0 := by
  let xs := a.bases.toList.map (fun p=>Erdos708.H6ActualTrim.component a p x)
  have hx : ∀ v∈xs,0≤v ∧ v≤1 := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    have h := Finset.mem_toList.mp hp
    exact ⟨Erdos708.H6ActualTrim.component_nonneg a hn p h x,
      Erdos708.H6ActualTrim.component_le_one a hn hc p h x⟩
  have h := round_source_target_hinges xs hx
  have he : xs.sum=a.eval x := Finset.sum_map_toList _ _
  have he' : (xs.map Erdos708.H6RealRound.round).sum=∑ p∈a.bases,signedRounded a p x := by
    unfold xs
    rw [List.map_map,Finset.sum_map_toList]
    rfl
  rwa [he,he'] at h

theorem rounded_cast_nat (a : PrimeTable) (k : ℕ) :
    (∑ p∈a.bases,signedRounded a p (k:ℤ))=score a k := by
  unfold score
  apply Finset.sum_congr rfl
  intro p hp
  simp [rounded,signedRounded,hp]

def natSite : ℕ ↪ ℤ := ⟨Int.ofNat,fun _ _ h=>Int.ofNat.inj h⟩

theorem literal_prefix_map (M : ℕ) :
    (Finset.Ioc 0 M).map natSite = sourcePrefix M := by
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hx
    change (n:ℤ)∈Finset.Ioc (0:ℤ) (M:ℤ)
    obtain ⟨h0,hM⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨by exact_mod_cast h0,by exact_mod_cast hM⟩
  · intro hx
    change x∈Finset.Ioc (0:ℤ) (M:ℤ) at hx
    obtain ⟨h0,hM⟩ := Finset.mem_Ioc.mp hx
    let n := x.toNat
    have hcast : (n:ℤ)=x := Int.toNat_of_nonneg h0.le
    have hpos:0<n := by exact_mod_cast (hcast.symm ▸ h0)
    have hle:n≤M := by
      rw [←hcast] at hM
      exact_mod_cast hM
    exact Finset.mem_map.mpr ⟨n,Finset.mem_Ioc.mpr ⟨hpos,hle⟩,hcast⟩

noncomputable def targetHinge (a : PrimeTable) (x : ℤ) : ℝ :=
  max ((∑ p∈a.bases,signedRounded a p x)-1) 0

noncomputable def sourceCharge (a : PrimeTable) (k : ℕ) : ℝ := score a k-(96/17:ℝ)

theorem original_hinge_of_rounded_charge (a:PrimeTable) (M:ℕ) (L:ℤ)
    (hn:a.Nonneg) (hc:a.Capped)
    (h : (∑ k∈hotSources a M,sourceCharge a k)/(16/17:ℝ)≤
      ∑ x∈window L M,targetHinge a x) :
    Hinge (sourcePrefix M) (window L M) a.eval 6 := by
  have hκ:(0:ℝ)<16/17 := by norm_num
  have hs :
      (∑ x∈sourcePrefix M, max ((∑ p∈a.bases,signedRounded a p x)-(96/17:ℝ)) 0) =
      ∑ k∈hotSources a M,sourceCharge a k := by
    unfold sourceCharge
    rw [←literal_prefix_map M,Finset.sum_map,←hot_only_rounded_hinge a M]
    apply Finset.sum_congr rfl
    intro k hk
    change max ((∑ p∈a.bases,signedRounded a p (k:ℤ))-(96/17:ℝ)) 0 = _
    rw [rounded_cast_nat]
  have hs' :
      (16/17:ℝ)*(∑ x∈sourcePrefix M,max (a.eval x-6) 0)≤
        ∑ k∈hotSources a M,sourceCharge a k := by
    rw [Finset.mul_sum,←hs]
    exact Finset.sum_le_sum (fun x _ => (real_site_round_bounds a hn hc x).1)
  have hU : (∑ x∈sourcePrefix M,max (a.eval x-6) 0) ≤ (∑ k∈hotSources a M,sourceCharge a k)/(16/17:ℝ) :=
    (le_div_iff₀ hκ).2 (by simpa only [mul_comm] using hs')
  have hu := hU.trans h
  exact hu.trans (Finset.sum_le_sum
    (fun x hx => (real_site_round_bounds a hn hc x).2))

theorem integrate_actual_key_payments (a:PrimeTable) (M:ℕ) (L:ℤ)
    (hn:a.Nonneg) (hc:a.Capped) (pay : Key→ℤ→ℝ)
    (hInterval : ∀ c∈chargedKeys a M hn hc,
      (∑ k∈(hotSources a M).attach, if (carrierAt a M hn hc k).key=c
          then sourceCharge a k.val else 0)/(16/17:ℝ) ≤ ∑ x∈window L M,pay c x)
    (hTarget : ∀ x∈window L M,
      (∑ c∈chargedKeys a M hn hc,pay c x)≤targetHinge a x) :
    Hinge (sourcePrefix M) (window L M) a.eval 6 := by
  classical
  apply original_hinge_of_rounded_charge a M L hn hc
  have hh := Erdos708.H6GlobalPayment.integrate_signed
    (hotSources a M).attach (window L M) (chargedKeys a M hn hc)
    (fun k => (carrierAt a M hn hc k).key) (fun k => sourceCharge a k.val)
    (targetHinge a) pay (fun k _ => assigned_is_charged a M hn hc k) hInterval hTarget
  simpa only [Finset.sum_attach] using hh

end Erdos708.H6ActualLedger
#print axioms Erdos708.H6ActualLedger.real_site_round_bounds
#print axioms Erdos708.H6ActualLedger.original_hinge_of_rounded_charge
#print axioms Erdos708.H6ActualLedger.integrate_actual_key_payments
