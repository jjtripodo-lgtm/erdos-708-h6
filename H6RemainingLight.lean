module

public import ActualPrimeMoment
public import H6ActualTrim
public import PhysicalFromH6

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6RemainingLight
open Erdos708.H6 Erdos708.H6ActualTrim Erdos708.H6DenseTransport

/-- This is the exact remaining analytic theorem. It retains all original
real input tables and signed target intervals, but only the trimmed
low reciprocal-mass branch; the dense branch is already proved. -/
def TrimmedLightHinge : Prop :=
  ∀ (a : PrimeTable) (M : ℕ) (L : ℤ), a.Nonneg → a.Capped → 0<M →
    (∀ p∈a.bases,∀ j∈Finset.range a.depth,
        M/30030<p^(j+1) → a.inc p j=0) →
    recMass a < (1025/1024:ℝ) →
    Hinge (sourcePrefix M) (window L M) a.eval 6

theorem nested_hinge_of_trimmed_light (hlight : TrimmedLightHinge) : NestedHingeSix := by
  intro a ha hc M hM L
  let v := trim a M
  have hv : v.Nonneg := trim_nonneg a ha M
  have hvc : v.Capped := trim_capped a ha hc M
  have hcut : ∀ p∈v.bases,∀ j∈Finset.range v.depth,
      M/30030<p^(j+1) → v.inc p j=0 := by
    intro p hp j hj hh
    change (if p^(j+1)≤M/30030 then a.inc p j else 0)=0
    exact ite_eq_right (not_le_of_gt hh)
  have hinner : Hinge (sourcePrefix M) (window L M) v.eval 6 := by
    rcases lt_or_ge (recMass v) (1025/1024:ℝ) with hh | hh
    · exact hlight v M L hv hvc hM hcut hh
    · exact heavy_hinge_actual v M L hv hvc hcut hh
  unfold Hinge at hinner ⊢
  have hs : (∑ x ∈ sourcePrefix M, max (a.eval x-6) 0) =
      ∑ x ∈ sourcePrefix M, max (v.eval x-6) 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    change x∈Finset.Ioc (0:ℤ) (M:ℤ) at hx
    obtain ⟨hx0,hxM⟩ := Finset.mem_Ioc.mp hx
    let k := x.toNat
    have hcast : (k:ℤ)=x := Int.toNat_of_nonneg hx0.le
    have hk : 0<k := by exact_mod_cast (hcast.symm ▸ hx0)
    have hkM : k≤M := by
      rw [←hcast] at hxM
      exact_mod_cast hxM
    rw [← hcast]
    exact (trim_source_hinge a ha hc k M hk hkM).symm
  rw [hs]
  exact hinner.trans (Finset.sum_le_sum fun x _ =>
    max_le_max (sub_le_sub_right (trim_eval_le a ha M x) _) le_rfl)

theorem original_cover_of_trimmed_light (hlight : TrimmedLightHinge)
    (A : Finset ℕ) (M : ℕ) (L : ℤ) (ha : ∀ a∈A,0<a) (hm : ∀ a∈A,a≤M) :
    ∃ S : Finset ℤ, S ⊆ window L M ∧
      S.card ≤ 6*A.card + Erdos708.CappedFractional.smallPrimeCount (12*A.card) ∧
      ((∏ a∈A,a : ℕ):ℤ) ∣ ∏ x∈S,x :=
  original_cover_of_nested_hinge_six (nested_hinge_of_trimmed_light hlight) A M L ha hm

end Erdos708.H6RemainingLight
#print axioms Erdos708.H6RemainingLight.nested_hinge_of_trimmed_light
#print axioms Erdos708.H6RemainingLight.original_cover_of_trimmed_light
