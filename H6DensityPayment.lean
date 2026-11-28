module

public import H6LiteralLocalization
public import H6HeavyTrim
public import H6SignedAnnulus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6DensityPayment
open Erdos708.H6SignedAnnulus Erdos708.H6LiteralLocalization Erdos708.H6ComplementMinimum
open Erdos708.H6PrimorialMinimum

theorem list_density_eq (ps : List ℕ) :
    Erdos708.H6PrimorialMinimum.product d ps = Erdos708.H6SignedAnnulus.density ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change d p * Erdos708.H6PrimorialMinimum.product d ps =
      (1-1/(p:ℝ))*Erdos708.H6SignedAnnulus.density ps
    rw [ih,d]

theorem literal_density_compare (C : Finset ℕ) (j : ℕ)
    (hC : ∀ p∈C,p.Prime) (hlen : j+C.card ≤ H6Finite.primes.length) :
    Erdos708.H6PrimorialMinimum.product (fun p => (p:ℝ)) (H6Finite.primes.take j) *
      Erdos708.H6PrimorialMinimum.product d ((H6Finite.primes.drop j).take C.card) ≤
    Erdos708.H6SignedAnnulus.density C.toList * (complement C j : ℝ) := by
  obtain ⟨X,hX,hprod⟩ := complement_witness C j
  have hnd : (C.toList++X.toList).Nodup :=
    List.nodup_append.mpr ⟨Finset.nodup_toList _,Finset.nodup_toList _,fun p hp q hq e => by
      subst q
      exact (hX.2 p (Finset.mem_toList.mp hq)).2 (Finset.mem_toList.mp hp)⟩
  have hp : ∀ p∈C.toList++X.toList,p.Prime := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact hC p (Finset.mem_toList.mp h)
    · exact (hX.2 p (Finset.mem_toList.mp h)).1
  have actual := literal_joint_primorial_minimum C.toList X.toList hnd hp
    (by simpa [hX.1] using hlen)
  simp only [Finset.length_toList,hX.1] at actual
  have hX' : Erdos708.H6PrimorialMinimum.product (fun p => (p:ℝ)) X.toList =
        (complement C j:ℝ) := by
    rw [Erdos708.H6HeavyTrim.product_cast,Finset.prod_toList, hprod]
  rw [list_density_eq C.toList,hX'] at actual
  exact actual

theorem literal_density_pos (C : Finset ℕ) (hC : ∀ p∈C,p.Prime) :
    0 < Erdos708.H6SignedAnnulus.density C.toList := by
  have ha : ∀ p ∈ C.toList, p.Prime := fun p hp => hC p (Finset.mem_toList.mp hp)
  generalize hh : C.toList = ps at ha ⊢
  clear hh
  induction ps with
  | nil => simp [Erdos708.H6SignedAnnulus.density]
  | cons p ps ih =>
    have hp := (ha p (by simp)).two_le
    have hpc : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
    have hp0 : (0:ℝ) < (p:ℝ) := by linarith
    have hs : (0:ℝ) < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_iff₀ hp0).2 (by linarith))
    exact mul_pos hs (ih (fun q hq => ha q (by simp [hq])))

/-- From exact signed annulus error bounds to the manuscript's normalized
    payment factor. No per-site negative payment is discarded. -/
theorem payment_factor (t ν ρ R K H eps E0 E1 N W : ℝ)
    (ht : 0≤t) (hν : ν≤t) (hρ : 0<ρ) (hR : 0<R) (hK : 0<K)
    (hH : 0≤H) (he : 0≤eps) (hE0 : 0<E0) (hE1 : 0<E1)
    (hD0 : E0 ≤ ν*ρ) (hD1 : E1 ≤ R*ρ)
    (hN : t*ρ-eps ≤ N) (hW : W≤t*H*(ρ+eps/R))
    (hpay : 0≤1-eps/E0-(1+eps/E1)*H/K) :
    ν*ρ*(1-eps/E0-(1+eps/E1)*H/K) ≤ N-W/K := by
  have hm : ν*ρ ≤ t*ρ := mul_le_mul_of_nonneg_right hν hρ.le
  have he0 := mul_le_mul_of_nonneg_left (hD0.trans hm) (div_nonneg he hE0.le)
  have eq0 : (eps/E0)*E0=eps := div_mul_cancel₀ _ hE0.ne'
  rw [eq0] at he0
  have he1 := mul_le_mul_of_nonneg_left hD1 (div_nonneg he hE1.le)
  have eq1 : (eps/E1)*E1=eps := div_mul_cancel₀ _ hE1.ne'
  rw [eq1] at he1
  have heR : eps/R ≤ (eps/E1)*ρ := by
    apply (div_le_iff₀ hR).2
    nlinarith only [he1]
  have heS : ρ+eps/R ≤ ρ*(1+eps/E1) := by nlinarith only [heR]
  have heW := hW.trans (mul_le_mul_of_nonneg_left heS (mul_nonneg ht hH))
  have hW' := div_le_div_of_nonneg_right heW hK.le
  have ht' := mul_le_mul_of_nonneg_right hm hpay
  have htar : t*ρ*(1-eps/E0-(1+eps/E1)*H/K) ≤ N-W/K := by
    simp only [div_eq_mul_inv] at *
    nlinarith only [he0,hN,hW']
  exact ht'.trans htar

end Erdos708.H6DensityPayment
#print axioms Erdos708.H6DensityPayment.literal_density_compare
#print axioms Erdos708.H6DensityPayment.literal_density_pos
#print axioms Erdos708.H6DensityPayment.payment_factor
