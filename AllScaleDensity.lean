module

public import H6DensityPayment

@[expose] public section


open Finset
open scoped BigOperators

namespace Erdos708.H6AllScaleDensity
open Erdos708.H6DensityPayment Erdos708.H6SignedAnnulus
open Erdos708.H6ComplementMinimum Erdos708.H6PrimorialMinimum

private theorem rho_sorted (ps : List ℕ) (k : ℕ) (hk : 0<k)
    (hge : ∀ p∈ps, k+1≤p) (hs : ps.Pairwise (·<·)) :
    (k:ℝ)/((k+ps.length : ℕ):ℝ) ≤ density ps := by
  induction ps generalizing k with
  | nil =>
    have hkr : (0:ℝ)<(k:ℝ) := by exact_mod_cast hk
    simp [density,hkr.ne']
  | cons p ps ih =>
    have hp := hge p (by simp)
    have hs' := List.pairwise_cons.mp hs
    have htail (q : ℕ) (hq : q∈ps) : k+1+1≤q := by
      have hlt := hs'.1 q hq
      omega
    have hRest := ih (k+1) (by omega) htail hs'.2
    have hBase := d_mono (p := k+1) (q := p) (by omega) hp
    have hkr : (0:ℝ)<(k:ℝ) := by exact_mod_cast hk
    have h1 : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
    have hBase' : (k:ℝ)/((k+1:ℕ):ℝ) ≤ 1-1/(p:ℝ) := by
      have he : (k:ℝ)/((k+1:ℕ):ℝ) = d (k+1) := by
        unfold d
        push_cast
        field_simp; ring
      rwa [he]
    have hFact : (k:ℝ)/((k+(p::ps).length:ℕ):ℝ) =
        ((k:ℝ)/((k+1:ℕ):ℝ))*(((k+1:ℕ):ℝ)/((k+1+ps.length:ℕ):ℝ)) := by
      simp only [List.length_cons]
      rw [show k+(ps.length+1)=k+1+ps.length by omega]
      field_simp
    have hRest0 : 0≤((k+1:ℕ):ℝ)/((k+1+ps.length:ℕ):ℝ) := by positivity
    have hBase0 : 0≤1-1/(p:ℝ) := (div_nonneg hkr.le h1.le).trans hBase'
    rw [hFact]
    exact mul_le_mul hBase' hRest hRest0 hBase0

/-- Uniform density floor for the literal distinct true carrier primes;
no bounded prime table or estimate from analytic number theory. -/
theorem density_card_lower (C : Finset ℕ) (hC : ∀ p∈C, p.Prime) :
    1/((C.card+1:ℕ):ℝ) ≤ density C.toList := by
  let ps := sortNat C.toList
  have hp : ps.Perm C.toList := List.mergeSort_perm _ _
  have hge : ∀ p∈ps, 2≤p := fun p h => (hC p (mem_toList.mp (hp.mem_iff.mp h))).two_le
  have hs := sorted_nat_nodup C.toList C.nodup_toList
  have h := rho_sorted ps 1 (by omega) (by simpa using hge) hs
  have he : density ps = density C.toList := by
    rw [←list_density_eq ps,←list_density_eq C.toList]
    exact (hp.map d).prod_eq
  rw [he,hp.length_eq,Finset.length_toList,Nat.add_comm 1] at h
  simpa only [Nat.cast_one] using h

private theorem product_sorted (ps : List ℕ) (k : ℕ)
    (hge : ∀ p∈ps, k+1≤p) (hs : ps.Pairwise (·<·)) :
    (k+ps.length).factorial ≤ k.factorial*ps.prod := by
  induction ps generalizing k with
  | nil => simp
  | cons p ps ih =>
    have hp := hge p (by simp)
    have hs' := List.pairwise_cons.mp hs
    have htail (q : ℕ) (hq : q∈ps) : k+1+1≤q := by
      have hlt := hs'.1 q hq
      omega
    have hf := ih (k+1) htail hs'.2
    have hstep : (k+1).factorial ≤ k.factorial*p := by
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ hp |>.trans_eq (Nat.mul_comm _ _)
    simp only [List.length_cons,List.prod_cons]
    rw [show k+(ps.length+1)=k+1+ps.length by omega, ←Nat.mul_assoc]
    exact hf.trans (Nat.mul_le_mul_right _ hstep)

/-- The least admissible complement product itself is at least (j+1)!,
regardless of which finite carrier primes are excluded. -/
theorem complement_factorial_lower (C : Finset ℕ) (j : ℕ) :
    (j+1).factorial ≤ complement C j := by
  obtain ⟨X,hX,hprod⟩ := complement_witness C j
  let ps := sortNat X.toList
  have hp : ps.Perm X.toList := List.mergeSort_perm _ _
  have hge : ∀ p∈ps, 2≤p := fun p h => (hX.2 p (mem_toList.mp (hp.mem_iff.mp h))).1.two_le
  have hs := sorted_nat_nodup X.toList X.nodup_toList
  have h := product_sorted ps 1 (by simpa using hge) hs
  rw [hp.length_eq,Finset.length_toList,hX.1,hp.prod_eq,Finset.prod_toList] at h
  simpa [hprod,Nat.add_comm 1] using h

private theorem factorial_doubles (h : ℕ) :
    362880 * 2^h * (h+1) ≤ (h+9).factorial := by
  induction h with
  | zero => decide +kernel
  | succ h ih =>
    have hs : 2*(h+2) ≤ (h+1)*(h+10) := by
      calc
        2*(h+2) ≤ (h+1)*4 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    calc
      362880 * 2^(h+1) * (h+2) = (362880*2^h)*(2*(h+2)) := by rw [pow_succ]; ring
      _ ≤ (362880*2^h)*((h+1)*(h+10)) := Nat.mul_le_mul_left _ hs
      _ = (362880*2^h*(h+1))*(h+10) := by ring
      _ ≤ ((h+9).factorial)*(h+10) := Nat.mul_le_mul_right _ ih
      _ = _ := by
        rw [show h+1+9=h+9+1 by omega]
        simpa only [show h+10=h+9+1 by omega,Nat.mul_comm] using (Nat.factorial_succ (h+9)).symm

/-- Exact all-scale target error estimate; its stronger constant 1/9!
also avoids a separate rank-table gate in the small terminal tail. -/
theorem tail_interval_error_strong (C : Finset ℕ) (j : ℕ)
    (hC : ∀ p∈C, p.Prime) (hj : C.card+8≤j) :
    (2:ℝ)^C.card/(density C.toList*(complement C j:ℝ)) ≤ 1/362880 := by
  have hρ := density_card_lower C hC
  have hg := complement_factorial_lower C j
  have hfac : (C.card+9).factorial ≤ (j+1).factorial :=
    Nat.factorial_le (by omega)
  have hf := (factorial_doubles C.card).trans (hfac.trans hg)
  have hfr : (362880:ℝ)*2^C.card*((C.card+1:ℕ):ℝ)≤(complement C j:ℝ) := by
    exact_mod_cast hf
  have hposC : 0<(complement C j:ℝ) := by exact_mod_cast complement_pos C j
  have hposρ := literal_density_pos C hC
  apply (div_le_iff₀ (mul_pos hposρ hposC)).2
  have h1 : 0<((C.card+1:ℕ):ℝ) := by positivity
  have hnorm := mul_le_mul_of_nonneg_right hρ hposC.le
  have hbound : (362880:ℝ)*2^C.card ≤ (complement C j:ℝ)/((C.card+1:ℕ):ℝ) :=
    (le_div_iff₀ h1).2 hfr
  have hfinal : (362880:ℝ)*2^C.card ≤ density C.toList*(complement C j:ℝ) :=
    hbound.trans (by simpa only [one_div,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc,one_mul] using hnorm)
  linarith only [hfinal]

theorem tail_interval_error (C : Finset ℕ) (j : ℕ)
    (hC : ∀ p∈C, p.Prime) (hj : C.card+8≤j) :
    (2:ℝ)^C.card/(density C.toList*(complement C j:ℝ)) ≤ 1/10000 :=
  (tail_interval_error_strong C j hC hj).trans (by norm_num)

end Erdos708.H6AllScaleDensity

#print axioms Erdos708.H6AllScaleDensity.density_card_lower
#print axioms Erdos708.H6AllScaleDensity.complement_factorial_lower
#print axioms Erdos708.H6AllScaleDensity.tail_interval_error_strong
#print axioms Erdos708.H6AllScaleDensity.tail_interval_error

namespace Erdos708.H6AllScaleDensity

/-- Both actual tail payment error indices (d and d+1) clear the
universal rank gap once the terminal is ≤1/4; the certified tail only
uses the smaller regime θ<1/32. -/
theorem small_terminal_rank_gap (θ : ℝ) (h : ℕ) (hθ : 0<θ) (hu : θ≤1/4)
    (hh : 1≤h) (hc : ((h-1:ℕ):ℝ)*θ≤1) :
    h+8≤Nat.floor (((96/17:ℝ)-2)/θ) := by
  have hH : ((h-1:ℕ):ℝ) = (h:ℝ)-1 := by rw [Nat.cast_sub hh,Nat.cast_one]
  have hb : ((h+8:ℕ):ℝ)*θ ≤ (96/17:ℝ)-2 := by
    push_cast
    rw [hH] at hc
    nlinarith only [hc,hu]
  exact Nat.le_floor ((le_div_iff₀ hθ).2 hb)

theorem tail_both_actual_errors (C : Finset ℕ) (θ : ℝ)
    (hC : ∀ p∈C, p.Prime) (hθ : 0<θ) (hu : θ≤1/4)
    (hh : 1≤C.card) (hc : ((C.card-1:ℕ):ℝ)*θ≤1) :
    let j := Nat.floor (((96/17:ℝ)-2)/θ)
    (2:ℝ)^C.card/(Erdos708.H6SignedAnnulus.density C.toList*
      (Erdos708.H6ComplementMinimum.complement C j:ℝ)) ≤ 1/10000 ∧
    (2:ℝ)^C.card/(Erdos708.H6SignedAnnulus.density C.toList*
      (Erdos708.H6ComplementMinimum.complement C (j+1):ℝ)) ≤ 1/10000 := by
  let j := Nat.floor (((96/17:ℝ)-2)/θ)
  have h := small_terminal_rank_gap θ C.card hθ hu hh hc
  exact ⟨tail_interval_error C j hC h,tail_interval_error C (j+1) hC (h.trans (Nat.le_succ _))⟩

end Erdos708.H6AllScaleDensity

#print axioms Erdos708.H6AllScaleDensity.small_terminal_rank_gap
#print axioms Erdos708.H6AllScaleDensity.tail_both_actual_errors
