module

public import H6ActualTrim
public import H6SignedAnnulus
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6DenseTransport
open Erdos708.H6

noncomputable def recMass (a : PrimeTable) : ℝ :=
  ∑ p ∈ a.bases, ∑ j ∈ Finset.range a.depth, a.inc p j / ((p : ℝ)^(j+1))

theorem sum_dot_count (a : PrimeTable) (M : ℕ) :
    (∑ x ∈ sourcePrefix M, a.eval x) =
      ∑ p ∈ a.bases, ∑ j ∈ Finset.range a.depth,
        a.inc p j * Erdos708.H6SignedAnnulus.countMultiples 0 M (p^(j+1)) := by
  unfold PrimeTable.eval
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  simp [Erdos708.H6SignedAnnulus.countMultiples, Erdos708.H6SignedAnnulus.siteWindow,
    sourcePrefix, active, Nat.cast_pow]

/-- Exact dense-case lower bound for the source mass of every actual trimmed
nonnegative table. The floor error is at most a fraction 1/30030. -/
theorem trimmed_prefix_mass (a : PrimeTable) (M : ℕ) (hn : a.Nonneg)
    (hcut : ∀ p ∈ a.bases, ∀ j ∈ Finset.range a.depth,
      M/30030 < p^(j+1) → a.inc p j = 0) :
    (M:ℝ)*(1-1/30030:ℝ)*recMass a ≤ ∑ x ∈ sourcePrefix M, a.eval x := by
  rw [sum_dot_count]
  unfold recMass
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro j hj
  let q := p^(j+1)
  by_cases hbig : M/30030 < q
  · rw [hcut p hp j hj hbig]
    simp
  · have hq : 0 < q := pow_pos (a.bases_prime p hp).pos _
    have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
    have hM : q*30030 ≤ M :=
      (Nat.le_div_iff_mul_le (by decide : (0:ℕ) < 30030)).1 (le_of_not_gt hbig)
    have hMr : (q:ℝ)*30030 ≤ (M:ℝ) := by exact_mod_cast hM
    have hm : (30030:ℝ) ≤ (M:ℝ)/(q:ℝ) :=
      (le_div_iff₀ hqr).2 (by simpa [mul_comm] using hMr)
    have herr := abs_lt.mp (Erdos708.H6SignedAnnulus.signed_count_error 0 M q hq)
    have hmass : (1-1/30030:ℝ)*((M:ℝ)/(q:ℝ)) ≤
        Erdos708.H6SignedAnnulus.countMultiples 0 M q := by
      linarith only [hm,herr.1]
    have hh := mul_le_mul_of_nonneg_left hmass (hn p hp j hj)
    simp only [div_eq_mul_inv,Nat.cast_pow,q] at hh ⊢
    nlinarith only [hh]


theorem hinge_of_captured_mass (a : PrimeTable) (h : a.Nonneg) (M : ℕ) (L : ℤ)
    (hcap : (M:ℝ) ≤ ∑ x ∈ sourcePrefix M, min (a.eval x) 6) :
    Hinge (sourcePrefix M) (window L M) a.eval 6 := by
  have hsum := atom_sum_prefix_le_window a h M L
  have hcard : (window L M).card = M := by
    simp [window,Int.card_Ioc]
  have hs : (∑ x ∈ sourcePrefix M, max (a.eval x - 6) 0) =
      (∑ x ∈ sourcePrefix M, a.eval x) - ∑ x ∈ sourcePrefix M, min (a.eval x) 6 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases le_total (a.eval x) 6 with hh | hh
    · rw [min_eq_left hh,max_eq_right (sub_nonpos.mpr hh)]
      ring
    · rw [min_eq_right hh,max_eq_left (sub_nonneg.mpr hh)]
  have ht : (∑ x ∈ window L M, a.eval x) - M ≤
       ∑ x ∈ window L M, max (a.eval x - 1) 0 := by
    calc
      _ = ∑ x ∈ window L M, (a.eval x - 1) := by
        simp [Finset.sum_sub_distrib,hcard]
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => le_max_left _ _)
  unfold Hinge
  rw [hs]
  linarith only [hcap,hsum,ht]

theorem dense_numeric_margin :
    (1:ℝ) < (1-1/30030:ℝ)*(1025/1024:ℝ) - (1025/1024:ℝ)^7/5040 := by norm_num

theorem dense_moment_closes (a v : PrimeTable) (h : a.Nonneg) (M : ℕ) (L : ℤ)
    (hv : ∀ x ∈ sourcePrefix M, v.eval x ≤ a.eval x)
    (hMass : (M:ℝ)*(1-1/30030:ℝ)*(1025/1024:ℝ)
        ≤ ∑ x ∈ sourcePrefix M, v.eval x)
    (hMoment : (∑ x ∈ sourcePrefix M, max (v.eval x - 6) 0)
        ≤ (M:ℝ)*(1025/1024:ℝ)^7/5040) :
    Hinge (sourcePrefix M) (window L M) a.eval 6 := by
  apply hinge_of_captured_mass a h M L
  have hmin : (∑ x ∈ sourcePrefix M, min (v.eval x) 6) ≤
      ∑ x ∈ sourcePrefix M, min (a.eval x) 6 :=
    Finset.sum_le_sum (fun x hx => min_le_min_right _ (hv x hx))
  have hs : (∑ x ∈ sourcePrefix M, min (v.eval x) 6) =
      (∑ x ∈ sourcePrefix M, v.eval x) - ∑ x ∈ sourcePrefix M, max (v.eval x-6) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases le_total (v.eval x) 6 with hh | hh
    · rw [min_eq_left hh,max_eq_right (sub_nonpos.mpr hh),sub_zero]
    · rw [min_eq_right hh,max_eq_left (sub_nonneg.mpr hh)]
      ring
  have hM : (0:ℝ) ≤ M := by exact_mod_cast Nat.zero_le M
  have hbound := mul_le_mul_of_nonneg_left dense_numeric_margin.le hM
  rw [hs] at hmin
  nlinarith only [hmin,hMass,hMoment,hbound]

def scaleTable (a : PrimeTable) (r : ℝ) : PrimeTable :=
  { a with inc := fun p j => r * a.inc p j }

theorem scale_mass (a : PrimeTable) (r : ℝ) :
    recMass (scaleTable a r) = r*recMass a := by
  unfold recMass scaleTable
  simp only [Finset.mul_sum, mul_div_assoc]

theorem scale_eval (a : PrimeTable) (r : ℝ) (x : ℤ) :
    (scaleTable a r).eval x = r*a.eval x := by
  unfold PrimeTable.eval scaleTable
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro j hj
  split <;> simp_all

theorem eval_nonneg (a : PrimeTable) (hn : a.Nonneg) (x : ℤ) : 0 ≤ a.eval x := by
  unfold PrimeTable.eval
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro j hj
  split
  · exact hn p hp j hj
  · rfl

/-- Heavy transport after pruning. Only the genuine distinct-prime seventh
    moment on a capped exact-mass table is supplied externally. -/
theorem heavy_of_seventh_moment (a : PrimeTable) (M : ℕ) (L : ℤ)
    (hna : a.Nonneg) (hcap : a.Capped)
    (hcut : ∀ p ∈ a.bases, ∀ j ∈ Finset.range a.depth,
      M/30030 < p^(j+1) → a.inc p j = 0)
    (hh : (1025/1024:ℝ) ≤ recMass a)
    (hMoment : ∀ v : PrimeTable, v.Nonneg → v.Capped →
      recMass v = (1025/1024:ℝ) →
      (∑ x ∈ sourcePrefix M, max (v.eval x-6) 0) ≤ (M:ℝ)*(1025/1024:ℝ)^7/5040) :
    Hinge (sourcePrefix M) (window L M) a.eval 6 := by
  let r : ℝ := (1025/1024:ℝ)/recMass a
  have hM : 0 < recMass a := lt_of_lt_of_le (by norm_num) hh
  have hr0 : 0 ≤ r := div_nonneg (by norm_num) hM.le
  have hr1 : r ≤ 1 := (div_le_iff₀ hM).2 (by simpa using hh)
  let v := scaleTable a r
  have hnv : v.Nonneg := by
    intro p hp j hj
    exact mul_nonneg hr0 (hna p hp j hj)
  have hcv : v.Capped := by
    intro p hp
    apply le_trans _ (hcap p hp)
    apply Finset.sum_le_sum
    intro j hj
    change r*a.inc p j ≤ a.inc p j
    simpa using mul_le_mul_of_nonneg_right hr1 (hna p hp j hj)
  have hcutV : ∀ p ∈ v.bases, ∀ j ∈ Finset.range v.depth,
      M/30030 < p^(j+1) → v.inc p j = 0 := by
    intro p hp j hj h
    change r*a.inc p j = 0
    rw [hcut p hp j hj h, mul_zero]
  have hscale : recMass v = (1025/1024:ℝ) := by
    change recMass (scaleTable a r) = _
    rw [scale_mass]
    exact div_mul_cancel₀ _ hM.ne'
  apply dense_moment_closes a v hna M L
  · intro x hx
    change (scaleTable a r).eval x ≤ _
    rw [scale_eval]
    simpa using mul_le_mul_of_nonneg_right hr1 (eval_nonneg a hna x)
  · simpa only [hscale] using trimmed_prefix_mass v M hnv hcutV
  · exact hMoment v hnv hcv hscale

end Erdos708.H6DenseTransport
#print axioms Erdos708.H6DenseTransport.trimmed_prefix_mass
#print axioms Erdos708.H6DenseTransport.hinge_of_captured_mass
#print axioms Erdos708.H6DenseTransport.dense_numeric_margin
#print axioms Erdos708.H6DenseTransport.dense_moment_closes

#print axioms Erdos708.H6DenseTransport.heavy_of_seventh_moment
