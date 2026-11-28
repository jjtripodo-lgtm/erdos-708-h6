module

public import H6RationalAnalytic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section


/-! Exact weighted prefix moments, including grouped layers at a prime base. -/

open Finset
open scoped BigOperators Nat

namespace Erdos708.H6RationalAnalytic

noncomputable section

private theorem power_tangent (s x : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (r : ℕ) :
    s^(r+1) + (r+1 : ℕ) * x * s^r ≤ (s+x)^(r+1) := by
  induction r with
  | zero => norm_num
  | succ r hr =>
    have sm := mul_le_mul_of_nonneg_right hr (show 0 ≤ s+x by positivity)
    rw [← pow_succ (s+x) (r+1)] at sm
    calc
      s^(r+1+1) + (r+1+1 : ℕ)*x*s^(r+1) ≤
          (s^(r+1) + (r+1 : ℕ)*x*s^r)*(s+x) := by
        simp only [pow_succ s (r+1), pow_succ s r, Nat.cast_add, Nat.cast_one]
        nlinarith [mul_nonneg (by positivity : 0 ≤ (r : ℝ)+1) (mul_nonneg (sq_nonneg x) (pow_nonneg hs r))]
      _ ≤ (s+x)^(r+1+1) := sm

theorem elemSym_nonneg_prefix (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) (r : ℕ) :
    0 ≤ elemSym xs r := by
  induction xs generalizing r with
  | nil => cases r <;> simp [elemSym]
  | cons x xs ih =>
    cases r with
    | zero => simp [elemSym]
    | succ r =>
      simp only [elemSym]
      refine add_nonneg (ih (fun z hz => hx z (by simp [hz])) (r+1)) ?_
      exact mul_nonneg (hx x (by simp)) (ih (fun z hz => hx z (by simp [hz])) r)

/-- Positivity alone suffices: no cube bound or approximation on the weights. -/
theorem factorial_mul_elemSym_le_sum_pow (xs : List ℝ)
    (hx : ∀ x ∈ xs, 0 ≤ x) (r : ℕ) :
    (r.factorial : ℝ) * elemSym xs r ≤ xs.sum ^ r := by
  induction xs generalizing r with
  | nil => cases r <;> simp [elemSym]
  | cons x xs ih =>
    cases r with
    | zero => simp [elemSym]
    | succ r =>
      have tx : 0 ≤ x := hx x (by simp)
      have ht : ∀ z ∈ xs, 0 ≤ z := fun z hz => hx z (by simp [hz])
      have hs : 0 ≤ xs.sum := List.sum_nonneg ht
      have ha := ih ht (r+1)
      have hb := mul_le_mul_of_nonneg_left (ih ht r)
        (show 0 ≤ (r+1 : ℕ)*x by positivity)
      simp only [List.sum_cons, elemSym]
      calc
        ((r+1).factorial : ℝ)*(elemSym xs (r+1)+ x*elemSym xs r) =
            ((r+1).factorial : ℝ)*elemSym xs (r+1) +
              ((r+1 : ℕ)*x)*((r.factorial : ℝ)*elemSym xs r) := by
          simp only [Nat.factorial_succ, Nat.cast_mul]
          ring
        _ ≤ xs.sum^(r+1)+(r+1 : ℕ)*x*xs.sum^r := by exact add_le_add ha hb
        _ ≤ (x+xs.sum)^(r+1) := by simpa [add_comm x xs.sum] using power_tangent xs.sum x hs tx r

#print axioms Erdos708.H6RationalAnalytic.factorial_mul_elemSym_le_sum_pow

/-- Literal weighted divisibility test at a physical positive prefix site. -/
def hitWeights (ps : List (ℕ × ℝ)) (m : ℕ) : List ℝ :=
  ps.map (fun a => if a.1 ∣ m then a.2 else 0)

/-- Weighted reciprocal mass, with one entry for each actual outside divisor. -/
def normalizedWeights (ps : List (ℕ × ℝ)) : List ℝ :=
  ps.map (fun a => a.2 / (a.1 : ℝ))

/-- Source factorial moment on actual multiples of a carrier in [1,M]. -/
def prefixMoment (ps : List (ℕ × ℝ)) (M d r : ℕ) : ℝ :=
  ∑ m ∈ (Ioc 0 M).filter (fun m => d ∣ m), elemSym (hitWeights ps m) r

private theorem elemSym_zero_prefix (xs : List ℝ) : elemSym xs 0 = 1 := by
  cases xs <;> rfl

private theorem actual_multiples_le (M d : ℕ) (hd : 0 < d) :
    (((Ioc 0 M).filter (fun m => d ∣ m)).card : ℝ) ≤ (M : ℝ)/(d : ℝ) := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ))).2
  exact_mod_cast Nat.div_mul_le_self M d

private theorem prefixMoment_cons (p : ℕ) (w : ℝ) (ps : List (ℕ × ℝ)) (M d r : ℕ)
    (hdp : d.Coprime p) :
    prefixMoment ((p,w)::ps) M d (r+1) =
      prefixMoment ps M d (r+1) + w * prefixMoment ps M (d*p) r := by
  unfold prefixMoment
  simp only [hitWeights, List.map_cons, elemSym, sum_add_distrib, mul_sum]
  congr 1
  have hfilter :
      (((Ioc 0 M).filter (fun m => d ∣ m)).filter (fun m => p ∣ m)) =
        (Ioc 0 M).filter (fun m => d*p ∣ m) := by
    ext m
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hm, hd⟩, hp⟩
      exact ⟨hm, hdp.mul_dvd_of_dvd_of_dvd hd hp⟩
    · rintro ⟨hm, hdp⟩
      refine ⟨⟨hm, dvd_trans (dvd_mul_right d p) hdp⟩, dvd_trans ?_ hdp⟩
      rw [mul_comm]
      exact dvd_mul_right p d
  rw [← hfilter]
  simp only [sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hp : p ∣ m <;> by_cases hd : d ∣ m <;> simp [hp,hd]

/-- Exact normalised moment for literal positive integers. The unpaid divisors
need not be primes: positive pairwise coprime prime powers are permitted. -/
theorem prefixMoment_le_normalized (ps : List (ℕ × ℝ)) (M d r : ℕ)
    (hd : 0 < d) (hp : ∀ a ∈ ps, 0 < a.1) (hw : ∀ a ∈ ps, 0 ≤ a.2)
    (hpair : ps.Pairwise (fun a b => a.1.Coprime b.1))
    (hcarrier : ∀ a ∈ ps, d.Coprime a.1) :
    prefixMoment ps M d r ≤ (M : ℝ)/(d : ℝ) * elemSym (normalizedWeights ps) r := by
  induction ps generalizing d r with
  | nil =>
    cases r with
    | zero =>
      simpa [prefixMoment, elemSym_zero_prefix] using actual_multiples_le M d hd
    | succ r => simp [prefixMoment, hitWeights, normalizedWeights, elemSym]
  | cons a ps ih =>
    rcases a with ⟨p,w⟩
    cases r with
    | zero =>
      simpa [prefixMoment, elemSym_zero_prefix] using actual_multiples_le M d hd
    | succ r =>
      have hp0 : 0 < p := hp (p,w) (by simp)
      have hw0 : 0 ≤ w := hw (p,w) (by simp)
      have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
      have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have htail := List.pairwise_cons.1 hpair
      have hpm : ∀ t ∈ ps, 0 < t.1 := fun t ht => hp t (by simp [ht])
      have hwm : ∀ t ∈ ps, 0 ≤ t.2 := fun t ht => hw t (by simp [ht])
      have hdm : ∀ t ∈ ps, d.Coprime t.1 := fun t ht => hcarrier t (by simp [ht])
      have hcm : ∀ t ∈ ps, (d*p).Coprime t.1 := fun t ht =>
        (hdm t ht).mul_left (htail.1 t ht)
      rw [prefixMoment_cons p w ps M d r (hcarrier (p,w) (by simp))]
      have hB := mul_le_mul_of_nonneg_left
        (ih (d*p) r (Nat.mul_pos hd hp0) hpm hwm htail.2 hcm) hw0
      refine (add_le_add (ih d (r+1) hd hpm hwm htail.2 hdm) hB).trans_eq ?_
      simp only [normalizedWeights, List.map_cons, elemSym, Nat.cast_mul]
      field_simp

/-- All-order factorial moment, with a conditional prefactor M/d and no
floating-point tests, asymptotics, or statistical independence. -/
theorem factorial_mul_prefixMoment_le (ps : List (ℕ × ℝ)) (M d r : ℕ)
    (hd : 0 < d) (hp : ∀ a ∈ ps, 0 < a.1) (hw : ∀ a ∈ ps, 0 ≤ a.2)
    (hpair : ps.Pairwise (fun a b => a.1.Coprime b.1))
    (hcarrier : ∀ a ∈ ps, d.Coprime a.1) :
    (r.factorial : ℝ) * prefixMoment ps M d r ≤
      (M : ℝ)/(d : ℝ) * (normalizedWeights ps).sum ^ r := by
  have hnon : ∀ x ∈ normalizedWeights ps, 0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := List.mem_map.1 hx
    rw [← hax]
    exact div_nonneg (hw a ha) (by positivity)
  have hmd : 0 ≤ (M : ℝ)/(d : ℝ) := by positivity
  calc
    (r.factorial : ℝ) * prefixMoment ps M d r ≤
      (r.factorial : ℝ) * ((M : ℝ)/(d : ℝ)*elemSym (normalizedWeights ps) r) :=
        mul_le_mul_of_nonneg_left (prefixMoment_le_normalized ps M d r hd hp hw hpair hcarrier)
          (by positivity)
    _ = (M : ℝ)/(d : ℝ)*((r.factorial : ℝ)*elemSym (normalizedWeights ps) r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_mul_elemSym_le_sum_pow _ hnon _) hmd

#print axioms Erdos708.H6RationalAnalytic.prefixMoment_le_normalized
#print axioms Erdos708.H6RationalAnalytic.factorial_mul_prefixMoment_le

/-- Effective hit weights of a list of distinct prime bases, adding all
nested powers of each base before taking a symmetric moment. -/
def groupedHits (ps : List ℕ) (depth : ℕ) (w : ℕ → ℕ → ℝ) (m : ℕ) : List ℝ :=
  ps.map (fun p => ∑ j ∈ range depth, if p^(j+1) ∣ m then w p j else 0)

def groupedMasses (ps : List ℕ) (depth : ℕ) (w : ℕ → ℕ → ℝ) : List ℝ :=
  ps.map (fun p => ∑ j ∈ range depth, w p j / (p:ℝ)^(j+1))

def groupedMoment (ps : List ℕ) (depth : ℕ) (w : ℕ → ℕ → ℝ) (M d r : ℕ) : ℝ :=
  ∑ m ∈ (Ioc 0 M).filter (fun x => d ∣ x), elemSym (groupedHits ps depth w m) r

private theorem weighted_prefix_column (M d q : ℕ) (w : ℝ) (f : ℕ → ℝ)
    (hdq : d.Coprime q) :
    (∑ m ∈ (Ioc 0 M).filter (fun m => d ∣ m), (if q ∣ m then w else 0) * f m) =
       w * ∑ m ∈ (Ioc 0 M).filter (fun m => d*q ∣ m), f m := by
  have hf :
      (((Ioc 0 M).filter (fun m => d ∣ m)).filter (fun m => q ∣ m)) =
        (Ioc 0 M).filter (fun m => d*q ∣ m) := by
    ext m
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hm, hd⟩, hq⟩
      exact ⟨hm, hdq.mul_dvd_of_dvd_of_dvd hd hq⟩
    · rintro ⟨hm, hdq⟩
      refine ⟨⟨hm, dvd_trans (dvd_mul_right d q) hdq⟩, dvd_trans ?_ hdq⟩
      rw [mul_comm]
      exact dvd_mul_right q d
  rw [← hf, mul_sum]
  simp only [sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hq : q ∣ m <;> by_cases hd : d ∣ m <;> simp [hq,hd]

private theorem groupedMoment_cons (p : ℕ) (ps : List ℕ) (depth : ℕ)
    (w : ℕ → ℕ → ℝ) (M d r : ℕ) (hdp : d.Coprime p) :
    groupedMoment (p::ps) depth w M d (r+1) =
      groupedMoment ps depth w M d (r+1) +
        ∑ j ∈ range depth, w p j * groupedMoment ps depth w M (d*p^(j+1)) r := by
  unfold groupedMoment
  simp only [groupedHits, List.map_cons, elemSym, sum_add_distrib, sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact weighted_prefix_column M d (p^(j+1)) (w p j) _ (hdp.pow_right _)

/-- Nested increments may overlap within their own prime base. The
moment never multiplies two layers of the same base, unlike an expanded
list of individual divisibility prices. -/
theorem groupedMoment_le_normalized (ps : List ℕ) (depth : ℕ)
    (w : ℕ → ℕ → ℝ) (M d r : ℕ) (hd : 0 < d)
    (hp : ∀ p ∈ ps, 0 < p) (hw : ∀ p ∈ ps, ∀ j ∈ range depth, 0 ≤ w p j)
    (hpair : ps.Pairwise Nat.Coprime)
    (hcarrier : ∀ p ∈ ps, d.Coprime p) :
    groupedMoment ps depth w M d r ≤ (M : ℝ)/(d : ℝ) * elemSym (groupedMasses ps depth w) r := by
  induction ps generalizing d r with
  | nil =>
    cases r with
    | zero =>
      simpa [groupedMoment, elemSym_zero_prefix] using actual_multiples_le M d hd
    | succ r => simp [groupedMoment, groupedHits, groupedMasses, elemSym]
  | cons p ps ih =>
    cases r with
    | zero =>
      simpa [groupedMoment, elemSym_zero_prefix] using actual_multiples_le M d hd
    | succ r =>
      have hp0 : 0 < p := hp p (by simp)
      have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
      have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have htail := List.pairwise_cons.1 hpair
      have hpm : ∀ t ∈ ps, 0 < t := fun t ht => hp t (by simp [ht])
      have hwm : ∀ t ∈ ps, ∀ j ∈ range depth, 0 ≤ w t j := fun t ht => hw t (by simp [ht])
      have hdm : ∀ t ∈ ps, d.Coprime t := fun t ht => hcarrier t (by simp [ht])
      have hcm (j : ℕ) : ∀ t ∈ ps, (d*p^(j+1)).Coprime t := fun t ht =>
        (hdm t ht).mul_left ((htail.1 t ht).pow_left _)
      rw [groupedMoment_cons p ps depth w M d r (hcarrier p (by simp))]
      have hB : (∑ j ∈ range depth, w p j * groupedMoment ps depth w M (d*p^(j+1)) r) ≤
          ∑ j ∈ range depth, w p j *
            ((M:ℝ)/((d*p^(j+1):ℕ):ℝ)*elemSym (groupedMasses ps depth w) r) := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left
          (ih _ r (mul_pos hd (pow_pos hp0 _)) hpm hwm htail.2 (hcm j))
          (hw p (by simp) j hj)
      refine (add_le_add (ih d (r+1) hd hpm hwm htail.2 hdm) hB).trans_eq ?_
      simp only [groupedMasses, List.map_cons, elemSym, mul_add]
      congr 1
      rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [Nat.cast_mul,Nat.cast_pow]
      field_simp

theorem factorial_mul_groupedMoment_le (ps : List ℕ) (depth : ℕ)
    (w : ℕ → ℕ → ℝ) (M d r : ℕ) (hd : 0 < d)
    (hp : ∀ p ∈ ps, 0 < p) (hw : ∀ p ∈ ps, ∀ j ∈ range depth, 0 ≤ w p j)
    (hpair : ps.Pairwise Nat.Coprime)
    (hcarrier : ∀ p ∈ ps, d.Coprime p) :
    (r.factorial : ℝ) * groupedMoment ps depth w M d r ≤
        (M:ℝ)/(d:ℝ)*(groupedMasses ps depth w).sum ^ r := by
  have hnon : ∀ x ∈ groupedMasses ps depth w, 0 ≤ x := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hx
    rw [← hpx]
    exact sum_nonneg (fun j hj => div_nonneg (hw p hp j hj) (by positivity))
  have hmd : 0 ≤ (M : ℝ)/(d : ℝ) := by positivity
  calc
    (r.factorial : ℝ) * groupedMoment ps depth w M d r ≤
        (r.factorial : ℝ) * ((M : ℝ)/(d : ℝ)*elemSym (groupedMasses ps depth w) r) :=
      mul_le_mul_of_nonneg_left (groupedMoment_le_normalized ps depth w M d r hd hp hw hpair hcarrier)
        (by positivity)
    _ = (M : ℝ)/(d : ℝ)*((r.factorial : ℝ)*elemSym (groupedMasses ps depth w) r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_mul_elemSym_le_sum_pow _ hnon _) hmd

#print axioms Erdos708.H6RationalAnalytic.groupedMoment_le_normalized
#print axioms Erdos708.H6RationalAnalytic.factorial_mul_groupedMoment_le

end

end Erdos708.H6RationalAnalytic
