module

public import H6PrimorialMinimum
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section


set_option maxRecDepth 5000
namespace Erdos708.H6HeavyTrim

open Erdos708.H6PrimorialMinimum

theorem product_cast (xs : List ℕ) :
    product (fun p => (p:ℝ)) xs = (xs.prod : ℝ) := by
  induction xs with
  | nil => simp [product]
  | cons p ps ih =>
    change (p:ℝ) * product (fun p => (p:ℝ)) ps = ((p*ps.prod : ℕ) : ℝ)
    rw [ih,Nat.cast_mul]

theorem six_prime_min (ps : List ℕ) (hlen : ps.length = 6)
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) : 30030 ≤ ps.prod := by
  have hh := literal_joint_primorial_minimum [] ps (by simpa using hnd)
    (by simpa using hpr) (by rw [hlen]; decide)
  simp only [List.length_nil, hlen, List.take_zero,
    product, List.map_nil, List.prod_nil, mul_one, one_mul] at hh
  have hb : product (fun p => (p:ℝ)) (H6Finite.primes.take 6) =
      (30030 : ℝ) := by
    rw [product_cast]
    norm_num [H6Finite.primes]
  change product (fun p => (p:ℝ)) (H6Finite.primes.take 6) ≤ product (fun p => (p:ℝ)) ps at hh
  rw [hb, product_cast] at hh
  exact_mod_cast hh

theorem coprime_list_product (q : ℕ) (ps : List ℕ)
    (h : ∀ p ∈ ps, q.Coprime p) : q.Coprime ps.prod := by
  induction ps with
  | nil => exact Nat.coprime_one_right _
  | cons p ps ih =>
    exact (h p (by simp)).mul_right (ih (fun t ht => h t (by simp [ht])))

theorem coprime_product_dvd (ps : List ℕ) (k : ℕ)
    (hp : ps.Pairwise Nat.Coprime) (hd : ∀ p ∈ ps, p ∣ k) : ps.prod ∣ k := by
  induction ps with
  | nil => exact one_dvd _
  | cons p ps ih =>
    have hp' := List.pairwise_cons.mp hp
    have hc := coprime_list_product p ps hp'.1
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (by simp))
      (ih hp'.2 (fun q hq => hd q (by simp [hq])))

theorem dedup_primes_pairwise (ps : List ℕ) (hn : ps.Nodup)
    (hr : ∀ p ∈ ps, Nat.Prime p) : ps.Pairwise Nat.Coprime := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hn' := List.nodup_cons.mp hn
    refine List.pairwise_cons.mpr ⟨?_, ih hn'.2 (fun q hq => hr q (by simp [hq]))⟩
    intro q hq
    exact (Nat.coprime_primes (hr p (by simp)) (hr q (by simp [hq]))).2
      (fun h => hn'.1 (h ▸ hq))

/-- An active prime power above M/30030 cannot coexist with six other
    distinct prime bases at a positive source k≤M. This is the exact
    combinatorial obstruction behind trimming for the source six-hinge. -/
theorem no_six_outside_of_large_primepower
    (p e k M : ℕ) (hP : p.Prime) (hk : 0 < k) (hkM : k ≤ M)
    (hBig : M/30030 < p^e) (hact : p^e ∣ k)
    (others : List ℕ) (h6 : others.length = 6) (hn : others.Nodup)
    (hr : ∀ q ∈ others, q.Prime ∧ q ≠ p ∧ q ∣ k) : False := by
  have hg : ∀ q ∈ others, q.Prime := fun q hq => (hr q hq).1
  have hp := coprime_product_dvd others k (dedup_primes_pairwise others hn hg)
    (fun q hq => (hr q hq).2.2)
  have hpco : (p^e).Coprime others.prod := coprime_list_product _ _ (fun q hq =>
    ((Nat.coprime_primes hP (hg q hq)).2 (Ne.symm (hr q hq).2.1)).pow_left e)
  have hboth := hpco.mul_dvd_of_dvd_of_dvd hact hp
  have hcap := (Nat.le_of_dvd hk hboth).trans hkM
  have hmin := six_prime_min others h6 hn hg
  have hcon : p^e * 30030 ≤ M :=
    (Nat.mul_le_mul_left (p^e) hmin).trans hcap
  have ht := (Nat.le_div_iff_mul_le (by decide : (0:ℕ)<30030)).2 hcon
  omega

end Erdos708.H6HeavyTrim

#print axioms Erdos708.H6HeavyTrim.six_prime_min
#print axioms Erdos708.H6HeavyTrim.coprime_product_dvd
#print axioms Erdos708.H6HeavyTrim.no_six_outside_of_large_primepower
