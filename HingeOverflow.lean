module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section


/-!
Scoped replay on source-built Lean v4.35.0-rc2 and exact local Mathlib.
The declared hypothesis is the actual signed, nested, per-prime capped H6,
not H₂, not g(6), and not a six-row finite model.

This file proves the capped-to-additive bridge at arbitrary finite depth and
its specialization to actual prime exponents in the two finite intervals.
It does not prove its analytic NestedHingeSix hypothesis or the existence
of a bounded-cardinality product cover.
-/

open scoped BigOperators
open Finset

namespace Erdos708.H6

def sourcePrefix (M : ℕ) : Finset ℤ := Finset.Ioc (0 : ℤ) (M : ℤ)

def window (L : ℤ) (M : ℕ) : Finset ℤ := Finset.Ioc L (L + (M : ℤ))

def active (p j : ℕ) (x : ℤ) : Prop := (p : ℤ) ^ (j + 1) ∣ x

instance (p j : ℕ) (x : ℤ) : Decidable (active p j x) := by
  unfold active
  infer_instance

lemma active_downward {p i j : ℕ} {x : ℤ} (hij : i ≤ j)
    (hj : active p j x) : active p i x := by
  unfold active at *
  have hpow : (p : ℤ) ^ (j + 1) = (p : ℤ) ^ (i + 1) * (p : ℤ) ^ (j-i) := by
    rw [← pow_add]
    congr 1
    omega
  exact dvd_trans ⟨(p : ℤ) ^ (j-i), hpow⟩ hj

def depthCount (p d : ℕ) (x : ℤ) : ℕ :=
  ((Finset.range d).filter (fun j => active p j x)).card

private lemma range_filter_eq_initial (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ {i j}, i ≤ j → P j → P i) (d : ℕ) :
    (Finset.range d).filter P =
      Finset.range ((Finset.range d).filter P).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hd : P d
    · have h : (Finset.range (d+1)).filter P = Finset.range (d+1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨And.left, fun hj => ⟨hj, hP (by omega) hd⟩⟩
      rw [h, Finset.card_range]
    · have h : (Finset.range (d+1)).filter P = (Finset.range d).filter P := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj, hp⟩
          have hn : j ≠ d := fun e => hd (e ▸ hp)
          exact ⟨by omega, hp⟩
        · rintro ⟨hj,hp⟩
          exact ⟨by omega,hp⟩
      simpa only [Nat.succ_eq_add_one, h] using ih

private lemma sum_range_sub (f : ℕ → ℝ) (d : ℕ) :
    (∑ j ∈ Finset.range d, (f (j+1) - f j)) = f d - f 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma eval_telescope (p d : ℕ) (x : ℤ) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ j ∈ Finset.range d, if active p j x then f (j+1) - f j else 0) =
      f (depthCount p d x) := by
  rw [← Finset.sum_filter]
  have h := range_filter_eq_initial (fun j => active p j x)
    (fun {_ _} hij hj => active_downward hij hj) d
  rw [h, sum_range_sub, hf, sub_zero] <;> rfl

structure PrimeTable where
  bases : Finset ℕ
  bases_prime : ∀ p ∈ bases, p.Prime
  depth : ℕ
  inc : ℕ → ℕ → ℝ

def PrimeTable.Nonneg (a : PrimeTable) : Prop :=
  ∀ p ∈ a.bases, ∀ e ∈ Finset.range a.depth, 0 ≤ a.inc p e

def PrimeTable.Capped (a : PrimeTable) : Prop :=
  ∀ p ∈ a.bases, (∑ e ∈ Finset.range a.depth, a.inc p e) ≤ 1

def PrimeTable.eval (a : PrimeTable) (x : ℤ) : ℝ :=
  ∑ p ∈ a.bases, ∑ j ∈ Finset.range a.depth,
    if active p j x then a.inc p j else 0

def Hinge (s t : Finset ℤ) (W : ℤ → ℝ) (c : ℝ) : Prop :=
  (∑ x ∈ s, max (W x - c) 0) ≤ ∑ x ∈ t, max (W x - 1) 0

def NestedHingeSix : Prop :=
  ∀ (a : PrimeTable), a.Nonneg → a.Capped →
    ∀ (M : ℕ), 0 < M → ∀ (L : ℤ), Hinge (sourcePrefix M) (window L M) a.eval 6

lemma upper_hinge_add (s e c : ℝ) (he : 0 ≤ e) :
    max (s + e - c) 0 ≤ max (s-c) 0 + e := by
  apply max_le
  · have h := le_max_left (s-c) (0 : ℝ)
    linarith
  · exact add_nonneg (le_max_right _ _) he

lemma unit_hinge_add (s e : ℝ) (he : 0 ≤ e) (h : e = 0 ∨ 1 ≤ s) :
    max (s+e-1) 0 = max (s-1) 0 + e := by
  rcases h with rfl | hs
  · simp
  · rw [max_eq_left (by linarith : 0 ≤ s+e-1),
        max_eq_left (by linarith : 0 ≤ s-1)]
    ring

lemma hinge_of_overflow (s t : Finset ℤ) (C E W : ℤ → ℝ) (c : ℝ)
    (hC : Hinge s t C c)
    (hE : (∑ x ∈ s, E x) ≤ ∑ x ∈ t, E x)
    (hn : ∀ x, 0 ≤ E x)
    (hW : ∀ x, W x = C x + E x)
    (hsat : ∀ x, E x = 0 ∨ 1 ≤ C x) : Hinge s t W c := by
  unfold Hinge at hC ⊢
  calc
    (∑ x ∈ s, max (W x-c) 0) ≤ ∑ x ∈ s, (max (C x-c) 0 + E x) := by
      apply Finset.sum_le_sum
      intro x _
      rw [hW]
      exact upper_hinge_add (C x) (E x) c (hn x)
    _ = (∑ x ∈ s, max (C x-c) 0) + ∑ x ∈ s, E x := by
      rw [Finset.sum_add_distrib]
    _ ≤ (∑ x ∈ t, max (C x-1) 0) + ∑ x ∈ t, E x := add_le_add hC hE
    _ = ∑ x ∈ t, max (W x-1) 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [hW,unit_hinge_add (C x) (E x) (hn x) (hsat x)]


private theorem coreFloorDominance (L M q : ℤ) (hq : 0 < q) :
    M/q ≤ (L+M)/q-L/q := by
  have hL := Int.ediv_mul_le L (Int.ne_of_gt hq)
  have hM := Int.ediv_mul_le M (Int.ne_of_gt hq)
  have hs : (L/q+M/q)*q ≤ L+M := by
    rw [Int.add_mul]
    exact Int.add_le_add hL hM
  have h : L/q+M/q ≤ (L+M)/q := (Int.le_ediv_iff_mul_le hq).2 hs
  omega

lemma signed_multiples_prefix_le (q M : ℕ) (hq : 0 < q) (L : ℤ) :
    ((sourcePrefix M).filter (fun x => (q : ℤ) ∣ x)).card ≤
      ((window L M).filter (fun x => (q : ℤ) ∣ x)).card := by
  have hpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have f (x : ℤ) : ⌊(x : ℚ)/((q : ℤ) : ℚ)⌋ = x/(q : ℤ) := by
    simpa only [Int.cast_natCast] using Rat.floor_intCast_div_natCast x q
  have hs := Int.Ioc_filter_dvd_card (0 : ℤ) (M : ℤ) hpos
  have ht := Int.Ioc_filter_dvd_card L (L+(M : ℤ)) hpos
  rw [f (M:ℤ),f (0:ℤ),Int.zero_ediv,sub_zero] at hs
  rw [f (L+(M:ℤ)),f L] at ht
  have hcmp : (((sourcePrefix M).filter (fun x => (q : ℤ) ∣ x)).card : ℤ) ≤
      (((window L M).filter (fun x => (q : ℤ) ∣ x)).card : ℤ) := by
    rw [sourcePrefix,window,hs,ht]
    exact max_le_max (coreFloorDominance L M q hpos) le_rfl
  exact_mod_cast hcmp

lemma active_card_prefix_le (p d M : ℕ) (hp : p.Prime) (L : ℤ) :
    ((sourcePrefix M).filter (fun x => active p d x)).card ≤
      ((window L M).filter (fun x => active p d x)).card := by
  have hq : 0 < p ^ (d+1) := pow_pos hp.pos _
  simpa [active,Nat.cast_pow] using signed_multiples_prefix_le (p^(d+1)) M hq L

lemma atom_sum_prefix_le_window (a : PrimeTable) (ha : a.Nonneg) (M : ℕ) (L : ℤ) :
    (∑ x ∈ sourcePrefix M, a.eval x) ≤ ∑ x ∈ window L M, a.eval x := by
  have swap (J : Finset ℤ) :
      (∑ x ∈ J, a.eval x) =
        ∑ p ∈ a.bases, ∑ j ∈ Finset.range a.depth, ∑ x ∈ J,
          if active p j x then a.inc p j else 0 := by
    unfold PrimeTable.eval
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
  rw [swap, swap]
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast active_card_prefix_le p j M (a.bases_prime p hp) L) (ha p hp j hj)

def capPart (z : ℝ) (j : ℕ) : ℝ := min ((j : ℝ)*z) 1

def excessPart (z : ℝ) (j : ℕ) : ℝ := max ((j : ℝ)*z-1) 0

def capTable (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (D : ℕ) (z : ℕ → ℝ) :
    PrimeTable :=
  ⟨P,hp,D,fun p j => capPart (z p) (j+1) - capPart (z p) j⟩

def excessTable (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (D : ℕ) (z : ℕ → ℝ) :
    PrimeTable :=
  ⟨P,hp,D,fun p j => excessPart (z p) (j+1) - excessPart (z p) j⟩

def finiteAdd (P : Finset ℕ) (D : ℕ) (z : ℕ → ℝ) (x : ℤ) : ℝ :=
  ∑ p ∈ P, ((depthCount p D x : ℕ) : ℝ)*z p

private lemma up {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
    ((j : ℝ)*z) ≤ (((j+1 : ℕ) : ℝ)*z) := by
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hz

lemma capTable_nonneg (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (D : ℕ)
    (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) : (capTable P hp D z).Nonneg := by
  intro p h j _
  exact sub_nonneg.mpr (min_le_min (up (hz p h) j) le_rfl)

lemma excessTable_nonneg (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (D : ℕ)
    (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) : (excessTable P hp D z).Nonneg := by
  intro p h j _
  exact sub_nonneg.mpr (max_le_max (sub_le_sub_right (up (hz p h) j) 1) le_rfl)

lemma capTable_capped (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (D : ℕ)
    (z : ℕ → ℝ) : (capTable P hp D z).Capped := by
  intro p _
  change (∑ j ∈ Finset.range D, (capPart (z p) (j+1) - capPart (z p) j)) ≤ 1
  rw [sum_range_sub]
  simp only [capPart, Nat.cast_zero, zero_mul, min_eq_left zero_le_one, sub_zero]
  exact min_le_right _ _

lemma capTable_eval (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (D : ℕ)
    (z : ℕ → ℝ) (x : ℤ) :
    (capTable P hp D z).eval x = ∑ p ∈ P, capPart (z p) (depthCount p D x) := by
  apply Finset.sum_congr rfl
  intro p _
  exact eval_telescope p D x (capPart (z p)) (by simp [capPart])

lemma excessTable_eval (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (D : ℕ)
    (z : ℕ → ℝ) (x : ℤ) :
    (excessTable P hp D z).eval x = ∑ p ∈ P, excessPart (z p) (depthCount p D x) := by
  apply Finset.sum_congr rfl
  intro p _
  exact eval_telescope p D x (excessPart (z p)) (by simp [excessPart])

private lemma part_add (z : ℝ) (j : ℕ) : (j : ℝ)*z = capPart z j + excessPart z j := by
  unfold capPart excessPart
  by_cases h : (j : ℝ)*z ≤ 1
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  · have h' : 1 ≤ (j : ℝ)*z := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h',max_eq_left (sub_nonneg.mpr h')]
    ring

theorem finite_additive_hinge_six_of_nested (hh : NestedHingeSix)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (D : ℕ)
    (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (M : ℕ) (hM : 0 < M) (L : ℤ) :
    Hinge (sourcePrefix M) (window L M) (finiteAdd P D z) 6 := by
  apply hinge_of_overflow (C := (capTable P hp D z).eval)
    (E := (excessTable P hp D z).eval)
  · exact hh _ (capTable_nonneg P hp D z hz) (capTable_capped P hp D z) M hM L
  · exact atom_sum_prefix_le_window _ (excessTable_nonneg P hp D z hz) M L
  · intro x
    rw [excessTable_eval]
    exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  · intro x
    rw [capTable_eval,excessTable_eval,← Finset.sum_add_distrib]
    unfold finiteAdd
    exact Finset.sum_congr rfl fun p _ => part_add (z p) (depthCount p D x)
  · intro x
    rw [capTable_eval,excessTable_eval]
    by_cases h : 1 ≤ ∑ p ∈ P, capPart (z p) (depthCount p D x)
    · exact Or.inr h
    · apply Or.inl
      apply Finset.sum_eq_zero
      intro p hp'
      have hs : capPart (z p) (depthCount p D x) ≤
          ∑ q ∈ P, capPart (z q) (depthCount q D x) :=
        Finset.single_le_sum (f := fun q => capPart (z q) (depthCount q D x))
          (fun q hq => le_min (mul_nonneg (Nat.cast_nonneg _) (hz q hq)) zero_le_one) hp'
      have hw : (((depthCount p D x : ℕ) : ℝ)*z p) ≤ 1 := by
        by_contra hn
        have hw' : 1 ≤ (((depthCount p D x : ℕ) : ℝ)*z p) :=
          le_of_lt (lt_of_not_ge hn)
        unfold capPart at hs
        rw [min_eq_right hw'] at hs
        exact h hs
      exact max_eq_right (sub_nonpos.mpr hw)


/-- Convert the signed integer layer to the exact prime exponent of its
absolute value. The zero case is intentionally kept out of this adapter. -/
lemma active_iff_lt_factorization {p j : ℕ} {x : ℤ} (hp : p.Prime)
    (hx : x ≠ 0) : active p j x ↔ j < x.natAbs.factorization p := by
  have hnat : x.natAbs ≠ 0 := by simpa using hx
  have he : (p : ℤ) ^ (j+1) ∣ x ↔ p ^ (j+1) ∣ x.natAbs := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using
      (Int.natAbs_dvd_natAbs (a := (p : ℤ) ^ (j+1)) (b := x)).symm
  rw [active, he, hp.pow_dvd_iff_le_factorization hnat]
  omega

lemma depthCount_eq_factorization {p D : ℕ} {x : ℤ} (hp : p.Prime)
    (hx : x ≠ 0) (hD : x.natAbs.factorization p ≤ D) :
    depthCount p D x = x.natAbs.factorization p := by
  unfold depthCount
  have he : (Finset.range D).filter (fun j => active p j x) =
      Finset.range (x.natAbs.factorization p) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, active_iff_lt_factorization hp hx]
    omega
  rw [he, Finset.card_range]

/-- The capped H6 implication applied to true finite signed valuations,
using a single simultaneous depth, rather than to a truncation. Windows
including zero have an immediate genuine singleton product cover. -/
theorem realValuation_hinge_six_of_nested (hh : NestedHingeSix)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) (M : ℕ) (hM : 0 < M) (L : ℤ)
    (hno0 : 0 ∉ window L M) :
    Hinge (sourcePrefix M) (window L M) (fun x =>
      ∑ p ∈ P, (x.natAbs.factorization p : ℝ) * z p) 6 := by
  let J := sourcePrefix M ∪ window L M
  let D := ∑ x ∈ J, ∑ p ∈ P, x.natAbs.factorization p
  have hD (x : ℤ) (hx : x ∈ J) (p : ℕ) (hP : p ∈ P) :
      x.natAbs.factorization p ≤ D := by
    have h₁ : x.natAbs.factorization p ≤ ∑ q ∈ P, x.natAbs.factorization q :=
      Finset.single_le_sum (f := fun q => x.natAbs.factorization q) (fun _ _ => Nat.zero_le _) hP
    have h₂ : (∑ q ∈ P, x.natAbs.factorization q) ≤ D :=
      Finset.single_le_sum (f := fun y => ∑ q ∈ P, y.natAbs.factorization q)
        (fun _ _ => Nat.zero_le _) hx
    exact le_trans h₁ h₂
  have hval (x : ℤ) (hx : x ∈ J) (h0 : x ≠ 0) :
      finiteAdd P D z x = ∑ p ∈ P, (x.natAbs.factorization p : ℝ) * z p := by
    unfold finiteAdd
    apply Finset.sum_congr rfl
    intro p hP
    rw [depthCount_eq_factorization (hp p hP) h0 (hD x hx p hP)]
  have h := finite_additive_hinge_six_of_nested hh P hp D z hz M hM L
  unfold Hinge at h ⊢
  have hP : (∑ x ∈ sourcePrefix M, max (finiteAdd P D z x - 6) 0) =
      ∑ x ∈ sourcePrefix M, max ((∑ p ∈ P, (x.natAbs.factorization p : ℝ) * z p)-6) 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxP : 0 < x := by
      have := Finset.mem_Ioc.mp hx
      exact this.1
    rw [hval x (Finset.mem_union.mpr (Or.inl hx)) (ne_of_gt hxP)]
  have hW : (∑ x ∈ window L M, max (finiteAdd P D z x - 1) 0) =
      ∑ x ∈ window L M, max ((∑ p ∈ P, (x.natAbs.factorization p : ℝ) * z p)-1) 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hn : x ≠ 0 := fun e => hno0 (e ▸ hx)
    rw [hval x (Finset.mem_union.mpr (Or.inr hx)) hn]
  rwa [hP,hW] at h

end Erdos708.H6

#print axioms Erdos708.H6.signed_multiples_prefix_le
#print axioms Erdos708.H6.finite_additive_hinge_six_of_nested
#print axioms Erdos708.H6.realValuation_hinge_six_of_nested
