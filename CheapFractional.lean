module

public import DeficitMin
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section


/-! Verified compact minimum-deficit argument. Proves the cheap fractional
feasibility implication from a priced host guarantee; use the banked
Erdos708.CappedFractional source for actual rounding and restoration. -/

open scoped BigOperators
open Finset

namespace Erdos708.H6

variable {R X : Type*} [Fintype R] [Fintype X]

def rowMass (V : R → X → ℝ) (w : X → ℝ) (p : R) : ℝ :=
  ∑ x, V p x * w x

def price (z d : R → ℝ) : ℝ := ∑ p, z p * d p

def hostBox (k : ℝ) : Set (X → ℝ) :=
  {w | (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (∑ x, w x) ≤ k}

lemma hostBox_compact (k : ℝ) : IsCompact (hostBox (X:=X) k) := by
  have he : hostBox (X:=X) k =
      Set.Icc (0 : X → ℝ) 1 ∩ {w : X → ℝ | (∑ x, w x) ≤ k} := by
    ext w
    change ((∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ _) ↔
      ((0 ≤ w ∧ w ≤ 1) ∧ _)
    constructor
    · rintro ⟨h,z⟩
      exact ⟨⟨fun x => (h x).1,fun x => (h x).2⟩,z⟩
    · rintro ⟨⟨h0,h1⟩,z⟩
      exact ⟨fun x => ⟨h0 x,h1 x⟩,z⟩
  rw [he]
  have hSum : Continuous (fun w : X → ℝ => ∑ x, w x) :=
    continuous_finsetSum _ fun x _ => continuous_apply x
  exact isCompact_Icc.inter_right (isClosed_le hSum continuous_const)

lemma hostBox_step (k : ℝ) {r y : X → ℝ} (hr : r ∈ hostBox k)
    (hy : y ∈ hostBox k) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun x => (1-t)*r x+t*y x) ∈ hostBox k := by
  have htc : 0 ≤ 1-t := sub_nonneg.mpr ht1
  refine ⟨fun x => ⟨?_,?_⟩,?_⟩
  · exact add_nonneg (mul_nonneg htc (hr.1 x).1) (mul_nonneg ht (hy.1 x).1)
  · calc
      (1-t)*r x+t*y x ≤ (1-t)*1+t*1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hr.1 x).2 htc)
          (mul_le_mul_of_nonneg_left (hy.1 x).2 ht)
      _ = 1 := by ring
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      (1-t)*(∑ x, r x)+t*(∑ x, y x) ≤ (1-t)*k+t*k :=
        add_le_add (mul_le_mul_of_nonneg_left hr.2 htc)
          (mul_le_mul_of_nonneg_left hy.2 ht)
      _ = k := by ring

lemma rowMass_step (V : R → X → ℝ) (r y : X → ℝ) (t : ℝ) (p : R) :
    rowMass V (fun x => (1-t)*r x+t*y x) p =
      (1-t)*rowMass V r p+t*rowMass V y p := by
  unfold rowMass
  calc
    (∑ x, V p x * ((1-t)*r x+t*y x)) =
        ∑ x, ((1-t)*(V p x*r x)+t*(V p x*y x)) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]

/-- Price-to-feasibility. The actual H6 input supplies hprice by a
threshold top-k set of literal sites, not by a generic duality axiom.
The bound k and all row coordinates are unchanged. -/
theorem exists_capped_fractional_of_prices
    (V : R → X → ℝ) (D : R → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hprice : ∀ z : R → ℝ, (∀ p, 0 ≤ z p) →
      ∃ y ∈ hostBox (X:=X) k, price z D ≤ price z (rowMass V y)) :
    ∃ r ∈ hostBox (X:=X) k, ∀ p, D p ≤ rowMass V r p := by
  classical
  let G (r : X → ℝ) := deficitSq (Finset.univ : Finset R) (fun p => D p-rowMass V r p)
  have hG : Continuous G := by
    have hv (p : R) : Continuous (fun r : X → ℝ => rowMass V r p) :=
      continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x)
    unfold G deficitSq posPart
    refine continuous_finsetSum _ (fun p _ => ?_)
    exact ((continuous_const.sub (hv p)).max continuous_const).pow 2
  have hne : (hostBox (X:=X) k).Nonempty := by
    refine ⟨0,fun x => ⟨by simp,by simp⟩,?_⟩
    simpa using hk
  obtain ⟨r,hr,hmin⟩ := (hostBox_compact (X:=X) k).exists_isMinOn hne hG.continuousOn
  refine ⟨r,hr,fun p => ?_⟩
  by_contra hbad
  have hp : rowMass V r p < D p := lt_of_not_ge hbad
  let u (q : R) := D q-rowMass V r q
  let z (q : R) := posPart (u q)
  have hz (q : R) : 0 ≤ z q := le_max_right _ _
  have hzp : 0 < z p := lt_of_lt_of_le (sub_pos.mpr hp) (le_max_left _ _)
  obtain ⟨y,hy,hpay⟩ := hprice z hz
  let b (q : R) := rowMass V y q-rowMass V r q
  have hgap : price z D-price z (rowMass V r) = ∑ q, (z q)^2 := by
    unfold price
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    have he : z q*D q-z q*rowMass V r q = z q*u q := by dsimp [u]; ring
    rw [he]
    by_cases h : 0 ≤ u q
    · simp [z,posPart,max_eq_left h,pow_two]
    · simp [z,posPart,max_eq_right (le_of_not_ge h)]
  have hpositive : 0 < price z D-price z (rowMass V r) := by
    rw [hgap]
    exact lt_of_lt_of_le (pow_pos hzp 2)
      (Finset.single_le_sum (fun q _ => sq_nonneg (z q)) (Finset.mem_univ p))
  have hDirection : deficitDot Finset.univ u b =
      price z (rowMass V y)-price z (rowMass V r) := by
    unfold deficitDot price
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    change z q*(rowMass V y q-rowMass V r q) = _
    ring
  have hDot : 0 < deficitDot Finset.univ u b := by
    rw [hDirection]
    linarith
  obtain ⟨t,ht,ht1,hdown⟩ := exists_deficitSq_decrease Finset.univ u b hDot
  let w (x : X) := (1-t)*r x+t*y x
  have hw : w ∈ hostBox k := hostBox_step k hr hy t ht.le ht1
  have hres : (fun q => D q-rowMass V w q) = fun q => u q-t*b q := by
    funext q
    change D q-rowMass V (fun x => (1-t)*r x+t*y x) q = _
    rw [rowMass_step]
    dsimp [u,b]
    ring
  have hdown' : G w < G r := by
    unfold G
    rw [hres]
    exact hdown
  exact (not_lt_of_ge (hmin hw)) hdown'

end Erdos708.H6

#print axioms Erdos708.H6.exists_capped_fractional_of_prices
