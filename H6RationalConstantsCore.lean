module

public import Init

@[expose] public section


/-! Exact arithmetic used by the rational alternative tail for H6.
All declarations are evaluated by the kernel, not by compiled/native decision. -/

set_option maxHeartbeats 2000000
set_option maxRecDepth 50000

namespace Erdos708.H6RationalConstants

def qpow (x : Rat) (n : Nat) : Rat := x^n

def natFact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*natFact n

def sumQ (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sumQ f n + f n

def smallMass : Rat := 5125/2048

def taylorTerm (n : Nat) : Rat :=
  qpow smallMass n / (natFact n : Rat)

theorem taylor_exact :
    sumQ taylorTerm 11 + taylorTerm 11/(1-smallMass/12) < 49/4 := by
  decide +kernel

theorem source_rate :
    qpow (49/4*(39/5)) 17 < qpow (7/2) 62 := by
  decide +kernel

theorem signed_multiplier :
    1 < (10 : Rat)*(16/17)*(1-1/10000-(1+1/10000)*(1025/1024)/(9/8)) := by
  decide +kernel

theorem small_price : qpow (5/3) 3 < qpow (3/2) 4 := by decide +kernel

def priceConstant : Rat := 10*(17/16)*(49/4)*(5/2)*(5/3)

theorem rounded_small_const : priceConstant*(3/2)*31 < 25218 := by decide +kernel

theorem group_ceiling_and_price :
    qpow (5/3) (9*21) < qpow (213/100) (8*16) ∧
    priceConstant*(213/100)*(8/9) < 1027 ∧
    qpow (5/3) (9*27) < qpow (81/40) (8*22) ∧
    priceConstant*(81/40)*(8/9) < 977 ∧
    qpow (5/3) (9*31) < qpow (189/100) (8*28) ∧
    priceConstant*(189/100)*(8/9) < 912 := by
  decide +kernel

def groupZ (m : Nat) (z : Rat) : Rat := qpow ((5/39)*(5/2)*z) m
def groupW (m : Nat) : Rat := qpow (25/52) m

def groupBudget (m : Nat) (z C : Rat) : Rat :=
  C*(groupZ m z)/(1-groupZ m z) +
    25218*(((m+1 : Nat) : Rat))*(groupW m)/(1-2*(groupW m))

def tailBudget : Rat :=
  groupBudget 48 (213/100) 1027 +
  groupBudget 37 (81/40) 977 +
  groupBudget 33 (189/100) 912

theorem complete_tail_below : tailBudget < 1/4500 := by decide +kernel

theorem composition_below : (963589587/1000000000 : Rat) + 1/4500 < 964/1000 := by
  decide +kernel

def gridEndpoints (alpha R : Rat) : Bool :=
  (List.range 17).all fun j =>
    decide (qpow R j ≤ 1-alpha*((j : Rat) /16))

theorem gridEndpoints_sound {alpha R : Rat} (h : gridEndpoints alpha R = true)
    (j : Nat) (hj : j < 17) :
    qpow R j ≤ 1-alpha*((j : Rat) /16) := by
  have ha := (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  exact of_decide_eq_true ha

theorem exact_five_grids :
    gridEndpoints (9/20) (96332463/100000000) = true ∧
    gridEndpoints (1/2) (95760328/100000000) = true ∧
    gridEndpoints (2/5) (96857767/100000000) = true ∧
    gridEndpoints (9/25) (97249247/100000000) = true ∧
    gridEndpoints (7/20) (97343528/100000000) = true := by
  decide +kernel


def validGeomGroup (m : Nat) (z : Rat) : Prop :=
  0 ≤ groupZ m z ∧ groupZ m z < 1 ∧ 0 ≤ groupW m ∧ 2*groupW m < 1

theorem geometry_denominators :
    validGeomGroup 48 (213/100) ∧ validGeomGroup 37 (81/40) ∧
    validGeomGroup 33 (189/100) := by
  unfold validGeomGroup
  decide +kernel

theorem group_floor_offsets :
    1024 / 21 = (48 : Nat) ∧ 1024 / 27 = (37 : Nat) ∧
    1024 / 31 = (33 : Nat) := by decide +kernel

theorem small_ratio_exact : (5/39 : Rat)*(5/2)*(3/2) = 25/52 ∧ (2 : Rat)*(25/52) < 1 := by
  decide +kernel

theorem interval_primorial_margin : (12 : Rat)/(natFact 11 : Rat) < 1/10000 := by
  decide +kernel
end Erdos708.H6RationalConstants

#print axioms Erdos708.H6RationalConstants.taylor_exact
#print axioms Erdos708.H6RationalConstants.source_rate
#print axioms Erdos708.H6RationalConstants.signed_multiplier
#print axioms Erdos708.H6RationalConstants.group_ceiling_and_price
#print axioms Erdos708.H6RationalConstants.complete_tail_below
#print axioms Erdos708.H6RationalConstants.composition_below
#print axioms Erdos708.H6RationalConstants.gridEndpoints_sound
#print axioms Erdos708.H6RationalConstants.exact_five_grids
#print axioms Erdos708.H6RationalConstants.geometry_denominators
#print axioms Erdos708.H6RationalConstants.group_floor_offsets
#print axioms Erdos708.H6RationalConstants.small_ratio_exact
#print axioms Erdos708.H6RationalConstants.interval_primorial_margin
