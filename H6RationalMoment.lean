module

public import Lean

@[expose] public section


/-! Exact rational source-hinge moment bridge, with finite auxiliary bits only. -/
namespace Erdos708.H6RationalMoment

def mass : List Rat → Rat
  | [] => 0
  | x::xs => x + mass xs

def averaging : List Rat → (Nat → Rat) → Rat
  | [], f => f 0
  | x::xs, f => (1-x)*averaging xs f + x*averaging xs (fun w => f (w+1))

def positivePart (x : Rat) : Rat := if 0 ≤ x then x else 0

def momentProduct (q : Rat) : List Rat → Rat
  | [] => 1
  | x::xs => (1+(q-1)*x)*momentProduct q xs

theorem avg_mono (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    (f g : Nat → Rat) (hfg : ∀ w, f w ≤ g w) :
    averaging xs f ≤ averaging xs g := by
  induction xs generalizing f g with
  | nil => exact hfg 0
  | cons x xs ih =>
    have h := hx x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 :=
      fun y hy => hx y (List.mem_cons_of_mem x hy)
    have h1 : 0 ≤ 1-x := by grind
    have hlo := Rat.mul_le_mul_of_nonneg_left (ih ht f g hfg) h1
    have hhi := Rat.mul_le_mul_of_nonneg_left
      (ih ht (fun w => f (w+1)) (fun w => g (w+1)) (fun w => hfg (w+1))) h.1
    change (1-x)*averaging xs f + x*averaging xs (fun w => f (w+1)) ≤
      (1-x)*averaging xs g + x*averaging xs (fun w => g (w+1))
    grind

theorem avg_scale (xs : List Rat) (a : Rat) (f : Nat → Rat) :
    averaging xs (fun w => a*f w) = a*averaging xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [averaging]
    rw [ih f, ih (fun w => f (w+1))]
    grind

theorem avg_affine (xs : List Rat) (a b : Rat) :
    averaging xs (fun w => a*(w:Rat)+b) = a*mass xs+b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    have hshift : (fun w : Nat => a*((w+1:Nat):Rat)+b) =
        (fun w : Nat => a*(w:Rat)+(a+b)) := by
      funext w
      simp only [Rat.natCast_add]
      grind
    simp only [averaging, mass]
    rw [hshift, ih b, ih (a+b)]
    grind

theorem avg_pospart (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (a : Rat) :
    positivePart (mass xs-a) ≤ averaging xs (fun w => positivePart ((w:Rat)-a)) := by
  have hconst : averaging xs (fun _ => 0) = 0 := by
    simpa [Rat.zero_mul, Rat.zero_add] using avg_affine xs 0 0
  have haff : averaging xs (fun w => (w:Rat)-a) = mass xs-a := by
    have hfun : (fun w : Nat => (w:Rat)-a) = (fun w : Nat => 1*(w:Rat)+(-a)) := by
      funext w
      grind
    rw [hfun, avg_affine]
    grind
  have hb := avg_mono xs hx (fun w => (w:Rat)-a) (fun w => positivePart ((w:Rat)-a))
      (fun w => by unfold positivePart; split <;> grind)
  have hc := avg_mono xs hx (fun _ => 0) (fun w => positivePart ((w:Rat)-a))
      (fun w => by unfold positivePart; split <;> grind)
  rw [haff] at hb
  rw [hconst] at hc
  unfold positivePart
  split <;> assumption

theorem avg_power (xs : List Rat) (q : Rat) :
    averaging xs (fun w => q^w) = momentProduct q xs := by
  induction xs with
  | nil => simp [averaging, momentProduct, Rat.pow_zero]
  | cons x xs ih =>
    have h : (fun w : Nat => q^(w+1)) = (fun w : Nat => q*q^w) := by
      funext w
      rw [Rat.pow_succ, Rat.mul_comm]
    simp only [averaging, momentProduct]
    rw [h, avg_scale, ← ih]
    grind

private theorem pow_add_aux (q : Rat) (m n : Nat) : q^(m+n)=q^m*q^n := by
  induction n with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, Rat.pow_succ q (m+n), Rat.pow_succ q n, ih, Rat.mul_assoc]

private theorem pow_le_aux {q Q : Rat} (hq : 0 ≤ q) (h : q ≤ Q) (n : Nat) :
    q^n ≤ Q^n := by
  have hQ : 0 ≤ Q := Rat.le_trans hq h
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hq)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg hQ))

private theorem pow_nat_aux (v : Nat) : v+1 ≤ 2^v := by
  induction v with
  | zero => exact Nat.le_refl 1
  | succ v ih =>
    have hpos : 1 ≤ 2^v := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le v)) ih
    calc
      v.succ+1 = (v+1)+1 := rfl
      _ ≤ 2^v+2^v := Nat.add_le_add ih hpos
      _ = 2^(v+1) := by rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]

theorem unit_hinge_power {q a : Rat} (hq : 2 ≤ q) (k w : Nat) (hk : (k:Rat) ≤ a) :
    q^(k+1)*positivePart ((w:Rat)-a) ≤ q^w := by
  have hq0 : 0 ≤ q := by grind
  by_cases h : 0 ≤ (w:Rat)-a
  · rw [positivePart, ite_eq_left h]
    by_cases hw : k < w
    · let m := w-(k+1)
      have hm : k+1+m = w := Nat.add_sub_of_le (Nat.succ_le_iff.mpr hw)
      have hcast := congrArg (fun z : Nat => (z:Rat)) hm
      simp only [Rat.natCast_add] at hcast
      have hnormal : (w:Rat)-a ≤ (m:Rat)+1 := by grind
      have hpow := Rat.natCast_le_natCast.2 (pow_nat_aux m)
      simp only [Rat.natCast_add, Rat.natCast_pow] at hpow
      have h2 : (0:Rat) ≤ 2 := by decide
      have hchain : (w:Rat)-a ≤ q^m := Rat.le_trans hnormal
          (Rat.le_trans hpow (pow_le_aux h2 hq m))
      calc
        _ ≤ q^(k+1)*q^m := Rat.mul_le_mul_of_nonneg_left hchain (Rat.pow_nonneg hq0)
        _ = _ := by rw [← pow_add_aux, hm]
    · have hcast := Rat.natCast_le_natCast.2 (show w ≤ k by omega)
      have hz : (w:Rat)-a = 0 := by grind
      rw [hz, Rat.mul_zero]
      exact Rat.pow_nonneg hq0
  · rw [positivePart, ite_eq_right h, Rat.mul_zero]
    exact Rat.pow_nonneg hq0

/-- The exact polynomial substitute for a real exponential source majorant. -/
theorem hinge_product {q a : Rat} (hq : 2 ≤ q) (k : Nat) (hk : (k:Rat) ≤ a)
    (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    q^(k+1)*positivePart (mass xs-a) ≤ momentProduct q xs := by
  have hq0 : 0 ≤ q := by grind
  calc
    _ ≤ q^(k+1)*averaging xs (fun w => positivePart ((w:Rat)-a)) :=
      Rat.mul_le_mul_of_nonneg_left (avg_pospart xs hx a) (Rat.pow_nonneg hq0)
    _ = averaging xs (fun w => q^(k+1)*positivePart ((w:Rat)-a)) :=
      (avg_scale xs _ _).symm
    _ ≤ averaging xs (fun w => q^w) :=
      avg_mono xs hx _ _ (fun w => unit_hinge_power hq k w hk)
    _ = _ := avg_power xs q

end Erdos708.H6RationalMoment
#print axioms Erdos708.H6RationalMoment.avg_pospart
#print axioms Erdos708.H6RationalMoment.avg_power
#print axioms Erdos708.H6RationalMoment.unit_hinge_power
#print axioms Erdos708.H6RationalMoment.hinge_product
