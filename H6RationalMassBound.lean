module

public import Lean

@[expose] public section


/-! Finite mass-to-product tail majorant for exact rational H6 data.
It is independent of generating functions, factorials, real powers, and logs. -/
namespace Erdos708.H6RationalMassBound

def mass : List Rat → Rat
  | [] => 0
  | x::xs => x + mass xs

def scaledPlus (N : Nat) : List Rat → Rat
  | [] => 1
  | x::xs => (1+(N:Rat)*x)*scaledPlus N xs

def minusProduct : List Rat → Rat
  | [] => 1
  | x::xs => (1-x)*minusProduct xs

private theorem powMono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) : a^k ≤ b^k := by
  have hb := Rat.le_trans ha hab
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg hb))

private theorem powAdd (a : Rat) (u v : Nat) : a^(u+v) = a^u*a^v := by
  induction v with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ v ih =>
    rw [Nat.add_succ, Rat.pow_succ a (u+v), Rat.pow_succ a v, ih, Rat.mul_assoc]

private theorem powMult (a : Rat) (u v : Nat) : (a^u)^v = a^(u*v) := by
  induction v with
  | zero => simp [Rat.pow_zero]
  | succ v ih => rw [Nat.mul_succ, Rat.pow_succ, ih, powAdd]

private theorem mulPow (a b : Rat) (u : Nat) : (a*b)^u = a^u*b^u := by
  induction u with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ u ih =>
    rw [Rat.pow_succ (a*b), Rat.pow_succ a, Rat.pow_succ b, ih]
    grind

private theorem onePow (n : Nat) : (1:Rat)^n = 1 := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih => rw [Rat.pow_succ, ih, Rat.mul_one]

private theorem cancelRightLe {x y d : Rat} (hd : 0 < d) (h : x*d ≤ y*d) : x ≤ y := by
  by_cases he : x ≤ y
  · exact he
  · have hn : y < x := by grind
    have hmul := (Rat.mul_lt_mul_right hd).2 hn
    grind

theorem bernoulli {x : Rat} (hx : 0 ≤ x) (N : Nat) : 1+(N:Rat)*x ≤ (1+x)^N := by
  induction N with
  | zero => simp [Rat.pow_zero, Rat.zero_mul, Rat.add_zero]
  | succ N ih =>
    have hN : (0:Rat) ≤ (N:Rat) := Rat.natCast_le_natCast.2 (Nat.zero_le _)
    have hp := Rat.mul_nonneg hN (Rat.mul_nonneg hx hx)
    have hf : 0 ≤ 1+x := by grind
    rw [Rat.pow_succ]
    calc
      _ ≤ (1+(N:Rat)*x)*(1+x) := by
        simp only [Rat.natCast_add]
        grind
      _ ≤ _ := Rat.mul_le_mul_of_nonneg_right ih hf

private theorem unit_factor {x : Rat} (hx : 0 ≤ x) (hx1 : x ≤ 1) (N : Nat) :
    (1+(N:Rat)*x)*(1-x)^N ≤ 1 := by
  have hm : 0 ≤ 1-x := by grind
  have hp : 0 ≤ 1+x := by grind
  have hc : (1+x)*(1-x) ≤ 1 := by
    have := Rat.mul_nonneg hx hx
    grind
  calc
    _ ≤ (1+x)^N*(1-x)^N := Rat.mul_le_mul_of_nonneg_right (bernoulli hx N) (Rat.pow_nonneg hm)
    _ = ((1+x)*(1-x))^N := (mulPow _ _ _).symm
    _ ≤ (1:Rat)^N := powMono (Rat.mul_nonneg hp hm) hc N
    _ = 1 := onePow _

private theorem nonneg_mass (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ mass xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have hf := hx x (by simp)
    have hb := ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
    change 0 ≤ x+mass xs
    grind

private theorem item_le_mass (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x)
    (x : Rat) (hm : x ∈ xs) : x ≤ mass xs := by
  induction xs with
  | nil => cases hm
  | cons a xs ih =>
    have ha := hx a (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y := fun y hy => hx y (List.mem_cons_of_mem a hy)
    have hb := nonneg_mass xs ht
    change x ≤ a+mass xs
    rcases List.mem_cons.mp hm with he | hh
    · grind
    · have := ih ht hh
      grind

private theorem scaledPlus_nonneg (N : Nat) (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ scaledPlus N xs := by
  induction xs with
  | nil =>
    change (0:Rat) ≤ 1
    decide +kernel
  | cons x xs ih =>
    have hf := hx x (by simp)
    have hn : (0:Rat) ≤ (N:Rat) := Rat.natCast_le_natCast.2 (Nat.zero_le _)
    have hb := ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
    have hprod := Rat.mul_nonneg hn hf
    exact Rat.mul_nonneg (by grind : 0 ≤ 1+(N:Rat)*x) hb

private theorem minus_nonneg (xs : List Rat) (hx : ∀ x ∈ xs, x ≤ 1) :
    0 ≤ minusProduct xs := by
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    have hf := hx x (by simp)
    have hb := ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
    exact Rat.mul_nonneg (by grind : 0 ≤ 1-x) hb

theorem minus_ge_one_sub_mass (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    1-mass xs ≤ minusProduct xs := by
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    have hf := hx x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := fun y hy => hx y (List.mem_cons_of_mem x hy)
    have hb := nonneg_mass xs (fun y hy => (ht y hy).1)
    have hp := Rat.mul_nonneg hf.1 hb
    have hm : 0 ≤ 1-x := by grind
    change 1-(x+mass xs) ≤ (1-x)*minusProduct xs
    calc
      _ ≤ (1-x)*(1-mass xs) := by grind
      _ ≤ _ := Rat.mul_le_mul_of_nonneg_left (ih ht) hm

theorem plus_times_minus (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (N : Nat) :
    scaledPlus N xs*(minusProduct xs)^N ≤ 1 := by
  induction xs with
  | nil => simp [scaledPlus, minusProduct, onePow, Rat.mul_one]
  | cons x xs ih =>
    have hf := hx x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := fun y hy => hx y (List.mem_cons_of_mem x hy)
    have hi := ih ht
    have hunit := unit_factor hf.1 hf.2 N
    have hnon := Rat.mul_nonneg (scaledPlus_nonneg N xs (fun y hy => (ht y hy).1))
      (Rat.pow_nonneg (minus_nonneg xs (fun y hy => (ht y hy).2)) : 0 ≤ (minusProduct xs)^N)
    change ((1+(N:Rat)*x)*scaledPlus N xs)*((1-x)*minusProduct xs)^N ≤ 1
    rw [mulPow]
    calc
      _ = ((1+(N:Rat)*x)*(1-x)^N)*(scaledPlus N xs*(minusProduct xs)^N) := by grind
      _ ≤ 1*(scaledPlus N xs*(minusProduct xs)^N) :=
        Rat.mul_le_mul_of_nonneg_right hunit hnon
      _ ≤ _ := by rw [Rat.one_mul]; exact hi

theorem scaled_mass_bound (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x)
    (r : Rat) (hr₁ : r ≤ 1) (hm : mass xs ≤ r) (N : Nat) :
    scaledPlus N xs*(1-r)^N ≤ 1 := by
  have hunit : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1 :=
    fun x h => ⟨hx x h, Rat.le_trans (item_le_mass xs hx x h) (Rat.le_trans hm hr₁)⟩
  have hmin := minus_ge_one_sub_mass xs hunit
  have h : 1-r ≤ minusProduct xs := by grind
  have hr : 0 ≤ 1-r := by grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (powMono hr h N)
    (scaledPlus_nonneg N xs hx)) (plus_times_minus xs hunit N)

def h6Rate : Rat := (5125/2048 : Rat)/2048
def h6Beta : Rat := 49/4

theorem h6_rate_comparison : 1 ≤ h6Beta*(1-h6Rate)^(2048:Nat) := by
  decide +kernel

/-- All-scale analytic source majorant. At source scale t,
normalize the nonnegative per-prime charges by N=2048*(t+1);
their sum is at most h6Rate. The conclusion requires no support cap. -/
theorem h6_scaled_mass_bound (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x) (t : Nat)
    (hm : mass xs ≤ (5125/2048 : Rat)/2048) :
    scaledPlus (2048*(t+1)) xs ≤ (49/4 : Rat)^(t+1) := by
  have hr₁ : h6Rate ≤ 1 := by decide +kernel
  have hr : 0 < 1-h6Rate := by decide +kernel
  have hbase := scaled_mass_bound xs hx h6Rate hr₁ hm (2048*(t+1))
  have hpow := powMono (by decide : (0:Rat) ≤ 1) h6_rate_comparison (t+1)
  rw [onePow, mulPow, powMult] at hpow
  exact cancelRightLe (Rat.pow_pos hr) (Rat.le_trans hbase hpow)

private theorem map_mass_mul (xs : List Rat) (N : Nat) (hN : (N:Rat) ≠ 0) :
    mass (xs.map (fun x => x/(N:Rat)))*(N:Rat) = mass xs := by
  induction xs with
  | nil => simp [mass, Rat.zero_mul]
  | cons x xs ih =>
    have hx : (x/(N:Rat))*(N:Rat) = x := Rat.div_mul_cancel hN
    simp only [List.map_cons, mass]
    grind

private theorem map_scaledPlus (xs : List Rat) (N : Nat) (hN : (N:Rat) ≠ 0) :
    scaledPlus N (xs.map (fun x => x/(N:Rat))) = scaledPlus 1 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : (x/(N:Rat))*(N:Rat) = x := Rat.div_mul_cancel hN
    simp only [List.map_cons, scaledPlus, ih]
    grind

/-- Arbitrary finite nonnegative charges with total at most c*(t+1).
The result bounds their literal product ∏(1+x) without invoking EGF. -/
theorem h6_ordinary_product_bound (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x) (t : Nat)
    (hm : mass xs ≤ (5125/2048 : Rat)*((t+1:Nat):Rat)) :
    scaledPlus 1 xs ≤ (49/4 : Rat)^(t+1) := by
  let N := 2048*(t+1)
  let ys := xs.map (fun x => x/(N:Rat))
  have hN : 0 < N := Nat.mul_pos (by decide) (Nat.succ_pos t)
  have hNr : (0:Rat) < (N:Rat) := Rat.natCast_lt_natCast.2 hN
  have hN0 := Rat.ne_of_gt hNr
  have hy : ∀ y ∈ ys, 0 ≤ y := by
    intro y hmem
    obtain ⟨x,hxmem,rfl⟩ := List.mem_map.mp hmem
    apply cancelRightLe hNr
    rw [Rat.zero_mul,Rat.div_mul_cancel hN0]
    exact hx x hxmem
  have hmprice :
      ((5125/2048 : Rat)/2048)*(N:Rat) = (5125/2048 : Rat)*((t+1:Nat):Rat) := by
    have hrat : ((5125/2048 : Rat)/2048)*2048 = (5125/2048 : Rat) :=
      Rat.div_mul_cancel (by decide : (2048:Rat) ≠ 0)
    dsimp [N]
    rw [Rat.natCast_mul]
    grind
  have hyprice : mass ys ≤ (5125/2048 : Rat)/2048 := by
    apply cancelRightLe hNr
    rw [map_mass_mul xs N hN0, hmprice]
    exact hm
  have hf := h6_scaled_mass_bound ys hy t hyprice
  rw [map_scaledPlus xs N hN0] at hf
  exact hf

end Erdos708.H6RationalMassBound
#print axioms Erdos708.H6RationalMassBound.bernoulli
#print axioms Erdos708.H6RationalMassBound.minus_ge_one_sub_mass
#print axioms Erdos708.H6RationalMassBound.scaled_mass_bound
#print axioms Erdos708.H6RationalMassBound.h6_rate_comparison
#print axioms Erdos708.H6RationalMassBound.h6_scaled_mass_bound
#print axioms Erdos708.H6RationalMassBound.h6_ordinary_product_bound
