module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section


/-!
# H6 rational analytic interfaces

Isolated draft for the componentwise product and exponential-generating-function
steps in the rational tail of the private H6 proof.  It does not state H6 itself.
-/

open Finset
open scoped BigOperators Nat

namespace Erdos708.H6RationalAnalytic

noncomputable section

def missProd (α : ℝ) (xs : List ℝ) : ℝ :=
  (xs.map (fun x => 1 - α * x)).prod

theorem missProd_compact {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    ∃ m : ℕ, ∃ f : ℝ, 0 ≤ f ∧ f < 1 ∧
      xs.sum = (m : ℝ) + f ∧ (1 - α)^m * (1 - α * f) ≤ missProd α xs := by
  induction xs with
  | nil =>
    refine ⟨0, 0, le_rfl, zero_lt_one, ?_, ?_⟩
    · simp
    · simp [missProd]
  | cons x xs ih =>
    have hₓ := hx x (by simp)
    have hxs : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 :=
      fun y hy => hx y (List.mem_cons_of_mem x hy)
    obtain ⟨m, f, hf0, hf1, hs, hp⟩ := ih hxs
    have ha : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hpx : 0 ≤ 1 - α * x := by
      have := mul_le_mul_of_nonneg_left hₓ.2 hα0
      linarith
    have hs' : (x :: xs).sum = x + ((m : ℝ) + f) := by
      rw [List.sum_cons, hs]
    have hp' : missProd α (x :: xs) = (1 - α*x) * missProd α xs := by
      simp [missProd]
    by_cases h : x + f < 1
    · have hpair : 1 - α*(x + f) ≤ (1 - α*x)*(1 - α*f) := by
        nlinarith [mul_nonneg (sq_nonneg α) (mul_nonneg hₓ.1 hf0)]
      refine ⟨m, x+f, add_nonneg hₓ.1 hf0, h, ?_, ?_⟩
      · rw [hs']; ring
      · rw [hp']
        calc
          (1 - α)^m * (1 - α*(x+f))
              ≤ (1 - α)^m * ((1 - α*x)*(1 - α*f)) :=
                mul_le_mul_of_nonneg_left hpair (pow_nonneg ha _)
          _ = (1 - α*x)*((1 - α)^m * (1 - α*f)) := by ring
          _ ≤ (1 - α*x)*missProd α xs :=
                mul_le_mul_of_nonneg_left hp hpx
    · have hpair : (1 - α)*(1 - α*(x+f-1)) ≤ (1 - α*x)*(1 - α*f) := by
        nlinarith [mul_nonneg (sq_nonneg α)
          (mul_nonneg (sub_nonneg.mpr hₓ.2) (sub_nonneg.mpr hf1.le))]
      refine ⟨m+1, x+f-1, sub_nonneg.mpr (le_of_not_gt h), by linarith [hₓ.2], ?_, ?_⟩
      · rw [hs', Nat.cast_add, Nat.cast_one]; ring
      · rw [hp', pow_succ]
        calc
          ((1 - α)^m * (1 - α)) * (1 - α*(x+f-1))
              = (1 - α)^m * ((1 - α)*(1 - α*(x+f-1))) := by ring
          _ ≤ (1 - α)^m * ((1 - α*x)*(1 - α*f)) :=
                mul_le_mul_of_nonneg_left hpair (pow_nonneg ha _)
          _ = (1 - α*x)*((1 - α)^m * (1 - α*f)) := by ring
          _ ≤ (1 - α*x)*missProd α xs :=
                mul_le_mul_of_nonneg_left hp hpx

theorem missProd_lower_of_mass {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    (m : ℕ) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1)
    (hsum : xs.sum ≤ (m : ℝ) + f) :
    (1 - α)^m * (1 - α*f) ≤ missProd α xs := by
  obtain ⟨k, g, hg0, hg1, hxs, hp⟩ := missProd_compact hα0 hα1 xs hx
  rw [hxs] at hsum
  have ha : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hle : k ≤ m := by
    by_contra! h
    have hc : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show m + 1 ≤ k by omega)
    linarith
  refine le_trans ?_ hp
  rcases eq_or_lt_of_le hle with rfl | h
  · apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha _)
    have hgf : g ≤ f := by linarith
    have := mul_le_mul_of_nonneg_left hgf hα0
    linarith
  · have hz : 1 - α*f ≤ 1 := by linarith [mul_nonneg hα0 hf0]
    have hzg : 1 - α ≤ 1 - α*g := by
      have := mul_le_mul_of_nonneg_left hg1.le hα0
      linarith
    calc
      (1 - α)^m * (1 - α*f) ≤ (1 - α)^m * 1 :=
        mul_le_mul_of_nonneg_left hz (pow_nonneg ha _)
      _ = (1 - α)^m := mul_one _
      _ ≤ (1 - α)^(k+1) :=
        pow_le_pow_of_le_one ha (by linarith) (by omega)
      _ = (1 - α)^k * (1 - α) := pow_succ _ _
      _ ≤ (1 - α)^k * (1 - α*g) :=
        mul_le_mul_of_nonneg_left hzg (pow_nonneg ha _)

/-- Endpoint comparisons are finite rational data; the list and its entries are unrestricted. -/
theorem missProd_grid {α R : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R)
    (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    {d n : ℕ} (hd : 0 < d)
    (hroot : R^d ≤ 1 - α)
    (hend : ∀ j : ℕ, j < d → R^j ≤ 1 - α*((j : ℝ)/(d : ℝ)))
    (hsum : xs.sum ≤ (n : ℝ)/(d : ℝ)) :
    R^n ≤ missProd α xs := by
  let m := n/d
  let j := n%d
  have hj : j < d := Nat.mod_lt _ hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hde : j + d*m = n := Nat.mod_add_div n d
  have hc : (n : ℝ)/(d : ℝ) = (m : ℝ) + (j : ℝ)/(d : ℝ) := by
    have he : (j : ℝ) + (d : ℝ)*(m : ℝ) = (n : ℝ) := by exact_mod_cast hde
    apply (div_eq_iff (ne_of_gt hdR)).2
    calc
      (n : ℝ) = (j : ℝ) + (d : ℝ)*(m : ℝ) := he.symm
      _ = ((m : ℝ) + (j : ℝ)/(d : ℝ))*(d : ℝ) := by
        field_simp [ne_of_gt hdR]
        ring
  have hf0 : (0 : ℝ) ≤ (j : ℝ)/(d : ℝ) := div_nonneg (Nat.cast_nonneg _) hdR.le
  have hf1 : (j : ℝ)/(d : ℝ) < 1 := (div_lt_one hdR).2 (by exact_mod_cast hj)
  rw [hc] at hsum
  calc
    R^n = (R^d)^m * R^j := by
      rw [← pow_mul, ← pow_add]
      simp only [Nat.add_comm (d*m) j, hde]
    _ ≤ (1 - α)^m * R^j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hR _) hroot _) (pow_nonneg hR _)
    _ ≤ (1 - α)^m * (1 - α*((j : ℝ)/(d : ℝ))) :=
      mul_le_mul_of_nonneg_left (hend j hj) (pow_nonneg (sub_nonneg.mpr hα1) _)
    _ ≤ missProd α xs := missProd_lower_of_mass hα0 hα1 xs hx m hf0 hf1 hsum

/-- Independent auxiliary rounding, not independence of any physical valuations. -/
def bernAvg : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | x :: xs, f => (1-x)*bernAvg xs f + x*bernAvg xs (fun w => f (w+1))

theorem bernAvg_mono (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    (f g : ℕ → ℝ) (hfg : ∀ w, f w ≤ g w) :
    bernAvg xs f ≤ bernAvg xs g := by
  induction xs generalizing f g with
  | nil => exact hfg 0
  | cons x xs ih =>
    have h := hx x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 :=
      fun y hy => hx y (List.mem_cons_of_mem x hy)
    simp only [bernAvg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih ht f g hfg) (sub_nonneg.mpr h.2))
      (mul_le_mul_of_nonneg_left (ih ht (fun w => f (w+1)) (fun w => g (w+1))
        (fun w => hfg (w+1))) h.1)

theorem bernAvg_add (xs : List ℝ) (f g : ℕ → ℝ) :
    bernAvg xs (fun w => f w + g w) = bernAvg xs f + bernAvg xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [bernAvg]
    rw [ih f g, ih (fun w => f (w+1)) (fun w => g (w+1))]
    ring

theorem bernAvg_scale (xs : List ℝ) (a : ℝ) (f : ℕ → ℝ) :
    bernAvg xs (fun w => a*f w) = a*bernAvg xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [bernAvg]
    rw [ih f, ih (fun w => f (w+1))]
    ring

theorem bernAvg_affine (xs : List ℝ) (a b : ℝ) :
    bernAvg xs (fun w => a*(w : ℝ)+b) = a*xs.sum+b := by
  induction xs generalizing b with
  | nil => simp [bernAvg]
  | cons x xs ih =>
    have hshift : (fun w : ℕ => a*((w+1 : ℕ) : ℝ)+b) =
        (fun w : ℕ => a*(w : ℝ)+(a+b)) := by
      funext w
      push_cast
      ring
    simp only [bernAvg, List.sum_cons]
    rw [hshift, ih b, ih (a+b)]
    ring

theorem bernAvg_const (xs : List ℝ) (c : ℝ) : bernAvg xs (fun _ => c) = c := by
  simpa using bernAvg_affine xs 0 c

theorem bernAvg_hinge (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (a : ℝ) :
    max (xs.sum-a) 0 ≤ bernAvg xs (fun w => max ((w : ℝ)-a) 0) := by
  apply max_le_iff.2
  constructor
  · have hb := bernAvg_mono xs hx (fun w => (w : ℝ)-a) (fun w => max ((w : ℝ)-a) 0) (fun _ => le_max_left _ _)
    have hc : bernAvg xs (fun w => (w : ℝ)-a) = xs.sum-a := by
      simpa [sub_eq_add_neg] using bernAvg_affine xs 1 (-a)
    exact hc ▸ hb
  · have hb := bernAvg_mono xs hx (fun _ => 0) (fun w => max ((w : ℝ)-a) 0) (fun _ => le_max_right _ _)
    rwa [bernAvg_const] at hb

theorem bernAvg_pow (xs : List ℝ) (q : ℝ) :
    bernAvg xs (fun w => q^w) = (xs.map (fun x => 1+(q-1)*x)).prod := by
  induction xs with
  | nil => simp [bernAvg]
  | cons x xs ih =>
    have hshift : (fun w : ℕ => q^(w+1)) = (fun w : ℕ => q*q^w) := by
      funext w
      exact pow_succ' _ _
    simp only [bernAvg, List.map_cons, List.prod_cons]
    rw [hshift, bernAvg_scale, ← ih]
    ring

def elemSym : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | x :: xs, r + 1 => elemSym xs (r+1) + x*elemSym xs r

theorem bernAvg_choose (xs : List ℝ) (r : ℕ) :
    bernAvg xs (fun w => (w.choose r : ℝ)) = elemSym xs r := by
  induction xs generalizing r with
  | nil => cases r <;> simp [bernAvg, elemSym]
  | cons x xs ih =>
    cases r with
    | zero => simpa [elemSym] using bernAvg_const (x::xs) 1
    | succ r =>
      have hshift : (fun w : ℕ => ((w+1).choose (r+1) : ℝ)) =
          (fun w : ℕ => (w.choose r : ℝ) + (w.choose (r+1) : ℝ)) := by
        funext w
        exact_mod_cast Nat.choose_succ_succ' w r
      simp only [bernAvg, elemSym, hshift, bernAvg_add, ih]
      ring

def chooseRatio (a : ℝ) (r w : ℕ) : ℝ :=
  ((w : ℝ)-a)/(w.choose r : ℝ)

private theorem chooseRatio_step (a : ℝ) (r w : ℕ) (hrw : r ≤ w) :
    chooseRatio a r (w+1) - chooseRatio a r w =
      ((r : ℝ)*a-((r : ℝ)-1)*((w : ℝ)+1))/
        ((w.choose r : ℝ)*((w : ℝ)+1)) := by
  have hC : 0 < (w.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrw
  have hrw' : r ≤ w+1 := by omega
  have hD : 0 < ((w+1).choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrw'
  have hb : 0 < (w : ℝ)+1 := by positivity
  have hstep : (w.choose r : ℝ)*((w : ℝ)+1) =
      ((w+1).choose r : ℝ)*((w : ℝ)+1-(r : ℝ)) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq w r)
    simpa only [Nat.cast_mul, Nat.cast_sub hrw', Nat.cast_add, Nat.cast_one] using h
  have h₁ : (((w : ℝ)+1)-a)/((w+1).choose r : ℝ) =
      ((((w : ℝ)+1)-a)*((w : ℝ)+1-(r : ℝ))) /
        ((w.choose r : ℝ)*((w : ℝ)+1)) := by
    apply (div_eq_div_iff hD.ne' (mul_ne_zero hC.ne' hb.ne')).2
    rw [hstep]
    ring
  have h₂ : ((w : ℝ)-a)/(w.choose r : ℝ) =
      (((w : ℝ)-a)*((w : ℝ)+1)) / ((w.choose r : ℝ)*((w : ℝ)+1)) := by
    apply (div_eq_div_iff hC.ne' (mul_ne_zero hC.ne' hb.ne')).2
    ring
  unfold chooseRatio
  push_cast
  rw [h₁, h₂, ← sub_div]
  congr 1
  ring

/-- Unbounded vertex-rank hinge envelope. The two threshold inequalities
capture the usual floor of r*a/(r-1), without a floor-real import. -/
theorem all_order_vertex (a : ℝ) (r v : ℕ) (hr : 2 ≤ r)
    (ha : (r : ℝ)-1 ≤ a) (hrv : r ≤ v) (hav : a ≤ (v : ℝ))
    (hl : ((r : ℝ)-1)*(v : ℝ) ≤ (r : ℝ)*a)
    (hu : (r : ℝ)*a ≤ ((r : ℝ)-1)*((v : ℝ)+1)) (w : ℕ) :
    max ((w : ℝ)-a) 0 ≤ chooseRatio a r v * (w.choose r : ℝ) := by
  have hc0 : 0 ≤ (r : ℝ)-1 := by
    have t : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hc (j : ℕ) (hj : r ≤ j) : 0 < (j.choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos hj
  have hden (j : ℕ) (hj : r ≤ j) : 0 < (j.choose r : ℝ)*((j : ℝ)+1) :=
    mul_pos (hc j hj) (by positivity)
  have hmlo (j : ℕ) (hrj : r ≤ j) (hjv : j+1 ≤ v) :
      chooseRatio a r j ≤ chooseRatio a r (j+1) := by
    have hjr : (j : ℝ)+1 ≤ (v : ℝ) := by exact_mod_cast hjv
    have h : 0 ≤ (r : ℝ)*a-((r : ℝ)-1)*((j : ℝ)+1) :=
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hjr hc0).trans hl)
    apply sub_nonneg.mp
    rw [chooseRatio_step a r j hrj]
    exact div_nonneg h (hden j hrj).le
  have hmhi (j : ℕ) (hjv : v ≤ j) :
      chooseRatio a r (j+1) ≤ chooseRatio a r j := by
    have hvj : (v : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjv
    have hjr : (v : ℝ)+1 ≤ (j : ℝ)+1 := by linarith
    have h : (r : ℝ)*a-((r : ℝ)-1)*((j : ℝ)+1) ≤ 0 :=
      sub_nonpos.mpr (hu.trans (mul_le_mul_of_nonneg_left hjr hc0))
    apply sub_nonpos.mp
    rw [chooseRatio_step a r j (hrv.trans hjv)]
    exact div_nonpos_of_nonpos_of_nonneg h (hden j (hrv.trans hjv)).le
  have hlo (j d : ℕ) (hrj : r ≤ j) (hjd : j+d ≤ v) :
      chooseRatio a r j ≤ chooseRatio a r (j+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ]
      exact (ih (by omega)).trans (hmlo (j+d) (by omega) (by omega))
  have hhi (d : ℕ) : chooseRatio a r (v+d) ≤ chooseRatio a r v := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ]
      exact (hmhi (v+d) (by omega)).trans ih
  by_cases hwa : (w : ℝ) ≤ a
  · rw [max_eq_right (sub_nonpos.mpr hwa)]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hav) (hc v hrv).le) (by positivity)
  · rw [max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hwa)))]
    have hrw : r ≤ w := by
      by_contra! h
      have hw' : (w : ℝ)+1 ≤ (r : ℝ) := by exact_mod_cast (show w+1 ≤ r by omega)
      linarith
    apply (div_le_iff₀ (hc w hrw)).mp
    change chooseRatio a r w ≤ chooseRatio a r v
    by_cases hwv : w ≤ v
    · simpa only [Nat.add_sub_of_le hwv] using hlo w (v-w) hrw (by omega)
    · have hvw : v ≤ w := by omega
      simpa only [Nat.add_sub_of_le hvw] using hhi (w-v)

/-- Extend the integer-vertex result to arbitrary real cube weights. -/
theorem all_order_cube (a : ℝ) (r v : ℕ) (hr : 2 ≤ r)
    (ha : (r : ℝ)-1 ≤ a) (hrv : r ≤ v) (hav : a ≤ (v : ℝ))
    (hl : ((r : ℝ)-1)*(v : ℝ) ≤ (r : ℝ)*a)
    (hu : (r : ℝ)*a ≤ ((r : ℝ)-1)*((v : ℝ)+1))
    (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    max (xs.sum-a) 0 ≤ chooseRatio a r v * elemSym xs r := by
  calc
    _ ≤ bernAvg xs (fun w => max ((w : ℝ)-a) 0) := bernAvg_hinge xs hx a
    _ ≤ bernAvg xs (fun w => chooseRatio a r v * (w.choose r : ℝ)) :=
      bernAvg_mono xs hx _ _ (all_order_vertex a r v hr ha hrv hav hl hu)
    _ = _ := by rw [bernAvg_scale, bernAvg_choose]

def sharpVertex (a : ℝ) (r : ℕ) : ℕ :=
  Nat.floor ((r : ℝ)*a/((r : ℝ)-1))

theorem all_order_cube_floor (a : ℝ) (r : ℕ) (hr : 2 ≤ r)
    (ha : (r : ℝ)-1 ≤ a) (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    max (xs.sum-a) 0 ≤ chooseRatio a r (sharpVertex a r) * elemSym xs r := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ)-1 := by linarith
  have ha0 : 0 ≤ a := by linarith
  let t : ℝ := (r : ℝ)*a/((r : ℝ)-1)
  let v : ℕ := Nat.floor t
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hfloor : (v : ℝ) ≤ t := Nat.floor_le ht0
  have hceil : t < (v : ℝ)+1 := Nat.lt_floor_add_one t
  have hrLe : (r : ℝ) ≤ t := by
    apply (le_div_iff₀ hr1).2
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have haLe : a+1 ≤ t := by
    apply (le_div_iff₀ hr1).2
    nlinarith
  have hl : ((r : ℝ)-1)*(v : ℝ) ≤ (r : ℝ)*a := by
    have h := (le_div_iff₀ hr1).1 hfloor
    simpa only [mul_comm (v : ℝ) ((r : ℝ)-1)] using h
  have hu : (r : ℝ)*a ≤ ((r : ℝ)-1)*((v : ℝ)+1) := by
    have h := (div_lt_iff₀ hr1).1 hceil
    exact le_of_lt (by simpa only [mul_comm ((v : ℝ)+1) ((r : ℝ)-1)] using h)
  exact all_order_cube a r v hr ha (Nat.le_floor hrLe) (by linarith) hl hu xs hx

/-- Finite factorial series, with the final index excluded. -/
def egfTerm (x : ℝ) (k : ℕ) : ℝ := x ^ k / (k.factorial : ℝ)

def egf (D : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range D, egfTerm x k

theorem egf_term_add (x y : ℝ) (n : ℕ) :
    egfTerm (x+y) n =
      ∑ k ∈ range (n+1), egfTerm x k * egfTerm y (n-k) := by
  unfold egfTerm
  rw [add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  have hf (i : ℕ) : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hc : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hd : (n.choose k : ℝ) / (n.factorial : ℝ) =
       ((k.factorial : ℝ) * ((n-k).factorial : ℝ))⁻¹ := by
    apply (div_eq_iff (hf n)).2
    rw [inv_eq_one_div]
    field_simp [hf k, hf (n-k)]
    nlinarith [hc]
  calc
    x^k * y^(n-k) * (n.choose k : ℝ)/(n.factorial : ℝ)
        = (x^k * y^(n-k)) * ((n.choose k : ℝ)/(n.factorial : ℝ)) := by ring
    _ = (x^k/(k.factorial : ℝ)) * (y^(n-k)/((n-k).factorial : ℝ)) := by
      rw [hd]
      field_simp [hf k, hf (n-k)]

theorem egf_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (D : ℕ) :
    egf D (x+y) ≤ egf D x * egf D y := by
  simp only [egf, egf_term_add x y]
  rw [Finset.sum_mul_sum]
  have hdiag :
      (∑ n ∈ range D, ∑ k ∈ range (n + 1), egfTerm x k * egfTerm y (n - k)) =
        ∑ k ∈ range D, ∑ l ∈ range (D-k), egfTerm x k * egfTerm y l := by
    simpa using sum_range_diag_flip D (fun k l => egfTerm x k * egfTerm y l)
  rw [hdiag]
  apply Finset.sum_le_sum
  intro k hk
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le _ _)) (by intros; unfold egfTerm; positivity)

theorem egf_nat_mul_le {x : ℝ} (hx : 0 ≤ x) {B : ℝ} (hB : 0 ≤ B)
    (D N : ℕ) (hsmall : egf D x ≤ B) :
    egf D ((N : ℝ)*x) ≤ B^N := by
  have hnn (y : ℝ) (hy : 0 ≤ y) : 0 ≤ egf D y := by
    unfold egf
    apply Finset.sum_nonneg
    intro i hi
    unfold egfTerm
    positivity
  induction N with
  | zero =>
    have hz : (↑(0 : ℕ) : ℝ) * x = 0 := by simp
    rw [hz, pow_zero]
    cases D with
    | zero => simp [egf]
    | succ D =>
      unfold egf
      rw [Finset.sum_eq_single 0]
      · simp [egfTerm]
      · intro b hb hb0
        simp [egfTerm, zero_pow hb0]
      · intro h
        exact False.elim (h (Finset.mem_range.mpr (Nat.succ_pos _)))
  | succ N ih =>
    have hu : 0 ≤ (N : ℝ)*x := by positivity
    have hmul : ((N.succ : ℕ) : ℝ)*x = (N : ℝ)*x + x := by push_cast; ring
    rw [hmul, pow_succ]
    exact (egf_add_le hu hx D).trans (mul_le_mul ih hsmall (hnn _ hx) (pow_nonneg hB _))

private theorem one_le_dyadic (v : ℕ) : v+1 ≤ (2 : ℕ)^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ]
    omega

theorem natural_hinge_pow {q a : ℝ} (hq : 2 ≤ q) (k w : ℕ) (hk : (k : ℝ) ≤ a) :
    q^(k+1) * max ((w : ℝ)-a) 0 ≤ q^w := by
  have hq0 : 0 ≤ q := by linarith
  by_cases hw : (w : ℝ) ≤ a
  · rw [max_eq_right (sub_nonpos.mpr hw), mul_zero]
    exact pow_nonneg hq0 _
  · have hw' : k < w := by exact_mod_cast (lt_of_le_of_lt hk (lt_of_not_ge hw))
    let m := w - (k+1)
    have hm : w = k+1+m := by dsimp [m]; omega
    have hwm : (w : ℝ) = (k : ℝ) + 1 + (m : ℝ) := by exact_mod_cast hm
    have hb : max ((w : ℝ)-a) 0 ≤ (m : ℝ)+1 :=
      max_le_iff.2 ⟨by linarith, by positivity⟩
    have hnum : (m : ℝ)+1 ≤ (2 : ℝ)^m := by exact_mod_cast one_le_dyadic m
    have hstep := hb.trans (hnum.trans (pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hq _))
    calc
      _ ≤ q^(k+1)*q^m := mul_le_mul_of_nonneg_left hstep (pow_nonneg hq0 _)
      _ = _ := by rw [← pow_add, ← hm]

/-- Discrete Bernoulli factor bound for the source-tail exponential majorant. -/
theorem bernAvg_hinge_product {q a : ℝ} (hq : 2 ≤ q) (k : ℕ) (hk : (k : ℝ) ≤ a)
    (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    q^(k+1) * max (xs.sum-a) 0 ≤ (xs.map (fun x => 1+(q-1)*x)).prod := by
  have hq0 : 0 ≤ q := by linarith
  calc
    _ ≤ q^(k+1)*bernAvg xs (fun w => max ((w : ℝ)-a) 0) :=
      mul_le_mul_of_nonneg_left (bernAvg_hinge xs hx a) (pow_nonneg hq0 _)
    _ = bernAvg xs (fun w => q^(k+1)*max ((w : ℝ)-a) 0) := (bernAvg_scale xs _ _).symm
    _ ≤ bernAvg xs (fun w => q^w) :=
      bernAvg_mono xs hx _ _ (fun w => natural_hinge_pow hq k w hk)
    _ = _ := bernAvg_pow xs q

private theorem geom_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (N : ℕ) :
    (∑ v ∈ range N, r^v) ≤ 1/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr')).2
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hr _)

theorem egfTerm_succ (x : ℝ) (k : ℕ) :
    egfTerm x (k+1) = egfTerm x k * (x / ((k+1 : ℕ) : ℝ)) := by
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk : (((k+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  unfold egfTerm
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hf, hk]

theorem egfTerm_shift_le {x : ℝ} (hx : 0 ≤ x) (k j : ℕ) :
    egfTerm x (k+j) ≤ egfTerm x k * (x / ((k+1 : ℕ) : ℝ))^j := by
  have hpos : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
  have hdiv0 : 0 ≤ x / ((k+1 : ℕ) : ℝ) := div_nonneg hx hpos.le
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, egfTerm_succ, pow_succ]
    have hpos' : (0 : ℝ) < ((k+j+1 : ℕ) : ℝ) := by positivity
    have hd : (x / ((k+j+1 : ℕ) : ℝ)) ≤ (x / ((k+1 : ℕ) : ℝ)) := by
      apply (div_le_div_iff₀ hpos' hpos).2
      apply mul_le_mul_of_nonneg_left _ hx
      exact_mod_cast (show k+1 ≤ k+j+1 by omega)
    calc
      egfTerm x (k+j) * (x / ((k+j+1 : ℕ) : ℝ))
          ≤ egfTerm x (k+j) * (x / ((k+1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hd (by unfold egfTerm; positivity)
      _ ≤ (egfTerm x k * (x / ((k+1 : ℕ) : ℝ))^j) * (x / ((k+1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right ih hdiv0
      _ = _ := by ring

/-- The remainder from term k onward is bounded without any infinite series. -/
theorem egf_geometric_bound {x : ℝ} (hx : 0 ≤ x) (k D : ℕ)
    (hsmall : x / ((k+1 : ℕ) : ℝ) < 1) :
    egf D x ≤ egf k x + egfTerm x k / (1 - x / ((k+1 : ℕ) : ℝ)) := by
  let r : ℝ := x / ((k+1 : ℕ) : ℝ)
  change egf D x ≤ egf k x + egfTerm x k / (1 - r)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have htk : 0 ≤ egfTerm x k := by unfold egfTerm; positivity
  calc
    egf D x ≤ egf (k+D) x := by
      unfold egf
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (by intros; unfold egfTerm; positivity)
    _ = egf k x + ∑ j ∈ range D, egfTerm x (k+j) := by simp only [egf, Finset.sum_range_add]
    _ ≤ egf k x + ∑ j ∈ range D, egfTerm x k * r^j := by
      exact add_le_add (le_refl _) (Finset.sum_le_sum (fun j _ => egfTerm_shift_le hx k j))
    _ = egf k x + egfTerm x k * (∑ j ∈ range D, r^j) := by rw [Finset.mul_sum]
    _ ≤ egf k x + egfTerm x k * (1/(1-r)) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (geom_bound hr hsmall D) htk)
    _ = _ := by ring

theorem h6_egf_base_cap (D : ℕ) : egf D (5125/2048 : ℝ) < 49/4 := by
  refine lt_of_le_of_lt (egf_geometric_bound (by norm_num) 11 D (by norm_num)) ?_
  norm_num [egf, egfTerm, Finset.sum_range_succ, Nat.factorial_succ]

/-- The complete group budget for any finite set of the initial scales. -/
theorem dyadic_tail_partial {Z W C D : ℝ}
    (hZ : 0 ≤ Z) (hZ' : Z < 1) (hW : 0 ≤ W) (hW' : 2*W < 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (m N : ℕ) :
    (∑ v ∈ range N, (C*Z^((2 : ℕ)^v) +
      D*((m*(2 : ℕ)^v+1 : ℕ) : ℝ)*W^((2 : ℕ)^v)))
      ≤ C*Z/(1-Z) + D*((m : ℝ)+1)*W/(1-2*W) := by
  have hW1 : W ≤ 1 := by linarith
  have hcoef0 : 0 ≤ D*((m : ℝ)+1)*W := by positivity
  have hCZ : 0 ≤ C*Z := mul_nonneg hC hZ
  have hb (v : ℕ) :
      C*Z^((2 : ℕ)^v) + D*((m*(2 : ℕ)^v+1 : ℕ) : ℝ)*W^((2 : ℕ)^v) ≤
      (C*Z)*Z^v + (D*((m : ℝ)+1)*W)*(2*W)^v := by
    have hv := one_le_dyadic v
    have hr : C*Z^((2 : ℕ)^v) ≤ (C*Z)*Z^v := by
      calc
        C*Z^((2 : ℕ)^v) ≤ C*Z^(v+1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hZ hZ'.le hv) hC
        _ = (C*Z)*Z^v := by rw [pow_succ]; ring
    have h2vNat : 1 ≤ (2 : ℕ)^v := by omega
    have h2v : (1 : ℝ) ≤ ((2 : ℝ)^v) := by exact_mod_cast h2vNat
    have hcoef : (((m*(2 : ℕ)^v+1 : ℕ) : ℝ)) ≤ ((m : ℝ)+1)*((2 : ℝ)^v) := by
      push_cast
      rw [add_mul, one_mul]
      exact add_le_add (le_refl _) h2v
    have hsmall :
        D*((m*(2 : ℕ)^v+1 : ℕ) : ℝ)*W^((2 : ℕ)^v) ≤
          (D*((m : ℝ)+1)*W)*(2*W)^v := by
      calc
        D*((m*(2 : ℕ)^v+1 : ℕ) : ℝ)*W^((2 : ℕ)^v)
            ≤ (D*(((m : ℝ)+1)*(2 : ℝ)^v))*W^(v+1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcoef hD)
            (pow_le_pow_of_le_one hW hW1 hv) (pow_nonneg hW _) (by positivity)
        _ = (D*((m : ℝ)+1)*W)*(2*W)^v := by
          rw [mul_pow, pow_succ W]; ring
    exact add_le_add hr hsmall
  calc
    _ ≤ ∑ v ∈ range N, ((C*Z)*Z^v + (D*((m : ℝ)+1)*W)*(2*W)^v) :=
      Finset.sum_le_sum (fun v _ => hb v)
    _ = C*Z*(∑ v ∈ range N, Z^v) +
        (D*((m : ℝ)+1)*W)*(∑ v ∈ range N, (2*W)^v) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ C*Z*(1/(1-Z)) + (D*((m : ℝ)+1)*W)*(1/(1-2*W)) :=
      add_le_add (mul_le_mul_of_nonneg_left (geom_bound hZ hZ' N) hCZ)
        (mul_le_mul_of_nonneg_left (geom_bound (by positivity) hW' N) hcoef0)
    _ = _ := by ring

end
end Erdos708.H6RationalAnalytic

#print axioms Erdos708.H6RationalAnalytic.missProd_grid
#print axioms Erdos708.H6RationalAnalytic.bernAvg_hinge
#print axioms Erdos708.H6RationalAnalytic.bernAvg_pow
#print axioms Erdos708.H6RationalAnalytic.bernAvg_choose
#print axioms Erdos708.H6RationalAnalytic.all_order_cube_floor
#print axioms Erdos708.H6RationalAnalytic.bernAvg_hinge_product
#print axioms Erdos708.H6RationalAnalytic.egf_nat_mul_le
#print axioms Erdos708.H6RationalAnalytic.h6_egf_base_cap
#print axioms Erdos708.H6RationalAnalytic.dyadic_tail_partial
