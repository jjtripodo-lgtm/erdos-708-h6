module

public import H6RealRound
public import GridBridge
public import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section


namespace Erdos708.H6RealRound

open H6Finite

noncomputable def realLabel (x : ℝ) : DyadicLabel := by
  classical
  exact if h : 0 < x then ⟨mantissa x h, scale x h⟩ else ⟨0,0⟩

theorem label_valid {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (realLabel x).valid := by
  classical
  have hb := mantissa_bounds x hx hx1
  unfold realLabel
  rw [dite_eq_left hx]
  have hj : mantissa x hx ≤ 31 := by omega
  exact ⟨hb.1, hj, hb.2.2⟩

theorem label_cast {x : ℝ} (hx : 0 < x) : (((realLabel x).value : ℚ) : ℝ) = round x := by
  classical
  unfold realLabel round
  rw [dite_eq_left hx, dite_eq_left hx]
  simp [DyadicLabel.value, roundPositive]

theorem sum_label_cast (xs : List ℝ) (hx : ∀ y ∈ xs, 0 < y) :
    (((xs.map fun y => (realLabel y).value).sum : ℚ) : ℝ) =
      (xs.map round).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hy : 0 < y := hx y (by simp)
    have hys : ∀ a ∈ ys, 0 < a := fun a ha => hx a (by simp [ha])
    simp [label_cast hy, ih hys]

/-- On literal rounded values of an actual ordered positive real prefix
    and terminal, route to an actual checked band and cell. This proves the
    real-to-Rat digit and carrier-data adapter, not the pointwise bin bound. -/
theorem real_carrier_packet (x : ℝ) (xs : List ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hcut : (1:ℝ)/32 ≤ round x)
    (horder : ∀ y ∈ xs, x ≤ y ∧ y ≤ 1)
    (hprev : (xs.map round).sum ≤ 1)
    (hcross : 1 < (xs.map round).sum + round x) :
    let t := realLabel x
    let ls := xs.map realLabel
    ∃ (b : Band) (d : Nat) (cells : List Cell) (c : Cell),
      b ∈ [band0,band1,band2,band3,band4] ∧ bandCheck b = true ∧
      (1:Rat)/32 ≤ bandLower b ∧ bandLower b ≤ t.value ∧
      (t.value < 2*bandLower b ∨ bandLower b = (1:Rat)/2 ∧ t.value=1) ∧
      c ∈ cells ∧ c.w = (ls.map DyadicLabel.coin).sum ∧
      xs.length+1 ≤ heightAt d c.w ∧ cellCheck primes b t.coin d c = true := by
  classical
  have hpos : ∀ y ∈ xs, 0 < y := fun y hy => hx.trans_le (horder y hy).1
  have hreal := label_cast hx
  have hs := sum_label_cast xs hpos
  have hcut' : (1:ℚ)/32 ≤ (realLabel x).value := by
    have hr : (((1:ℚ)/32 : ℚ) : ℝ) ≤ (((realLabel x).value : ℚ) : ℝ) := by
      simpa only [hreal, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcut
    exact_mod_cast hr
  have hm : ∀ l ∈ xs.map realLabel, l.valid := by
    intro l hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    exact label_valid (hpos y hy) (horder y hy).2
  have hmin : ∀ l ∈ xs.map realLabel, (realLabel x).value ≤ l.value := by
    intro l hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    have hle := mono hx.le (horder y hy).2 (horder y hy).1
    have hc : (((realLabel x).value : ℚ) : ℝ) ≤ (((realLabel y).value : ℚ) : ℝ) := by
      simpa only [hreal, label_cast (hpos y hy)] using hle
    exact_mod_cast hc
  have hs' : (((xs.map realLabel).map DyadicLabel.value).sum : ℚ) = (xs.map fun y => (realLabel y).value).sum := by
    simp [Function.comp_def]
  have hpr : ((xs.map realLabel).map DyadicLabel.value).sum ≤ 1 := by
    rw [hs']
    have hh : (((xs.map fun y => (realLabel y).value).sum : ℚ) : ℝ) ≤ (1 : ℝ) := by
      simpa only [hs] using hprev
    exact_mod_cast hh
  have hcr : 1 < ((xs.map realLabel).map DyadicLabel.value).sum + (realLabel x).value := by
    rw [hs']
    have hh : (1 : ℝ) < (((xs.map fun y => (realLabel y).value).sum : ℚ) : ℝ)
        + (((realLabel x).value : ℚ) : ℝ) := by
      simpa only [hs, hreal] using hcross
    exact_mod_cast hh
  simpa only [List.length_map] using
    (finite_carrier_in_actual_band (realLabel x) (xs.map realLabel)
      (label_valid hx hx1) hcut' hm hmin hpr hcr)

end Erdos708.H6RealRound

#print axioms Erdos708.H6RealRound.label_valid
#print axioms Erdos708.H6RealRound.label_cast
#print axioms Erdos708.H6RealRound.sum_label_cast
#print axioms Erdos708.H6RealRound.real_carrier_packet
