module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section


namespace Erdos708.H6RealRound

private theorem twoPow_pos (d : ℕ) : 0 < (2 : ℝ)^d :=
  pow_pos (by norm_num) d

theorem scale_exists (x : ℝ) (hx : 0 < x) : ∃ d : ℕ, 16 ≤ x * (2 : ℝ)^d := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (16 / x) (show (1 : ℝ) < 2 by norm_num)
  have hd' := (div_lt_iff₀ hx).mp hd
  exact ⟨d, by simpa [mul_comm] using hd'.le⟩

noncomputable def scale (x : ℝ) (hx : 0 < x) : ℕ := by
  classical
  exact Nat.find (scale_exists x hx)

theorem scale_spec (x : ℝ) (hx : 0 < x) : 16 ≤ x * (2 : ℝ)^scale x hx := by
  classical
  unfold scale
  exact Nat.find_spec (scale_exists x hx)

theorem scale_min (x : ℝ) (hx : 0 < x) {d : ℕ} (hd : d < scale x hx) :
    x * (2 : ℝ)^d < 16 := by
  classical
  unfold scale at hd
  exact lt_of_not_ge (Nat.find_min (scale_exists x hx) hd)

theorem scale_le (x : ℝ) (hx : 0 < x) {d : ℕ} (hd : 16 ≤ x * (2 : ℝ)^d) :
    scale x hx ≤ d := by
  classical
  unfold scale
  exact Nat.find_min' (scale_exists x hx) hd

theorem scale_upper (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * (2 : ℝ)^scale x hx0 < 32 := by
  generalize hd : scale x hx0 = d
  cases d with
  | zero => simpa using (show x < 32 by linarith)
  | succ d =>
    have hmin : d < scale x hx0 := by rw [hd]; omega
    have hp := scale_min x hx0 hmin
    rw [pow_succ]
    linarith only [hp]

noncomputable def mantissa (x : ℝ) (hx : 0 < x) : ℕ :=
  Nat.floor (x * (2 : ℝ)^scale x hx)

noncomputable def roundPositive (x : ℝ) (hx : 0 < x) : ℝ :=
  (mantissa x hx : ℝ) / (2 : ℝ)^scale x hx

theorem mantissa_bounds (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    16 ≤ mantissa x hx0 ∧ mantissa x hx0 < 32 ∧ mantissa x hx0 ≤ 2^scale x hx0 := by
  have hxp := twoPow_pos (scale x hx0)
  have hsc := scale_spec x hx0
  have hnon : 0 ≤ x * (2 : ℝ)^scale x hx0 := mul_nonneg hx0.le hxp.le
  refine ⟨?_, ?_, ?_⟩
  · unfold mantissa
    exact Nat.le_floor (by simpa using hsc)
  · unfold mantissa
    exact (Nat.floor_lt hnon).2 (by simpa using scale_upper x hx0 hx1)
  · have hj := Nat.floor_le hnon
    change (mantissa x hx0 : ℝ) ≤ x * (2 : ℝ)^scale x hx0 at hj
    have hm : (mantissa x hx0 : ℝ) ≤ (2 : ℝ)^scale x hx0 := by
      calc
        (mantissa x hx0 : ℝ) ≤ x * (2 : ℝ)^scale x hx0 := hj
        _ ≤ 1 * (2 : ℝ)^scale x hx0 := mul_le_mul_of_nonneg_right hx1 hxp.le
        _ = _ := one_mul _
    exact_mod_cast hm

theorem positive_bounds (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (16 / 17 : ℝ)*x ≤ roundPositive x hx0 ∧ roundPositive x hx0 ≤ x := by
  have hxp := twoPow_pos (scale x hx0)
  have hnon : 0 ≤ x * (2 : ℝ)^scale x hx0 := mul_nonneg hx0.le hxp.le
  have h16 : (16 : ℝ) ≤ (mantissa x hx0 : ℝ) := by
    exact_mod_cast (mantissa_bounds x hx0 hx1).1
  have hf := Nat.lt_floor_add_one (x * (2 : ℝ)^scale x hx0)
  change x * (2 : ℝ)^scale x hx0 < (mantissa x hx0 : ℝ) + 1 at hf
  have hlow : (16 / 17 : ℝ)*(x * (2 : ℝ)^scale x hx0) ≤
      (mantissa x hx0 : ℝ) := by linarith only [h16, hf]
  unfold roundPositive
  exact ⟨(le_div_iff₀ hxp).2 (by simpa only [mul_assoc] using hlow),
         (div_le_iff₀ hxp).2 (Nat.floor_le hnon)⟩

theorem positive_mono {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy1 : y ≤ 1) (hxy : x ≤ y) : roundPositive x hx ≤ roundPositive y hy := by
  have hr := scale_spec x hx
  have hp := twoPow_pos (scale x hx)
  have hsc := scale_le y hy (hr.trans (mul_le_mul_of_nonneg_right hxy hp.le))
  rcases lt_or_eq_of_le hsc with hlt | heq
  · have hcut := scale_min x hx hlt
    have hpy := twoPow_pos (scale y hy)
    have hxlt : x < (16 : ℝ) / (2 : ℝ)^scale y hy := (lt_div_iff₀ hpy).2 hcut
    have h16 : (16 : ℝ) ≤ (mantissa y hy : ℝ) := by
      exact_mod_cast (mantissa_bounds y hy hy1).1
    have hdown := (positive_bounds x hx (hxy.trans hy1)).2
    exact hdown.trans (hxlt.le.trans (div_le_div_of_nonneg_right h16 hpy.le))
  · unfold roundPositive mantissa
    rw [heq]
    have hc := Nat.floor_mono (mul_le_mul_of_nonneg_right hxy hp.le)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hp.le

noncomputable def round (x : ℝ) : ℝ := by
  classical
  exact if h : 0 < x then roundPositive x h else 0

theorem bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (16 / 17 : ℝ)*x ≤ round x ∧ round x ≤ x := by
  classical
  rcases eq_or_lt_of_le hx0 with he | hp
  · simp [← he, round]
  · simpa [round, hp] using positive_bounds x hp hx1

theorem mono {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    round x ≤ round y := by
  classical
  rcases eq_or_lt_of_le hx with he | hp
  · have : 0 ≤ round y := by
      have hy0 := hx.trans hxy
      exact (mul_nonneg (by norm_num) hy0).trans (bounds hy0 hy).1
    simpa [← he, round] using this
  · have hp' := hp.trans_le hxy
    simpa [round, hp, hp'] using positive_mono hp hp' hy hxy

theorem alphabet {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ j d : ℕ, 16 ≤ j ∧ j ≤ 31 ∧ j ≤ 2^d ∧ round x = (j : ℝ) / (2 : ℝ)^d := by
  classical
  have h := mantissa_bounds x hx hx1
  exact ⟨mantissa x hx, scale x hx, h.1, by omega, h.2.2,
    by simp [round, hx, roundPositive]⟩

theorem positive {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : 0 < round x := by
  exact (mul_pos (by norm_num) hx).trans_le (bounds hx.le hx1).1

end Erdos708.H6RealRound

#print axioms Erdos708.H6RealRound.scale_min
#print axioms Erdos708.H6RealRound.mantissa_bounds
#print axioms Erdos708.H6RealRound.bounds
#print axioms Erdos708.H6RealRound.mono

#print axioms Erdos708.H6RealRound.alphabet
#print axioms Erdos708.H6RealRound.positive
