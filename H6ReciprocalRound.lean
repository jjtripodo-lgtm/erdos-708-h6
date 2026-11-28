module

public import H6RealRound
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Erdos708.H6ReciprocalRound

def incMass (f w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => incMass f w n + (f (n+1)-f n) * w n

def dropMass (f w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => dropMass f w n + f (n+1) * (w n - w (n+1))

theorem summation_by_parts (f w : ℕ → ℝ) (n : ℕ) :
    incMass f w (n+1) = dropMass f w n + f (n+1)*w n - f 0*w 0 := by
  induction n with
  | zero => simp only [incMass, dropMass]; ring
  | succ n ih =>
    rw [incMass, ih, dropMass]
    ring

theorem dropMass_mono (f g w : ℕ → ℝ) (n : ℕ)
    (hfg : ∀ i, f i ≤ g i) (hw : Antitone w) :
    dropMass f w n ≤ dropMass g w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact add_le_add ih (mul_le_mul_of_nonneg_right (hfg (n+1))
      (sub_nonneg.mpr (hw (by omega))))

theorem incMass_mono (f g w : ℕ → ℝ) (n : ℕ)
    (h0 : f 0 = g 0) (hfg : ∀ i, f i ≤ g i)
    (hw0 : ∀ i, 0 ≤ w i) (hw : Antitone w) :
    incMass f w n ≤ incMass g w n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [summation_by_parts,summation_by_parts,h0]
    exact sub_le_sub_right (add_le_add (dropMass_mono f g w n hfg hw)
      (mul_le_mul_of_nonneg_right (hfg (n+1)) (hw0 n))) _

noncomputable def reciprocalWeights (p : ℕ) (n : ℕ) : ℝ :=
  ((p : ℝ)^(n+1))⁻¹

theorem reciprocalWeights_nonneg (p : ℕ) (i : ℕ) : 0 ≤ reciprocalWeights p i := by
  have hp0 : 0 ≤ (p : ℝ) := by exact_mod_cast Nat.zero_le p
  exact inv_nonneg.mpr (pow_nonneg hp0 (i+1))

theorem reciprocalWeights_anti {p : ℕ} (hp : 1 ≤ p) : Antitone (reciprocalWeights p) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by norm_num) hp1
  intro a b hab
  exact inv_anti₀ (pow_pos hp0 (a+1)) (pow_le_pow_right₀ hp1 (by omega))

/-- Down-rounding an actual bounded real valuation trajectory cannot increase
    its reciprocal-weighted increment mass. No rational approximation. -/
theorem round_mass_le {p : ℕ} (hp : 1 ≤ p) (f : ℕ → ℝ)
    (hf0 : f 0 = 0) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n : ℕ) :
    incMass (Erdos708.H6RealRound.round ∘ f) (reciprocalWeights p) n ≤
      incMass f (reciprocalWeights p) n := by
  have h0 : (Erdos708.H6RealRound.round ∘ f) 0 = f 0 := by
    rw [Function.comp_apply,hf0]
    exact le_antisymm (Erdos708.H6RealRound.bounds (le_refl 0) (by norm_num)).2
      (by simpa using (Erdos708.H6RealRound.bounds (le_refl 0) (by norm_num)).1)
  exact incMass_mono _ _ _ _ h0
    (fun i => (Erdos708.H6RealRound.bounds (hf i).1 (hf i).2).2)
    (reciprocalWeights_nonneg p) (reciprocalWeights_anti hp)

theorem round_trajectory_monotone (f : ℕ → ℝ) (hf : Monotone f)
    (hb : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Monotone (Erdos708.H6RealRound.round ∘ f) := by
  intro i j hij
  exact Erdos708.H6RealRound.mono (hb i).1 (hb j).2 (hf hij)

def mass (xs : List ℝ) : ℝ := xs.sum

theorem pointwise_round_sums (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    (16/17:ℝ)*xs.sum ≤ (xs.map Erdos708.H6RealRound.round).sum ∧
    (xs.map Erdos708.H6RealRound.round).sum ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hxx := hx x (by simp)
    have h1 := Erdos708.H6RealRound.bounds hxx.1 hxx.2
    have h2 := ih (fun q hq => hx q (by simp [hq]))
    simp only [List.sum_cons,List.map_cons,mul_add]
    exact ⟨by linarith only [h1.1,h2.1], by linarith only [h1.2,h2.2]⟩

theorem round_source_target_hinges (xs : List ℝ)
    (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    (16/17:ℝ)*max (xs.sum-6) 0 ≤
       max ((xs.map Erdos708.H6RealRound.round).sum-(96/17:ℝ)) 0 ∧
    max ((xs.map Erdos708.H6RealRound.round).sum-1) 0 ≤ max (xs.sum-1) 0 := by
  obtain ⟨hl,hu⟩ := pointwise_round_sums xs hx
  refine ⟨?_, max_le_max (sub_le_sub_right hu _) le_rfl⟩
  rcases le_or_gt xs.sum 6 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
    exact le_max_right _ _
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    exact (show (16/17:ℝ)*(xs.sum-6) ≤
      (xs.map Erdos708.H6RealRound.round).sum-(96/17:ℝ) by linarith only [hl]).trans
      (le_max_left _ _)

end Erdos708.H6ReciprocalRound

#print axioms Erdos708.H6ReciprocalRound.summation_by_parts
#print axioms Erdos708.H6ReciprocalRound.round_mass_le
#print axioms Erdos708.H6ReciprocalRound.round_trajectory_monotone
#print axioms Erdos708.H6ReciprocalRound.round_source_target_hinges
