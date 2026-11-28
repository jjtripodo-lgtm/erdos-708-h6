module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! The H6 common draw for a fixed nonzero site and terminal band.
The finite coordinate type is all supported prime bases, not a carrier-dependent
subset. Ineligible bits are summed out; carriers need not have independent events. -/

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace Erdos708.H6Bernoulli

universe u

variable {I : Type u} [Fintype I] [DecidableEq I]

def bitMass (p : ℝ) (v : Bool) : ℝ := if v then p else 1-p

noncomputable def law (p : I → ℝ) (ω : I → Bool) : ℝ :=
  ∏ i, bitMass (p i) (ω i)

noncomputable def probability (p : I → ℝ) (E : (I → Bool) → Prop) : ℝ := by
  classical
  exact ∑ ω, if E ω then law p ω else 0

private theorem sum_bool (g : Bool → ℝ) :
    (∑ v, g v) = g false + g true := by
  have hb : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [hb, Finset.sum_insert]
  · simp
  · decide

theorem law_nonnegative (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ω : I → Bool) :
    0 ≤ law p ω := by
  apply Finset.prod_nonneg
  intro i hi
  unfold bitMass
  split
  · exact hp i
  · exact sub_nonneg.mpr (hp1 i)

theorem law_normalized (p : I → ℝ) : (∑ ω, law p ω) = 1 := by
  unfold law
  rw [← Fintype.prod_sum]
  calc
    _ = ∏ _i : I, (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [sum_bool]
      simp [bitMass]
    _ = 1 := by simp

def forces (P N : Finset I) (ω : I → Bool) : Prop :=
  ∀ i, (i ∈ P → ω i = true) ∧ (i ∈ N → ω i = false)

def gated (p : I → ℝ) (P N : Finset I) (i : I) (v : Bool) : ℝ :=
  if i ∈ P then (if v then p i else 0)
  else if i ∈ N then (if v then 0 else 1-p i)
  else bitMass (p i) v

private theorem prod_gated (p : I → ℝ) (P N : Finset I) (hPN : Disjoint P N) (ω : I → Bool) :
    (∏ i, gated p P N i (ω i)) =
      (by classical exact if forces P N ω then law p ω else 0) := by
  classical
  by_cases h : forces P N ω
  · simp only [h, ite_true]
    unfold law
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hp : i ∈ P
    · simp [gated, bitMass, hp, (h i).1 hp]
    · by_cases hn : i ∈ N
      · simp [gated, bitMass, hp, hn, (h i).2 hn]
      · simp [gated, hp, hn]
  · simp only [h, ite_false]
    change ¬ (∀ i, (i ∈ P → ω i = true) ∧ (i ∈ N → ω i = false)) at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hp : i ∈ P
    · have hn := Finset.disjoint_left.mp hPN hp
      cases hv : ω i
      · simp [gated, hp]
      · exact (hi ⟨fun _ => hv, fun hh => (hn hh).elim⟩).elim
    · by_cases hn : i ∈ N
      · cases hv : ω i
        · exact (hi ⟨fun hh => (hp hh).elim, fun _ => hv⟩).elim
        · simp [gated, hp, hn]
      · exact (hi ⟨fun hh => (hp hh).elim, fun hh => (hn hh).elim⟩).elim

theorem probability_forces (p : I → ℝ) (P N : Finset I) (hPN : Disjoint P N) :
    probability p (forces P N) =
      (∏ i ∈ P, p i) * (∏ i ∈ N, (1-p i)) := by
  classical
  unfold probability
  calc
    _ = ∑ ω : I → Bool, ∏ i, gated p P N i (ω i) := by
      apply Finset.sum_congr rfl
      intro ω hω
      exact (prod_gated p P N hPN ω).symm
    _ = ∏ i, ∑ v, gated p P N i v := (Fintype.prod_sum _).symm
    _ = ∏ i, ((if i ∈ P then p i else 1) * (if i ∈ N then 1-p i else 1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [sum_bool]
      by_cases hp : i ∈ P
      · have hn := Finset.disjoint_left.mp hPN hp
        simp [gated, hp, hn]
      · by_cases hn : i ∈ N
        · simp [gated, hp, hn]
        · simp [gated, hp, hn, bitMass]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem]; simp

def carrierEvent (C Q : Finset I) (ω : I → Bool) : Prop :=
  ∀ i, i ∈ C ↔ (ω i = true ∧ i ∈ Q)

/-- This is literally antitone Matches with the selected predicate of a
single bit vector, not an event on a carrier-dependent sample space. -/
theorem carrierEvent_iff_forces (C Q : Finset I) (hCQ : C ⊆ Q) (ω : I → Bool) :
    carrierEvent C Q ω ↔ forces C (Q \ C) ω := by
  constructor
  · intro h i
    constructor
    · exact fun hi => ((h i).mp hi).1
    · intro hi
      obtain ⟨hq,hc⟩ := Finset.mem_sdiff.mp hi
      cases hv : ω i
      · rfl
      · exact (hc ((h i).mpr ⟨hv,hq⟩)).elim
  · intro h i
    constructor
    · exact fun hi => ⟨(h i).1 hi,hCQ hi⟩
    · rintro ⟨hv,hq⟩
      by_contra hc
      have hf := (h i).2 (Finset.mem_sdiff.mpr ⟨hq,hc⟩)
      simp [hv] at hf

theorem carrierEvent_probability (p : I → ℝ) (C Q : Finset I) (hCQ : C ⊆ Q) :
    probability p (carrierEvent C Q) =
      (∏ i ∈ C, p i) * (∏ i ∈ Q \ C, (1-p i)) := by
  have hd : Disjoint C (Q \ C) := Finset.disjoint_left.mpr fun {_} hi hn =>
    (Finset.mem_sdiff.mp hn).2 hi
  rw [← probability_forces p C (Q \ C) hd]
  congr 1
  funext ω
  exact propext (carrierEvent_iff_forces C Q hCQ ω)

noncomputable def bandProb (α b : ℝ) (weight : I → ℝ) (i : I) : ℝ :=
  α * min (weight i / b) 1

theorem bandProb_nonnegative {α b : ℝ} (ha : 0 ≤ α) (hb : 0 < b)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) (i : I) :
    0 ≤ bandProb α b weight i := by
  exact mul_nonneg ha (le_min (div_nonneg (hw i) hb.le) zero_le_one)

theorem bandProb_le_alpha {α b : ℝ} (ha : 0 ≤ α) (weight : I → ℝ) (i : I) :
    bandProb α b weight i ≤ α := by
  unfold bandProb
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_right (weight i / b) 1) ha

theorem bandLaw_nonnegative {α b : ℝ} (ha : 0 ≤ α) (ha1 : α ≤ 1) (hb : 0 < b)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) (ω : I → Bool) :
    0 ≤ law (bandProb α b weight) ω :=
  law_nonnegative _ (bandProb_nonnegative ha hb weight hw)
    (fun i => (bandProb_le_alpha ha weight i).trans ha1) ω

theorem bandCarrierEvent_probability {α b : ℝ} (hb : 0 < b)
    (weight : I → ℝ) (C Q : Finset I) (hCQ : C ⊆ Q)
    (hCb : ∀ i ∈ C, b ≤ weight i) :
    probability (bandProb α b weight) (carrierEvent C Q) =
      α^C.card * (∏ i ∈ Q \ C, (1-α * min (weight i / b) 1)) := by
  rw [carrierEvent_probability _ C Q hCQ]
  have hfull : (∏ i ∈ C, bandProb α b weight i) = α^C.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have he : 1 ≤ weight i / b := (le_div_iff₀ hb).mpr (by simpa using hCb i hi)
    simp [bandProb, min_eq_right he]
  rw [hfull]
  rfl

/-- The kept eligible bits, and only those bits, must be the carrier. -/
theorem carrierEvent_iff_filter_eq (C Q : Finset I) (ω : I → Bool) :
    carrierEvent C Q ω ↔ Q.filter (fun i => ω i = true) = C := by
  constructor
  · intro h
    ext i
    exact (Finset.mem_filter.trans and_comm).trans (h i).symm
  · intro h i
    rw [← h, Finset.mem_filter, and_comm]

theorem bandCarrierEvent_probability_pos {α b : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hb : 0 < b) (weight : I → ℝ) (C Q : Finset I) (hCQ : C ⊆ Q)
    (hCb : ∀ i ∈ C, b ≤ weight i) :
    0 < probability (bandProb α b weight) (carrierEvent C Q) := by
  rw [carrierEvent_probability _ C Q hCQ]
  apply mul_pos
  · apply Finset.prod_pos
    intro i hi
    have he : 1 ≤ weight i / b := (le_div_iff₀ hb).mpr (by simpa using hCb i hi)
    simpa [bandProb, min_eq_right he] using ha
  · apply Finset.prod_pos
    intro i hi
    exact sub_pos.mpr ((bandProb_le_alpha ha.le weight i).trans_lt ha1)

end Erdos708.H6Bernoulli

#print axioms Erdos708.H6Bernoulli.law_nonnegative
#print axioms Erdos708.H6Bernoulli.law_normalized
#print axioms Erdos708.H6Bernoulli.probability_forces
#print axioms Erdos708.H6Bernoulli.carrierEvent_iff_forces
#print axioms Erdos708.H6Bernoulli.carrierEvent_probability
#print axioms Erdos708.H6Bernoulli.bandLaw_nonnegative
#print axioms Erdos708.H6Bernoulli.bandCarrierEvent_probability
#print axioms Erdos708.H6Bernoulli.carrierEvent_iff_filter_eq
#print axioms Erdos708.H6Bernoulli.bandCarrierEvent_probability_pos
