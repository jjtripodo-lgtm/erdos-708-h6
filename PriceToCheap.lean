module

public import CheapFractional
public import TopSubset

@[expose] public section


/-! Verified price-to-feasibility integration: threshold and total
score tests on literal columns produce a capped feasible real vector.
No physical rounding, matching, or original source partition is redone. -/

open scoped BigOperators
open Finset

namespace Erdos708.H6

variable {R X : Type*} [Fintype R] [Fintype X] [DecidableEq X]

def siteScore (V : R → X → ℝ) (z : R → ℝ) (x : X) : ℝ :=
  ∑ p, z p * V p x

lemma price_eq_sum_sites (V : R → X → ℝ) (z : R → ℝ) (w : X → ℝ) :
    price z (rowMass V w) = ∑ x, siteScore V z x * w x := by
  unfold price rowMass siteScore
  calc
    (∑ p, z p * ∑ x, V p x*w x) = ∑ p, ∑ x, z p*(V p x*w x) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
    _ = ∑ x, ∑ p, z p*(V p x*w x) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.sum_mul,mul_assoc]

lemma sum_indicator_real (S : Finset X) (f : X → ℝ) :
    (∑ x, if x ∈ S then f x else 0) = ∑ x ∈ S, f x := by
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter (fun x => x ∈ S)) = S := by
    ext x
    simp
  rw [h]

/-- The signed price gates expected from the true H6 cap-to-additive
proof. The theorem handles the zero score boundary through the total
mass property rather than dividing by zero. -/
theorem exists_capped_fractional_of_thresholds
    (V : R → X → ℝ) (D : R → ℝ) (k : ℕ)
    (hV : ∀ p x, 0 ≤ V p x)
    (h0 : k=0 → ∀ p, D p=0)
    (hmass : ∀ z : R → ℝ, (∀ p, 0 ≤ z p) →
      price z D ≤ ∑ x, siteScore V z x)
    (hth : ∀ z : R → ℝ, (∀ p, 0 ≤ z p) →
      ∀ lambda : ℝ, 0 < lambda →
      price z D ≤ (k : ℝ)*lambda + ∑ x, max (siteScore V z x-lambda) 0) :
    ∃ w ∈ hostBox (X:=X) (k : ℝ), ∀ p, D p ≤ rowMass V w p := by
  apply exists_capped_fractional_of_prices V D (k : ℝ) (Nat.cast_nonneg _)
  intro z hz
  have hscore (x : X) : 0 ≤ siteScore V z x :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hz p) (hV p x)
  have hk0 : k=0 → price z D≤0 := by
    intro he
    unfold price
    simp [h0 he]
  obtain ⟨S,_,hcard,hpay⟩ := exists_literal_score_payment (Finset.univ : Finset X)
    (siteScore V z) (price z D) k (fun x _ => hscore x)
    hk0 (hmass z hz) (hth z hz)
  let w (x : X) : ℝ := if x ∈ S then 1 else 0
  refine ⟨w, ?_, ?_⟩
  · refine ⟨fun x => ?_, ?_⟩
    · by_cases hx : x ∈ S <;> simp [w,hx]
    · unfold w
      rw [sum_indicator_real]
      simpa [nsmul_eq_mul] using (show (S.card : ℝ) ≤ k by exact_mod_cast hcard)
  · rw [price_eq_sum_sites]
    have he : (∑ x, siteScore V z x * w x) =
        (∑ x, if x ∈ S then siteScore V z x else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ S <;> simp [w,hx]
    rw [he,sum_indicator_real]
    exact hpay

end Erdos708.H6

#print axioms Erdos708.H6.exists_capped_fractional_of_thresholds
