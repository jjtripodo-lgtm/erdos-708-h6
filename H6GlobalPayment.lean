module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6GlobalPayment

universe u v w z

theorem sum_assign {X : Type u} {C : Type v} [DecidableEq C]
    (sites : Finset X) (carriers : Finset C) (assign : X → C) (src : X → ℝ)
    (ha : ∀ x ∈ sites, assign x ∈ carriers) :
    (∑ c ∈ carriers, ∑ x ∈ sites, if assign x = c then src x else 0) =
      ∑ x ∈ sites, src x := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  symm
  rw [Finset.sum_eq_single (assign x)]
  · simp
  · intro c hc hn
    simp [Ne.symm hn]
  · exact fun h => False.elim (h (ha x hx))

/-- Integrate true signed payments without discarding negative terms in
    the lower inequality. Discarding can only occur upstream in the
    separately supplied pointwise upper estimates. -/
theorem integrate_signed {X : Type u} {Y : Type w} {C : Type v} [DecidableEq C]
    (sites : Finset X) (targets : Finset Y) (carriers : Finset C)
    (assign : X → C) (src : X → ℝ) (tar : Y → ℝ) (pay : C → Y → ℝ)
    (ha : ∀ x ∈ sites, assign x ∈ carriers)
    (hLower : ∀ c ∈ carriers,
      (∑ x ∈ sites, if assign x = c then src x else 0)/(16/17:ℝ) ≤ ∑ y ∈ targets, pay c y)
    (hUpper : ∀ y ∈ targets, (∑ c ∈ carriers, pay c y) ≤ tar y) :
    (∑ x ∈ sites, src x)/(16/17:ℝ) ≤ ∑ y ∈ targets, tar y := by
  calc
    _ = ∑ c ∈ carriers, (∑ x ∈ sites, if assign x = c then src x else 0)/(16/17:ℝ) := by
          rw [← sum_assign sites carriers assign src ha]
          simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ c ∈ carriers, ∑ y ∈ targets, pay c y := Finset.sum_le_sum hLower
    _ = ∑ y ∈ targets, ∑ c ∈ carriers, pay c y := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hUpper

/-- Any finite disjoint event family within a band can pay at most the
    band budget times the site's target hinge. This only uses the sum
    of actual probabilities, not independence between carrier events. -/
theorem one_band_budget {C : Type v} (carriers : Finset C)
    (pay pr : C → ℝ) (γ target : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ target)
    (hprob : (∑ c ∈ carriers, pr c) ≤ 1)
    (hdom : ∀ c ∈ carriers, pay c ≤ γ*target*pr c) :
    (∑ c ∈ carriers, pay c) ≤ γ*target := by
  calc
    _ ≤ (∑ c ∈ carriers, γ*target*pr c) := Finset.sum_le_sum hdom
    _ = γ*target*(∑ c ∈ carriers, pr c) := (Finset.mul_sum _ _ _).symm
    _ ≤ γ*target*1 := mul_le_mul_of_nonneg_left hprob (mul_nonneg hγ ht)
    _ = _ := mul_one _

theorem integrate_by_band {X : Type u} {Y : Type w} {C : Type v} {B : Type z}
    [DecidableEq C] [DecidableEq B]
    (sites : Finset X) (targets : Finset Y) (carriers : Finset C) (bands : Finset B)
    (assign : X → C) (band : C → B) (src : X → ℝ) (tar : Y → ℝ)
    (pay pr : C → Y → ℝ) (γ : B → ℝ)
    (ha : ∀ x ∈ sites, assign x ∈ carriers)
    (hb : ∀ c ∈ carriers, band c ∈ bands)
    (hγ : ∀ b ∈ bands, 0 ≤ γ b)
    (ht : ∀ y ∈ targets, 0 ≤ tar y)
    (hs : (∑ b ∈ bands, γ b) ≤ 1)
    (hLower : ∀ c ∈ carriers,
       (∑ x ∈ sites, if assign x = c then src x else 0)/(16/17:ℝ) ≤ ∑ y ∈ targets, pay c y)
    (hPr : ∀ b ∈ bands, ∀ y ∈ targets,
      (∑ c ∈ carriers.filter (fun j => band j = b), pr c y) ≤ 1)
    (hDom : ∀ c ∈ carriers, ∀ y ∈ targets, pay c y ≤ γ (band c)*tar y*pr c y) :
    (∑ x ∈ sites, src x)/(16/17:ℝ) ≤ ∑ y ∈ targets, tar y := by
  refine integrate_signed sites targets carriers assign src tar pay ha hLower ?_
  intro y hy
  rw [← sum_assign carriers bands band (fun c => pay c y) hb]
  calc
    _ = ∑ b ∈ bands, ∑ c ∈ carriers.filter (fun j => band j = b), pay c y := by
      apply Finset.sum_congr rfl
      intro b hbb
      rw [Finset.sum_filter]
    _ ≤ ∑ b ∈ bands, γ b*tar y := by
      apply Finset.sum_le_sum
      intro b hbb
      apply one_band_budget _ _ _ _ _ (hγ b hbb) (ht y hy) (hPr b hbb y hy)
      intro c hc
      have hm := Finset.mem_filter.mp hc
      simpa only [hm.2] using hDom c hm.1 y hy
    _ = (∑ b ∈ bands, γ b)*tar y := (Finset.sum_mul _ _ _).symm
    _ ≤ 1*tar y := mul_le_mul_of_nonneg_right hs (ht y hy)
    _ = _ := one_mul _

noncomputable def probability {Ω : Type u} (outcomes : Finset Ω)
    (law : Ω → ℝ) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω ∈ outcomes, if event ω then law ω else 0

theorem disjoint_event_budget {Ω : Type u} {C : Type v}
    (outcomes : Finset Ω) (carriers : Finset C) (law : Ω → ℝ)
    (event : C → Ω → Prop)
    (hn : ∀ ω ∈ outcomes, 0 ≤ law ω)
    (hnorm : (∑ ω ∈ outcomes, law ω) ≤ 1)
    (hd : ∀ ω ∈ outcomes, ∀ c ∈ carriers, ∀ d ∈ carriers, event c ω → event d ω → c=d) :
    (∑ c ∈ carriers, probability outcomes law (event c)) ≤ 1 := by
  classical
  unfold probability
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum ?_).trans hnorm
  intro ω hω
  by_cases hex : ∃ c ∈ carriers, event c ω
  · obtain ⟨c,hc,hEc⟩ := hex
    rw [Finset.sum_eq_single_of_mem c hc]
    · simp [hEc]
    · intro d hdm hne
      have hneg : ¬event d ω := fun h => hne (hd ω hω d hdm c hc h hEc)
      simp [hneg]
  · have hzero : (∑ c ∈ carriers, if event c ω then law ω else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      simp [show ¬event c ω from fun h => hex ⟨c,hc,h⟩]
    rw [hzero]
    exact hn ω hω

end Erdos708.H6GlobalPayment

#print axioms Erdos708.H6GlobalPayment.sum_assign
#print axioms Erdos708.H6GlobalPayment.integrate_signed
#print axioms Erdos708.H6GlobalPayment.one_band_budget
#print axioms Erdos708.H6GlobalPayment.integrate_by_band

#print axioms Erdos708.H6GlobalPayment.disjoint_event_budget
