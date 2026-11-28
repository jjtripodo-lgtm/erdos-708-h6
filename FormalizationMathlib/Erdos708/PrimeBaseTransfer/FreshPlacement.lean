module

public import FormalizationMathlib.Erdos708.IntervalCapacity

@[expose] public section


/-!
# Fresh physical sites after an occupied cover

An arbitrary occupied finset is charged once. Every new request gets a
separate, unoccupied integer site in the original signed interval.
-/

namespace Erdos708.PrimeBaseTransfer

/-- Uniform availability after deleting occupied sites implies an injective
placement. The occupied set need not arise from any particular algorithm. -/
theorem fresh_matching
    {R X : Type} [Fintype R] [DecidableEq X]
    (occupied : Finset X) (choices : R → Finset X)
    (capacity : ∀ r, occupied.card + Fintype.card R ≤ (choices r).card) :
    ∃ f : R → X, Function.Injective f ∧
      ∀ r, f r ∈ choices r ∧ f r ∉ occupied := by
  classical
  let available (r : R) := choices r \ occupied
  have enough : ∀ r, Fintype.card R ≤ (available r).card := by
    intro r
    have h := Finset.card_le_card_sdiff_add_card (s := choices r) (t := occupied)
    have hc := capacity r
    dsimp [available]
    omega
  have hall : ∀ s : Finset R, s.card ≤ (s.biUnion available).card := by
    intro s
    by_cases hn : s.Nonempty
    · obtain ⟨r, hr⟩ := hn
      exact (Finset.card_le_univ s).trans ((enough r).trans
        (Finset.card_le_card (Finset.subset_biUnion_of_mem available hr)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨f, hi, hm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' available).mp hall
  exact ⟨f, hi, fun r => Finset.mem_sdiff.mp (hm r)⟩

/-- Positive cofactors with H-fold capacity can all be placed away from the
actual occupied set, even when the interval is negative or contains zero. -/
theorem fresh_integer_multiples
    {R : Type} [Fintype R]
    (occupied : Finset Int) (factor : R → Nat) (start M : Int) (H : Nat)
    (positive : ∀ r, 0 < factor r)
    (capacity : ∀ r, (H : Int) * (factor r : Int) ≤ M)
    (budget : occupied.card + Fintype.card R ≤ H) :
    ∃ f : R → Int, Function.Injective f ∧
      ∀ r, start ≤ f r ∧ f r < start + M ∧
        (factor r : Int) ∣ f r ∧ f r ∉ occupied := by
  classical
  let choices (r : R) := (Finset.Ico start (start + M)).filter
    (fun x => (factor r : Int) ∣ x)
  have enough : ∀ r, occupied.card + Fintype.card R ≤ (choices r).card := by
    intro r
    exact budget.trans (IntervalCapacity.multiples_card_ge start M (factor r) H
      (by exact_mod_cast positive r) (capacity r))
  obtain ⟨f, hi, hm⟩ := fresh_matching occupied choices enough
  refine ⟨f, hi, ?_⟩
  intro r
  have hc := Finset.mem_filter.mp (hm r).1
  have hb := Finset.mem_Ico.mp hc.1
  exact ⟨hb.1, hb.2, hc.2, (hm r).2⟩

#print axioms fresh_matching
#print axioms fresh_integer_multiples

end Erdos708.PrimeBaseTransfer
