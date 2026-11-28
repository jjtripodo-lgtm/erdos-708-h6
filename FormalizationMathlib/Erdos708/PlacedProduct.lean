module

public import FormalizationMathlib.Erdos708.BlockRequests
public import FormalizationMathlib.Erdos708.ConflictDegree

@[expose] public section


/-!
# Product cover from the actual placed request domain

The product is taken over request identities before grouping by the finite
image of the placement. The resulting physical-point finset uses each
integer once, preserving repeated prime demands attached to different labels.
-/

namespace Erdos708.PlacedProduct

private theorem finite_coprime_product_dvd
    {R : Type} [DecidableEq R] (s : Finset R) (factor : R → Nat) (point : Nat)
    (coprime : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → Nat.Coprime (factor r) (factor t))
    (divides : ∀ r ∈ s, factor r ∣ point) :
    (∏ r ∈ s, factor r) ∣ point := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s absent ih =>
      rw [Finset.prod_insert absent]
      have hc : Nat.Coprime (factor a) (∏ r ∈ s, factor r) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        exact coprime a (by simp) r (by simp [hr]) (by intro h; subst r; exact absent hr)
      apply hc.mul_dvd_of_dvd_of_dvd (divides a (by simp))
      apply ih
      · intro r hr t ht ne
        exact coprime r (by simp [hr]) t (by simp [ht]) ne
      · intro r hr
        exact divides r (by simp [hr])

/-- Co-located pairwise coprime request factors divide the product of the
actual image points, with one copy of each point. -/
theorem product_dvd_image
    {R : Type} [Fintype R] [DecidableEq R]
    (factor : R → Nat) (f : R → Int)
    (divides : ∀ r, (factor r : Int) ∣ f r)
    (coprime : ∀ r t, r ≠ t → f r = f t → Nat.Coprime (factor r) (factor t)) :
    ((∏ r, factor r : Nat) : Int) ∣ ∏ p ∈ Finset.univ.image f, p := by
  classical
  let points := Finset.univ.image f
  let fibre (p : Int) := Finset.univ.filter (fun r => f r = p)
  have per_point : ∀ p ∈ points, ((∏ r ∈ fibre p, factor r : Nat) : Int) ∣ p := by
    intro p _
    apply Int.ofNat_dvd_left.mpr
    apply finite_coprime_product_dvd (fibre p) factor p.natAbs
    · intro r hr t ht ne
      exact coprime r t ne ((Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp ht).2.symm)
    · intro r hr
      apply Int.ofNat_dvd_left.mp
      simpa [(Finset.mem_filter.mp hr).2] using divides r
  have total := Finset.prod_dvd_prod_of_dvd
    (fun p => ((∏ r ∈ fibre p, factor r : Nat) : Int)) (fun p : Int => p) per_point
  have regroup : (∏ p ∈ points, ∏ r ∈ fibre p, factor r) = ∏ r, factor r := by
    exact Finset.prod_fiberwise_of_maps_to
      (fun r hr => Finset.mem_image_of_mem f hr) factor
  have cast_regroup := congrArg (fun n : Nat => (n : Int)) regroup
  simp only [Nat.cast_prod] at cast_regroup
  simp only [Nat.cast_prod] at total ⊢
  rw [cast_regroup] at total
  exact total

/-- Applying the product accounting to the actual full-atom request blocks
recovers every original label product, not a squarefree approximation. -/
theorem block_product_dvd_image
    {O : Type} [Fintype O] [DecidableEq O]
    (blocks : O → List (List FullPrimePowerAtom))
    (f : BlockRequests.Request blocks → Int)
    (divides : ∀ r, (BlockRequests.factor blocks r : Int) ∣ f r)
    (safe : ∀ r s, ConflictDegree.Conflict (BlockRequests.support blocks) r s → f r ≠ f s) :
    ((∏ o, (((blocks o).flatten).map FullPrimePowerAtom.value).prod : Nat) : Int) ∣
      ∏ p ∈ Finset.univ.image f, p := by
  rw [← BlockRequests.request_product blocks]
  apply product_dvd_image _ f divides
  intro r s different together
  apply BlockRequests.disjoint_support_coprime
  apply Classical.byContradiction
  intro shared
  exact safe r s ⟨Ne.symm different, shared⟩ together

#print axioms product_dvd_image
#print axioms block_product_dvd_image

end Erdos708.PlacedProduct
