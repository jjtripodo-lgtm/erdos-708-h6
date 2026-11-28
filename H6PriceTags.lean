module

public import H6TailLocalPaid

@[expose] public section


/-! All fixed finite and dyadic-tail tags share one rigorous budget. -/

open scoped BigOperators

namespace Erdos708.H6PriceTags

open H6Finite H6DyadicActualPrice

deriving instance DecidableEq for TailGroup

abbrev PriceTag := Sum (Fin 5) (TailGroup × ℕ)

def finiteBand (i : Fin 5) : Band :=
  match i.val with
  | 0 => band0
  | 1 => band1
  | 2 => band2
  | 3 => band3
  | _ => band4

noncomputable def tagAlpha : PriceTag → ℝ
  | .inl i => ((finiteBand i).α.value:ℝ)
  | .inr _ => 2/5

noncomputable def tagLower : PriceTag → ℝ
  | .inl i => (bandLower (finiteBand i):ℝ)
  | .inr (g,v) => g.lower v

noncomputable def tagPrice : PriceTag → ℝ
  | .inl i => ((((finiteBand i).billionths:ℚ)/10^9:ℚ):ℝ)
  | .inr (g,v) => (g.profile v:ℝ)

theorem finiteBand_surj (b : Band) (hb : b∈[band0,band1,band2,band3,band4]) :
    ∃ i : Fin 5, finiteBand i=b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

private theorem five (i : Fin 5) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
  rcases h with h|h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))

theorem tagParams (t : PriceTag) :
    (0≤tagAlpha t ∧ tagAlpha t≤1) ∧ 0<tagLower t ∧ 0≤tagPrice t := by
  rcases t with i|⟨g,v⟩
  · have ok (a b c : ℚ) (ha : 0≤a) (ha1 : a≤1) (hb : 0<b) (hc : 0≤c) :
        (0≤(a:ℝ) ∧ (a:ℝ)≤1) ∧ 0<(b:ℝ) ∧ 0≤(c:ℝ) := by
      exact ⟨⟨by exact_mod_cast ha,by exact_mod_cast ha1⟩,
        by exact_mod_cast hb,by exact_mod_cast hc⟩
    rcases five i with rfl|rfl|rfl|rfl|rfl
    · exact ok (9/20) (1/2) (703992838/10^9) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact ok (1/2) (1/4) (213089445/10^9) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact ok (2/5) (1/8) (37775080/10^9) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact ok (9/25) (1/16) (8004610/10^9) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact ok (7/20) (1/32) (727614/10^9) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have hb : 0 < g.lower v := by
      cases g <;>
        simp only [TailGroup.lower,TailGroup.jMin,denominator,Nat.cast_ofNat] <;> positivity
    exact ⟨⟨by norm_num [tagAlpha],by norm_num [tagAlpha]⟩,hb,H6TailLocalPaid.tail_gain_nonneg g v⟩

private theorem finite_budget_eq :
    (∑ i : Fin 5, tagPrice (Sum.inl i)) = (963589587/10^9:ℝ) := by
  have hu : (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} := by
    decide +kernel
  rw [hu,Finset.sum_insert (by decide : (0:Fin 5)∉({1,2,3,4}:Finset (Fin 5))),
    Finset.sum_insert (by decide : (1:Fin 5)∉({2,3,4}:Finset (Fin 5))),
    Finset.sum_insert (by decide : (2:Fin 5)∉({3,4}:Finset (Fin 5))),
    Finset.sum_insert (by decide : (3:Fin 5)∉({4}:Finset (Fin 5))),Finset.sum_singleton]
  change ((703992838/10^9:ℚ):ℝ)+(((213089445/10^9:ℚ):ℝ)+
    (((37775080/10^9:ℚ):ℝ)+(((8004610/10^9:ℚ):ℝ)+((727614/10^9:ℚ):ℝ)))) = _
  norm_num

def groups : Finset TailGroup := {.lo,.mid,.hi}

private theorem mem_groups (g : TailGroup) : g∈groups := by
  cases g <;> simp [groups]

def tagHeight : PriceTag → ℕ
  | .inl _ => 0
  | .inr (_,v) => v

private theorem complete_budget_lt_one (N : ℕ) :
    (∑ t ∈ (Finset.univ : Finset (Fin 5)).disjSum (groups.product (Finset.range N)),
      tagPrice t) < 1 := by
  rw [Finset.sum_disjSum,finite_budget_eq]
  have ht := Finset.sum_product groups (Finset.range N) (fun x => tagPrice (Sum.inr x))
  rw [show (∑ x ∈ groups.product (Finset.range N),tagPrice (Sum.inr x)) = _ from ht]
  set f : TailGroup → ℝ := fun g => ∑ v∈Finset.range N, (g.profile v:ℝ)
  change (963589587/10^9:ℝ)+(∑ g∈groups,f g)<1
  have hd : (∑ g∈groups,f g)= f .lo+f .mid+f .hi := by
    unfold groups
    rw [Finset.sum_insert (by decide : TailGroup.lo∉({.mid,.hi}:Finset TailGroup)),
        Finset.sum_insert (by decide : TailGroup.mid∉({.hi}:Finset TailGroup)),
        Finset.sum_singleton]
    exact (add_assoc _ _ _).symm
  rw [hd]
  have hh : f .lo+f .mid+f .hi < (1/4500:ℝ) := tail_profile_sum_real_lt N N N
  linarith

/-- Uniform for every finite set of tags, without a common a priori height
bound on the infinitely many permitted dyadic tail bands. -/
theorem any_tag_budget_le_one (S : Finset (Sum (Fin 5) (TailGroup × ℕ))) :
    (∑ t∈S,tagPrice t)≤1 := by
  let N := S.sup tagHeight+1
  let U := (Finset.univ : Finset (Fin 5)).disjSum (groups.product (Finset.range N))
  have hSU : S⊆U := by
    intro t ht
    rcases t with i|⟨g,v⟩
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
    · apply Finset.inr_mem_disjSum.mpr
      apply Finset.mem_product.mpr
      refine ⟨mem_groups g,Finset.mem_range.mpr ?_⟩
      have hb := Finset.le_sup (f:=tagHeight) ht
      exact Nat.lt_succ_of_le hb
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSU
    (fun t ht _ => (tagParams t).2.2)).trans (complete_budget_lt_one N).le

end Erdos708.H6PriceTags

#print axioms Erdos708.H6PriceTags.tagParams
#print axioms Erdos708.H6PriceTags.finiteBand_surj
#print axioms Erdos708.H6PriceTags.any_tag_budget_le_one
