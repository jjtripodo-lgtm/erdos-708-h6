module

public import H6CarrierKeys

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6SourceProfiles
open Erdos708.H6 Erdos708.H6ActualCarriers Erdos708.H6LiteralLocalization
open Erdos708.H6RoundedRows Erdos708.H6CarrierKeys Erdos708.H6ComplementMinimum

theorem list_sum_nodup_toFinset (l : List ℕ) (hn : l.Nodup) (f : ℕ→ℝ) :
    (l.map f).sum = ∑ p ∈ l.toFinset, f p := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hnp,hns⟩ := List.nodup_cons.mp hn
    simp [Finset.sum_insert, hnp, ih hns]

theorem capped_source_equals_chosen_suffix (a : PrimeTable) (k : ℕ)
    (c : LocalCarrier a k) (hn : a.Nonneg) (hc : a.Capped) (θ : ℝ) (hθ:0≤θ) :
    (∑ p ∈ a.bases\c.bases, min (rounded a k p) θ) =
      min (rounded a k c.top) θ +
      Erdos708.H6SourceCrossing.weightSum (fun p => min (rounded a k p) θ) c.post := by
  classical
  let X := positiveLabels a k
  let f := fun p => min (rounded a k p) θ
  have hsub : X\c.bases ⊆ a.bases\c.bases := by
    intro p hp
    obtain ⟨hpX,hpC⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hpX).1,hpC⟩
  have hs : (∑ p∈a.bases\c.bases, f p) = ∑ p∈X\c.bases, f p := by
    symm
    apply Finset.sum_subset hsub
    intro p hp hnot
    have hnc := (Finset.mem_sdiff.mp hp).2
    have hnotpos : ¬0<rounded a k p :=
      fun h => hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hp).1,h⟩,hnc⟩)
    have he : rounded a k p=0 :=
      le_antisymm (le_of_not_gt hnotpos) (rounded_nonneg_le_one a k p hn hc).1
    simp [f,he,min_eq_left hθ]
  have hpnd := List.nodup_append.mp c.nodup_all
  have he : (X\c.bases).erase c.top = c.post.toFinset := by
    ext p
    have hp : p∈X.erase c.top ↔ p∈c.pre++[c.terminal]++c.post := by
      rw [←Finset.mem_toList,←(orderedExcept_perm a k c.top).mem_iff,c.order_eq]
    constructor
    · intro hh
      obtain ⟨ht,haux⟩ := Finset.mem_erase.mp hh
      obtain ⟨hx,hC⟩ := Finset.mem_sdiff.mp haux
      rcases List.mem_append.mp (hp.mp (Finset.mem_erase.mpr ⟨ht,hx⟩)) with hl|hr
      · exact False.elim (hC (List.mem_toFinset.mpr hl))
      · exact List.mem_toFinset.mpr hr
    · intro hp'
      have hr := List.mem_toFinset.mp hp'
      obtain ⟨hnt,hmem⟩ := Finset.mem_erase.mp (hp.mpr (List.mem_append.mpr (Or.inr hr)))
      have hnc : p∉c.bases := fun h => (hpnd.2.2 p (List.mem_toFinset.mp h) p hr) rfl
      exact Finset.mem_erase.mpr ⟨hnt,Finset.mem_sdiff.mpr ⟨hmem,hnc⟩⟩
  have htop : c.top∉c.bases := fun h =>
    (c.actual_all c.top (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp h)))).2.2 rfl
  have hTail : Erdos708.H6SourceCrossing.weightSum f c.post = ∑ p∈c.post.toFinset, f p :=
    list_sum_nodup_toFinset _ hpnd.2.1 _
  change (∑ p∈a.bases\c.bases, f p) = f c.top + Erdos708.H6SourceCrossing.weightSum f c.post
  rw [hs,hTail,←he,add_comm]
  by_cases ht : c.top∈X\c.bases
  · exact (Finset.sum_erase_add _ _ ht).symm
  · rw [Finset.erase_eq_of_notMem ht]
    have hzero : f c.top=0 := by
      have hnot : c.top∉X := fun h => ht (Finset.mem_sdiff.mpr ⟨h,htop⟩)
      by_cases ha : c.top∈a.bases
      · have hp : ¬0<rounded a k c.top := fun h => hnot (Finset.mem_filter.mpr ⟨ha,h⟩)
        have hz := le_antisymm (le_of_not_gt hp) (rounded_nonneg_le_one a k c.top hn hc).1
        simp [f,hz,min_eq_left hθ]
      · simp [f,rounded,ha,min_eq_left hθ]
    rw [hzero,add_zero]

theorem cutoff_applies_to_every_base (a : PrimeTable) (k M : ℕ) (c : LocalCarrier a k)
    (hk : 0<k) (hkM:k≤M) (hn:a.Nonneg) (hc:a.Capped) (hh:(96/17:ℝ)<score a k) :
    let θ := rounded a k c.terminal
    let d := Nat.floor (((96/17:ℝ)-2)/θ)
    let L := M/(carrierProduct k c.bases*complement c.bases d)
    ∀ p∈a.bases, full k p≤L := by
  intro θ d L p hp
  obtain ⟨h1,h2,h3⟩ := literal_source_cutoffs a k M c.top c.terminal c.pre c.post hk hkM hn hc
    c.top_actual c.top_max hh c.order_eq c.theta_pos c.first_before c.nodup_all
    (fun _ hp' => (c.actual_all _ hp').2)
  change (∀ p∈c.bases,full k p≤L) at h1
  change (∀ p∈k.primeFactors,p∉c.bases→full k p≤L) at h2
  by_cases hpk : p∈k.primeFactors
  · by_cases hpC : p∈c.bases
    · exact h1 p hpC
    · exact h2 p hpk hpC
  · have hz : k.factorization p=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => hpk (Nat.mem_primeFactors.mpr
        ⟨a.bases_prime p hp,hd,hk.ne'⟩))
    rw [full,hz,pow_zero]
    have ht : c.terminal∈c.bases := by simp [LocalCarrier.bases]
    exact Nat.succ_le_of_lt ((Nat.pow_pos
      (Nat.prime_of_mem_primeFactors (c.support _ ht).2).pos).trans_le (h1 _ ht))

theorem literal_retained_source_charge (a : PrimeTable) (k M : ℕ) (c : LocalCarrier a k)
    (hk:0<k) (hkM:k≤M) (hn:a.Nonneg) (hc:a.Capped) (hh:(96/17:ℝ)<score a k) :
    let θ := rounded a k c.terminal
    let j := Nat.floor (((96/17:ℝ)-2)/θ)
    let L := M/(carrierProduct k c.bases*complement c.bases j)
    let V := outsideTable a c.bases θ L
    let s := Erdos708.H6SourceCrossing.weightSum (rounded a k) c.pre + θ
    let A := ((96/17:ℝ)-1+θ-s)/θ
    score a k-(96/17:ℝ)≤θ*(V.eval (k:ℤ)/θ-A) ∧ A<V.eval (k:ℤ)/θ := by
  intro θ j L V s A
  have hθ : 0≤θ := c.theta_pos.le
  have hf := cutoff_applies_to_every_base a k M c hk hkM hn hc hh
  have hV : V.eval (k:ℤ) = ∑ p∈a.bases\c.bases,min (rounded a k p) θ := by
    change (∑ p∈a.bases\c.bases,Erdos708.H6ActualTrim.component V p (k:ℤ)) = _
    apply Finset.sum_congr rfl
    intro p hp
    have hpa := (Finset.mem_sdiff.mp hp).1
    have h := outside_component_exact_if_eligible a c.bases θ L hθ p (a.bases_prime p hpa)
      (k:ℤ) (by exact_mod_cast hk.ne') (by simpa using hf p hpa)
    simpa [V,rounded,hpa] using h
  have hactual := original_carrier_charge a k c.top c.terminal c.pre c.post hn hc hh
    c.order_eq c.theta_pos c.first_before
  rw [hV,capped_source_equals_chosen_suffix a k c hn hc θ hθ]
  exact ⟨hactual.1,hactual.2.2⟩

theorem carrier_sum_is_set (a : PrimeTable) (k : ℕ) (c : LocalCarrier a k) :
    Erdos708.H6SourceCrossing.weightSum (rounded a k) c.pre+rounded a k c.terminal =
      ∑ p ∈ c.bases, rounded a k p := by
  have hh := list_sum_nodup_toFinset (c.pre++[c.terminal])
    (List.nodup_append.mp c.nodup_all).1 (rounded a k)
  simpa [Erdos708.H6SourceCrossing.weightSum,LocalCarrier.bases,List.sum_append] using hh

/-- The representative and each original in its fibre have the same
parameters and exactly the same retained outside table. The genuine
charge can be evaluated at the true positive cofactor. -/
theorem literal_assigned_source_point (a : PrimeTable) (k r M : ℕ)
    (c : LocalCarrier a k) (d : LocalCarrier a r)
    (hk:0<k) (hr:0<r) (hkM:k≤M) (hn:a.Nonneg) (hc:a.Capped)
    (hh:(96/17:ℝ)<score a k) (hkey:c.key=d.key) :
    let θ := rounded a r d.terminal
    let P := carrierProduct r d.bases
    let j := Nat.floor (((96/17:ℝ)-2)/θ)
    let L := M/(P*complement d.bases j)
    let V := outsideTable a d.bases θ L
    let s := Erdos708.H6SourceCrossing.weightSum (rounded a r) d.pre + θ
    let A := ((96/17:ℝ)-1+θ-s)/θ
    score a k-(96/17:ℝ)≤θ*(V.eval ((k/P:ℕ):ℤ)/θ-A) ∧ A<V.eval ((k/P:ℕ):ℤ)/θ := by
  intro θ P j L V s A
  have hC := key_bases_eq k r c.bases d.bases hkey
  have hθ := same_key_same_theta hk hr c d hkey
  have hP := same_key_same_P c d hkey
  have hs := same_key_same_sum hk hr c d hkey
  rw [←carrier_sum_is_set,←carrier_sum_is_set] at hs
  have hK := literal_retained_source_charge a k M c hk hkM hn hc hh
  dsimp at hK
  rw [hP,hC,hs,hθ] at hK
  change score a k-(96/17:ℝ)≤θ*(V.eval (k:ℤ)/θ-A) ∧ A<V.eval (k:ℤ)/θ at hK
  have hlabels := key_labels_eq k r c.bases d.bases hkey
  rw [hC] at hlabels
  have hsub : d.bases⊆r.primeFactors := fun p hp => (d.support p hp).2
  rw [Erdos708.H6AssignedCofactors.outside_eval_in_cofactor a d.bases θ L k r hsub hk hlabels] at hK
  exact hK

end Erdos708.H6SourceProfiles
#print axioms Erdos708.H6SourceProfiles.capped_source_equals_chosen_suffix
#print axioms Erdos708.H6SourceProfiles.cutoff_applies_to_every_base
#print axioms Erdos708.H6SourceProfiles.literal_retained_source_charge

#print axioms Erdos708.H6SourceProfiles.literal_assigned_source_point
