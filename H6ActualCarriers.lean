module

public import H6DenseTransport
public import H6RealRound
public import H6SourceCrossing
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section


open scoped BigOperators

namespace Erdos708.H6ActualCarriers
open Erdos708.H6 Erdos708.H6ActualTrim Erdos708.H6SourceCrossing

noncomputable def rounded (a : PrimeTable) (k p : ℕ) : ℝ :=
  if p∈a.bases then Erdos708.H6RealRound.round (component a p (k:ℤ)) else 0

noncomputable def score (a : PrimeTable) (k : ℕ) : ℝ :=
  ∑ p ∈ a.bases, rounded a k p

def full (k p : ℕ) : ℕ := p^(k.factorization p)

theorem physical_full_dvd (k p : ℕ) : full k p ∣ k := Nat.ordProj_dvd _ _

theorem rounded_nonneg_le_one (a : PrimeTable) (k p : ℕ) (hna : a.Nonneg)
    (hca : a.Capped) : 0 ≤ rounded a k p ∧ rounded a k p ≤ 1 := by
  by_cases hp : p∈a.bases
  · have h0 := component_nonneg a hna p hp (k:ℤ)
    have h1 := component_le_one a hna hca p hp (k:ℤ)
    have hb := Erdos708.H6RealRound.bounds h0 h1
    rw [rounded, ite_eq_left hp]
    exact ⟨(mul_nonneg (by norm_num) h0).trans hb.1,hb.2.trans h1⟩
  · simp [rounded,hp,zero_le_one]

theorem rounded_pos_labels (a : PrimeTable) (k p : ℕ) (hk : 0 < k)
    (hna : a.Nonneg) (hca : a.Capped) (hp : 0 < rounded a k p) :
    p∈a.bases ∧ p∈k.primeFactors := by
  have hpa : p∈a.bases := by
    by_contra hh
    simp [rounded,hh] at hp
  have hb := Erdos708.H6RealRound.bounds (component_nonneg a hna p hpa (k:ℤ))
    (component_le_one a hna hca p hpa (k:ℤ))
  rw [rounded, ite_eq_left hpa] at hp
  have hpd := component_positive_divides a p k (hp.trans_le hb.2)
  exact ⟨hpa,Nat.mem_primeFactors.mpr ⟨a.bases_prime p hpa,hpd,hk.ne'⟩⟩

theorem exists_max_full (k : ℕ) (hs : k.primeFactors.Nonempty) :
    ∃ p ∈ k.primeFactors, ∀ q ∈ k.primeFactors, full k q ≤ full k p := by
  classical
  let ds := k.primeFactors.image (full k)
  have hd : ds.Nonempty := hs.image (full k)
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (Finset.max'_mem ds hd)
  refine ⟨p,hp,fun q hq => ?_⟩
  have hqd : full k q ∈ ds := Finset.mem_image.mpr ⟨q,hq,rfl⟩
  rw [he]
  exact Finset.le_max' ds _ hqd

noncomputable def positiveLabels (a : PrimeTable) (k : ℕ) : Finset ℕ :=
  a.bases.filter (fun p => 0 < rounded a k p)

theorem positiveLabels_sum (a : PrimeTable) (k : ℕ) (hna : a.Nonneg) (hca : a.Capped) :
    (∑ p ∈ positiveLabels a k, rounded a k p) = score a k := by
  classical
  unfold positiveLabels score
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  split
  · rfl
  · have hh := (rounded_nonneg_le_one a k p hna hca).1
    linarith

noncomputable def orderedExcept (a : PrimeTable) (k p : ℕ) : List ℕ :=
  ((positiveLabels a k).erase p).toList.mergeSort
    (fun x y => decide (rounded a k y ≤ rounded a k x))

theorem orderedExcept_perm (a : PrimeTable) (k p : ℕ) :
    (orderedExcept a k p).Perm ((positiveLabels a k).erase p).toList :=
  List.mergeSort_perm _ _

theorem orderedExcept_sorted (a : PrimeTable) (k p : ℕ) :
    (orderedExcept a k p).Pairwise (fun x y => rounded a k y ≤ rounded a k x) := by
  unfold orderedExcept
  have h := List.pairwise_mergeSort
    (le := fun x y => decide (rounded a k y ≤ rounded a k x))
    (fun x y z hxy hyz => by simpa using (of_decide_eq_true hyz).trans (of_decide_eq_true hxy))
    (fun x y => by
      rcases le_total (rounded a k x) (rounded a k y) with h | h <;> simp [h])
    ((positiveLabels a k).erase p).toList
  simpa using h

theorem orderedExcept_exact (a : PrimeTable) (k p : ℕ) (hna : a.Nonneg) (hca : a.Capped) :
    weightSum (rounded a k) (orderedExcept a k p) + rounded a k p = score a k := by
  have hperm := ((orderedExcept_perm a k p).map (rounded a k)).sum_eq
  change weightSum (rounded a k) (orderedExcept a k p) = _ at hperm
  rw [hperm,Finset.sum_map_toList]
  by_cases hp : p ∈ positiveLabels a k
  · rw [Finset.sum_erase_add _ _ hp,positiveLabels_sum a k hna hca]
  · rw [Finset.erase_eq_of_notMem hp,positiveLabels_sum a k hna hca]
    have hp0 := (rounded_nonneg_le_one a k p hna hca).1
    by_cases hpa : p∈a.bases
    · have hh : ¬0 < rounded a k p := fun hh => hp (Finset.mem_filter.mpr ⟨hpa,hh⟩)
      linarith
    · simp [rounded,hpa]

/-- Begin with a true physical source k and the original weight table.
Set aside a numerically largest full prime power even when its weight is
zero, sort the actual remaining positive primes, and obtain the manuscript's
first crossing. No separate source label/membership list is assumed. -/
theorem literal_hot_carrier (a : PrimeTable) (k : ℕ) (hk : 0 < k)
    (hna : a.Nonneg) (hca : a.Capped) (hhot : (96/17:ℝ) < score a k) :
    ∃ top ∈ k.primeFactors, (∀ q ∈ k.primeFactors, full k q ≤ full k top) ∧
      ∃ pre terminal post, orderedExcept a k top = pre ++ [terminal] ++ post ∧
      (pre ++ [terminal] ++ post).Nodup ∧
      (∀ p ∈ pre ++ [terminal] ++ post, p∈a.bases ∧ p∈k.primeFactors ∧ p≠top) ∧
      0 < rounded a k terminal ∧ rounded a k terminal ≤ 1 ∧
      (∀ p ∈ pre, rounded a k terminal ≤ rounded a k p) ∧
      weightSum (rounded a k) pre ≤ 1 ∧
      1 < weightSum (rounded a k) pre + rounded a k terminal ∧
      2 ≤ pre.length+1 := by
  classical
  have hs : (positiveLabels a k).Nonempty := by
    by_contra hh
    have he := Finset.not_nonempty_iff_eq_empty.mp hh
    have hzero : score a k=0 := by
      rw [←positiveLabels_sum a k hna hca,he]
      simp
    rw [hzero] at hhot
    norm_num at hhot
  obtain ⟨w,hw⟩ := hs
  have hw0 := (Finset.mem_filter.mp hw).2
  obtain ⟨top,ht,hmax⟩ := exists_max_full k ⟨w,(rounded_pos_labels a k w hk hna hca hw0).2⟩
  let l := orderedExcept a k top
  have hlm : ∀ p∈l,p∈positiveLabels a k ∧ p≠top := by
    intro p hp
    have hl := (orderedExcept_perm a k top).mem_iff.mp hp
    have hm : p∈(positiveLabels a k).erase top := Finset.mem_toList.mp hl
    exact ⟨(Finset.mem_erase.mp hm).2,(Finset.mem_erase.mp hm).1⟩
  have hf : ∀ p∈l, 0 < rounded a k p ∧ rounded a k p ≤ 1 := fun p hp =>
    ⟨(Finset.mem_filter.mp (hlm p hp).1).2,(rounded_nonneg_le_one a k p hna hca).2⟩
  have hsum := orderedExcept_exact a k top hna hca
  have hh : (96/17:ℝ) < rounded a k top + weightSum (rounded a k) l := by
    rw [add_comm]
    exact hsum ▸ hhot
  obtain ⟨pre,t,post,he, hterm, hcross, hc, _⟩ :=
    hot_carrier_exists (rounded a k) l (rounded a k top)
      (rounded_nonneg_le_one a k top hna hca).2 (orderedExcept_sorted a k top) hf hh
  refine ⟨top,ht,hmax,pre,t,post,he,?_,?_,hterm.1,hterm.2.1,hterm.2.2,hcross.1,hcross.2,hc.1⟩
  · rw [←he]
    exact (orderedExcept_perm a k top).nodup_iff.mpr (Finset.nodup_toList _)
  · intro p hp
    rw [←he] at hp
    have hm := hlm p hp
    refine ⟨?_,?_,hm.2⟩
    all_goals
      have hh := rounded_pos_labels a k p hk hna hca (hf p hp).1
      first | exact hh.1 | exact hh.2

/-- Exact prefix labels can use their full prime powers without inventing
    extra divisibility: distinct bases give a true product divisor. -/
theorem full_bundle_dvd (k : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, p ∈ k.primeFactors) : (ps.map (full k)).prod ∣ k := by
  have hpair := Erdos708.H6HeavyTrim.dedup_primes_pairwise ps hn
    (fun p hp' => Nat.prime_of_mem_primeFactors (hp p hp'))
  have hfullPair : (ps.map (full k)).Pairwise Nat.Coprime := by
    apply List.pairwise_map.mpr
    exact hpair.imp (fun h => h.pow _ _)
  exact Erdos708.H6HeavyTrim.coprime_product_dvd _ _ hfullPair
    (fun q hq => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
      exact physical_full_dvd k p)

theorem original_carrier_charge (a : PrimeTable) (k top terminal : ℕ)
    (pre post : List ℕ) (hna : a.Nonneg) (hca : a.Capped)
    (hhot : (96/17:ℝ) < score a k)
    (hcross : orderedExcept a k top = pre++[terminal]++post)
    (hterm : 0 < rounded a k terminal)
    (hmass : weightSum (rounded a k) pre ≤ 1) :
    let θ := rounded a k terminal
    let s := weightSum (rounded a k) pre + θ
    let U := min (rounded a k top) θ +
      weightSum (fun p => min (rounded a k p) θ) post
    let cut := ((96/17:ℝ)-1+θ-s)/θ
    (score a k)-(96/17:ℝ) ≤ θ*(U/θ-cut) ∧
      ((96/17:ℝ)-2)/θ ≤ cut ∧ cut < U/θ := by
  have hr := orderedExcept_exact a k top hna hca
  rw [hcross, add_comm] at hr
  have hps := orderedExcept_sorted a k top
  rw [hcross] at hps
  have h := extracted_charge (rounded a k) pre post terminal (rounded a k top)
    (rounded_nonneg_le_one a k top hna hca).2 hterm
    (rounded_nonneg_le_one a k terminal hna hca).2
    (prefix_order pre post terminal hps).2 hmass (hr.symm ▸ hhot)
  simpa only [hr] using h

end Erdos708.H6ActualCarriers

#print axioms Erdos708.H6ActualCarriers.exists_max_full
#print axioms Erdos708.H6ActualCarriers.orderedExcept_sorted
#print axioms Erdos708.H6ActualCarriers.orderedExcept_exact
#print axioms Erdos708.H6ActualCarriers.literal_hot_carrier

#print axioms Erdos708.H6ActualCarriers.full_bundle_dvd
#print axioms Erdos708.H6ActualCarriers.original_carrier_charge
