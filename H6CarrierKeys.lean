module

public import H6AssignedCofactors
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6CarrierKeys
open Erdos708.H6 Erdos708.H6ActualCarriers Erdos708.H6SourceCrossing
open Erdos708.H6RoundedRows Erdos708.H6AnnulusLabels Erdos708.H6LiteralLocalization

structure LocalCarrier (a : PrimeTable) (k : ℕ) where
  top : ℕ
  pre : List ℕ
  terminal : ℕ
  post : List ℕ
  top_actual : top ∈ k.primeFactors
  top_max : ∀ q ∈ k.primeFactors, full k q ≤ full k top
  order_eq : orderedExcept a k top = pre ++ [terminal] ++ post
  nodup_all : (pre ++ [terminal] ++ post).Nodup
  actual_all : ∀ p ∈ pre ++ [terminal] ++ post, p∈a.bases ∧ p∈k.primeFactors ∧ p≠top
  theta_pos : 0<rounded a k terminal
  theta_le_one : rounded a k terminal≤1
  theta_min : ∀ p∈pre,rounded a k terminal≤rounded a k p
  first_before : weightSum (rounded a k) pre≤1
  first_after : 1<weightSum (rounded a k) pre+rounded a k terminal
  rank_at_least_two : 2≤pre.length+1

theorem localCarrier_exists (a : PrimeTable) (k : ℕ) (hk : 0<k)
    (hn : a.Nonneg) (hc : a.Capped) (hh : (96/17:ℝ)<score a k) :
    Nonempty (LocalCarrier a k) := by
  obtain ⟨top,ht,hmax,pre,t,post,he,hd,ha,ht0,ht1,htm,hb,hc',hr⟩ :=
    literal_hot_carrier a k hk hn hc hh
  exact ⟨⟨top,pre,t,post,ht,hmax,he,hd,ha,ht0,ht1,htm,hb,hc',hr⟩⟩

abbrev Key := Finset (ℕ×ℕ)

def LocalCarrier.bases {a : PrimeTable} {k : ℕ} (c : LocalCarrier a k) : Finset ℕ :=
  (c.pre++[c.terminal]).toFinset

def keyOn (k : ℕ) (C : Finset ℕ) : Key := C.image (fun p => (p,k.factorization p))

def LocalCarrier.key {a : PrimeTable} {k : ℕ} (c : LocalCarrier a k) : Key := keyOn k c.bases

theorem key_mem (k : ℕ) (C : Finset ℕ) (p e : ℕ) :
    (p,e)∈keyOn k C ↔ p∈C ∧ e=k.factorization p := by
  unfold keyOn
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,he'⟩ := Prod.mk.inj he
    exact ⟨hq,he'.symm⟩
  · rintro ⟨hp,rfl⟩
    exact Finset.mem_image.mpr ⟨p,hp,rfl⟩

theorem key_bases_eq (k l : ℕ) (C D : Finset ℕ) (h : keyOn k C = keyOn l D) :
    C=D := by
  ext p
  constructor
  · intro hp
    have hm := (key_mem k C p (k.factorization p)).2 ⟨hp,rfl⟩
    rw [h] at hm
    exact ((key_mem l D p (k.factorization p)).1 hm).1
  · intro hp
    have hm := (key_mem l D p (l.factorization p)).2 ⟨hp,rfl⟩
    rw [←h] at hm
    exact ((key_mem k C p (l.factorization p)).1 hm).1

theorem key_labels_eq (k l : ℕ) (C D : Finset ℕ) (h : keyOn k C = keyOn l D) :
    ∀ p∈C,k.factorization p=l.factorization p := by
  intro p hp
  have hm := (key_mem k C p (k.factorization p)).2 ⟨hp,rfl⟩
  rw [h] at hm
  exact ((key_mem l D p (k.factorization p)).1 hm).2

theorem LocalCarrier.support {a : PrimeTable} {k : ℕ} (c : LocalCarrier a k)
    (p : ℕ) (hp:p∈c.bases) : p∈a.bases ∧ p∈k.primeFactors :=
  ⟨(c.actual_all p (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hp)))).1,
  (c.actual_all p (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hp)))).2.1⟩

theorem LocalCarrier.min_on_bases {a : PrimeTable} {k : ℕ} (c : LocalCarrier a k)
    (p : ℕ) (hp:p∈c.bases) : rounded a k c.terminal≤rounded a k p := by
  rcases List.mem_append.mp (List.mem_toFinset.mp hp) with ha | ha
  · exact c.theta_min p ha
  · have he : p=c.terminal := by simpa using ha
    rw [he]

theorem same_key_same_weight {a : PrimeTable} {k l : ℕ} (hk:0<k) (hl:0<l)
    (c : LocalCarrier a k) (d : LocalCarrier a l) (h : c.key=d.key) (p : ℕ) (hp:p∈c.bases) :
    rounded a k p = rounded a l p := by
  have hs := c.support p hp
  have hfac := key_labels_eq k l c.bases d.bases h p hp
  have hw := same_label_same_component a p (a.bases_prime p hs.1)
    (k:ℤ) (l:ℤ) (by exact_mod_cast hk.ne') (by exact_mod_cast hl.ne')
    (by simpa using hfac)
  unfold rounded
  rw [ite_eq_left hs.1,ite_eq_left hs.1,hw]

theorem same_key_same_theta {a : PrimeTable} {k l : ℕ} (hk:0<k) (hl:0<l)
    (c : LocalCarrier a k) (d : LocalCarrier a l) (h : c.key=d.key) :
    rounded a k c.terminal = rounded a l d.terminal := by
  have he := key_bases_eq k l c.bases d.bases h
  have hm : c.terminal ∈ c.bases := by simp [LocalCarrier.bases]
  have hn : d.terminal ∈ d.bases := by simp [LocalCarrier.bases]
  have hmc : c.terminal∈d.bases := he ▸ hm
  have hnc : d.terminal∈c.bases := he.symm ▸ hn
  apply le_antisymm
  · exact (c.min_on_bases d.terminal hnc).trans
      (same_key_same_weight hk hl c d h _ hnc).le
  · exact (d.min_on_bases c.terminal hmc).trans
      (same_key_same_weight hk hl c d h _ hm).ge

theorem same_key_same_sum {a : PrimeTable} {k l : ℕ} (hk:0<k) (hl:0<l)
    (c : LocalCarrier a k) (d : LocalCarrier a l) (h : c.key=d.key) :
    (∑ p∈c.bases,rounded a k p) = ∑ p∈d.bases,rounded a l p := by
  rw [←key_bases_eq k l c.bases d.bases h]
  exact Finset.sum_congr rfl (fun p hp => same_key_same_weight hk hl c d h p hp)

theorem same_key_same_P {a : PrimeTable} {k l : ℕ}
    (c : LocalCarrier a k) (d : LocalCarrier a l) (h : c.key=d.key) :
    carrierProduct k c.bases = carrierProduct l d.bases := by
  rw [←key_bases_eq k l c.bases d.bases h]
  apply Finset.prod_congr rfl
  intro p hp
  unfold full
  rw [key_labels_eq k l c.bases d.bases h p hp]

noncomputable def hotSources (a : PrimeTable) (M : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 M).filter (fun k => (96/17:ℝ)<score a k)

noncomputable def carrierAt (a : PrimeTable) (M : ℕ) (hn : a.Nonneg) (hc : a.Capped)
    (k : hotSources a M) : LocalCarrier a k.val := by
  classical
  have hk : 0<k.val ∧ k.val≤M ∧ (96/17:ℝ)<score a k.val := by
    have he := Finset.mem_filter.mp k.property
    exact ⟨(Finset.mem_Ioc.mp he.1).1,(Finset.mem_Ioc.mp he.1).2,he.2⟩
  exact Classical.choice (localCarrier_exists a k.val hk.1 hn hc hk.2.2)

noncomputable def chargedKeys (a : PrimeTable) (M : ℕ) (hn : a.Nonneg) (hc : a.Capped) : Finset Key :=
  (hotSources a M).attach.image (fun k => (carrierAt a M hn hc k).key)

theorem assigned_is_charged (a : PrimeTable) (M : ℕ) (hn : a.Nonneg) (hc : a.Capped)
    (k : hotSources a M) : (carrierAt a M hn hc k).key ∈ chargedKeys a M hn hc :=
  Finset.mem_image.mpr ⟨k,Finset.mem_attach _ _,rfl⟩

theorem charged_actual_source (a : PrimeTable) (M : ℕ) (hn : a.Nonneg) (hc : a.Capped)
    (K : Key) (hK : K∈chargedKeys a M hn hc) :
    ∃ k : hotSources a M, (carrierAt a M hn hc k).key=K := by
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp hK
  exact ⟨k,he⟩

theorem hot_only_rounded_hinge (a : PrimeTable) (M : ℕ) :
    (∑ k∈Finset.Ioc 0 M, max (score a k-(96/17:ℝ)) 0)
      = ∑ k∈hotSources a M, (score a k-(96/17:ℝ)) := by
  unfold hotSources
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  split
  · exact max_eq_left (sub_nonneg.mpr (by linarith))
  · exact max_eq_right (sub_nonpos.mpr (by linarith))

end Erdos708.H6CarrierKeys
#print axioms Erdos708.H6CarrierKeys.localCarrier_exists
#print axioms Erdos708.H6CarrierKeys.key_labels_eq
#print axioms Erdos708.H6CarrierKeys.same_key_same_theta
#print axioms Erdos708.H6CarrierKeys.same_key_same_sum
#print axioms Erdos708.H6CarrierKeys.same_key_same_P

#print axioms Erdos708.H6CarrierKeys.charged_actual_source
#print axioms Erdos708.H6CarrierKeys.hot_only_rounded_hinge
