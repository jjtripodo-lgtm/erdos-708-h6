module

public import H6SourceProfiles
public import AllScaleDensity
public import CheckedSourceCoefficient
public import H6FinitePayment
public import H6DensityPayment
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6ActualIntervalPayment
open Erdos708.H6 Erdos708.H6ActualCarriers Erdos708.H6CarrierKeys Erdos708.H6RoundedRows
open Erdos708.H6LiteralLocalization Erdos708.H6ComplementMinimum Erdos708.H6AnnulusLabels
open Erdos708.H6SignedAnnulus Erdos708.H6DensityPayment Erdos708.H6DenseTransport
open Erdos708.H6AssignedCofactors

noncomputable def keptAtoms (v : PrimeTable) (L : ℕ) : Finset (ℕ×ℕ) :=
  (v.bases ×ˢ Finset.range v.depth).filter (fun z => z.1^(z.2+1)≤L)

noncomputable def atomList (v : PrimeTable) (L : ℕ) : List (ℕ×ℝ) :=
  (keptAtoms v L).toList.map (fun z => (z.1^(z.2+1),v.inc z.1 z.2))

theorem atomList_eval (v : PrimeTable) (L : ℕ)
    (hcut : ∀ p∈v.bases,∀ j∈Finset.range v.depth, L<p^(j+1) → v.inc p j=0)
    (x : ℤ) : outsideWeight (atomList v L) x = v.eval x := by
  classical
  unfold outsideWeight atomList
  rw [List.map_map,Finset.sum_map_toList,keptAtoms,Finset.sum_filter,Finset.sum_product]
  unfold PrimeTable.eval
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro j hj
  change (if p^(j+1)≤L then (if ((p^(j+1):ℕ):ℤ)∣x then v.inc p j else 0) else 0) =
      (if active p j x then v.inc p j else 0)
  by_cases hh:p^(j+1)≤L
  · simp [hh,active,Nat.cast_pow]
  · simp [hh,hcut p hp j hj (lt_of_not_ge hh)]

theorem atomList_mass (v : PrimeTable) (L : ℕ)
    (hcut : ∀ p∈v.bases,∀ j∈Finset.range v.depth, L<p^(j+1) → v.inc p j=0) :
    reciprocalMass (atomList v L) = recMass v := by
  classical
  unfold reciprocalMass atomList
  rw [List.map_map,Finset.sum_map_toList,keptAtoms,Finset.sum_filter,Finset.sum_product]
  unfold recMass
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro j hj
  change (if p^(j+1)≤L then v.inc p j / ((p^(j+1):ℕ):ℝ) else 0) =
      v.inc p j / (p:ℝ)^(j+1)
  by_cases hh:p^(j+1)≤L
  · simp [hh,Nat.cast_pow]
  · simp [hh,hcut p hp j hj (lt_of_not_ge hh)]

theorem density_prime_coprime (xs : Finset ℕ) (hp : ∀ p∈xs,p.Prime) :
    xs.toList.Pairwise Nat.Coprime :=
  (Finset.nodup_toList _).imp_of_mem
    (fun {p q} hm hn hne => (Nat.coprime_primes (hp p (Finset.mem_toList.mp hm))
      (hp q (Finset.mem_toList.mp hn))).2 hne)

theorem outside_coprime_carrier (k : ℕ) (C : Finset ℕ) (hC:C⊆k.primeFactors)
    (p : ℕ) (hp:p.Prime) (hnot:p∉C) (j : ℕ) :
    (p^(j+1)).Coprime (carrierProduct k C) := by
  unfold carrierProduct
  rw [←Finset.prod_map_toList]
  apply Erdos708.H6HeavyTrim.coprime_list_product
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  have hrC := Finset.mem_toList.mp hr
  have hn : p≠r := fun h => hnot (h ▸ hrC)
  exact ((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors (hC hrC))).2 hn).pow _ _

/-- The actual signed interval payment for a retained real outside table.
The two allowed error denominators are inputs: finite D or the all-scale
actual lower choices are supplied by the existing certification lemmas. -/
theorem original_interval_payment (a : PrimeTable) (M k : ℕ) (x0 : ℤ)
    (rep : LocalCarrier a k) (hk:0<k) (hkM:k≤M)
    (hn:a.Nonneg) (hc:a.Capped) (_hhot:(96/17:ℝ)<score a k)
    (hMass:recMass a ≤ (1025/1024:ℝ)) (K E0 E1 lam Q : ℝ)
    (hK:0<K) (hE0:0<E0) (hE1:0<E1) (hQ:0≤Q)
    (hE : let C := rep.bases
          let P := carrierProduct k C
          let J := complement C (Nat.floor (((96/17:ℝ)-2)/rounded a k rep.terminal))
          E0 ≤ ((M/P:ℕ):ℝ)*density C.toList ∧ E1 ≤ (J:ℝ)*density C.toList)
    (hd : let err := (2:ℝ)^rep.bases.card
          0 < 1-err/E0-(1+err/E1)*(1025/1024:ℝ)/K)
    (hlam : let err := (2:ℝ)^rep.bases.card
          1/((16/17:ℝ)*(1-err/E0-(1+err/E1)*(1025/1024:ℝ)/K)) ≤ lam) :
    let C := rep.bases
    let θ := rounded a k rep.terminal
    let P := carrierProduct k C
    let J := complement C (Nat.floor (((96/17:ℝ)-2)/θ))
    let L := M/(P*J)
    let V := outsideTable a C θ L
    Q/(16/17:ℝ) ≤ ∑ x∈anchoredBank x0 M P 1 C.toList,
      (lam*(Q/(((M/P:ℕ):ℝ)*density C.toList))*(1-V.eval x/K)) := by
  classical
  intro C θ P J L V
  let ρ := density C.toList
  let ν := M/P
  let t := (M:ℝ)/(P:ℝ)
  let err := (2:ℝ)^C.card
  let H := (1025/1024:ℝ)
  let factor : ℝ := 1-err/E0-(1+err/E1)*H/K
  have hC : C⊆k.primeFactors := fun p hp => (rep.support p hp).2
  have hCp : ∀ p∈C,p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hC hp)
  have hP := product_pos k C hC
  have hJ : 0<J := complement_pos _ _
  have hν : 0<ν := by
    have h := literal_cofactor_in_prefix k M k C hC hk hkM (fun _ _=>rfl)
    exact h.1.trans_le h.2.1
  have hρ : 0<ρ := literal_density_pos _ hCp
  have hv : V.Nonneg := outside_nonneg a C θ L hn hc
  have hcut : ∀ p∈V.bases,∀ j∈Finset.range V.depth,L<p^(j+1)→V.inc p j=0 := by
    intro p hp j hj hh
    change (if p^(j+1)≤L then capped a p θ (j+1)-capped a p θ j else 0)=0
    exact ite_eq_right (not_le_of_gt hh)
  let rs := atomList V L
  have hrow (r : ℕ×ℝ) (hr:r∈rs) :
      ∃ p∈V.bases,∃ j∈Finset.range V.depth,r=(p^(j+1),V.inc p j) ∧ p^(j+1)≤L := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    have h := Finset.mem_filter.mp (Finset.mem_toList.mp hz)
    obtain ⟨hp,hj⟩ := Finset.mem_product.mp h.1
    exact ⟨z.1,hp,z.2,hj,rfl,h.2⟩
  have hpR : (0:ℝ)<(P:ℝ) := by exact_mod_cast hP
  have hJR : (0:ℝ)<(J:ℝ) := by exact_mod_cast hJ
  have ht : 0≤t := div_nonneg (Nat.cast_nonneg _) hpR.le
  have hνt : (ν:ℝ)≤t := by
    apply (le_div_iff₀ hpR).2
    exact_mod_cast Nat.div_mul_le_self M P
  have hmass : reciprocalMass rs ≤ H := by
    rw [atomList_mass V L hcut]
    exact (outside_mass_le a C θ L hn hc rep.theta_pos.le).trans hMass
  have hhrows : ∀ r∈rs,0<r.1 ∧ 0≤r.2 ∧ (r.1:ℝ)≤t/(J:ℝ) ∧
      ∀ p∈C.toList,r.1.Coprime p := by
    intro r hr
    obtain ⟨p,hp,j,hj,rfl,hL⟩ := hrow r hr
    have hp' := Finset.mem_sdiff.mp hp
    have hpP := a.bases_prime p hp'.1
    refine ⟨pow_pos hpP.pos _,hv p hp j hj,?_,fun q hq=>?_⟩
    · have hh := (Nat.le_div_iff_mul_le (Nat.mul_pos hP hJ)).1 hL
      have hhR : ((p^(j+1):ℕ):ℝ)*((P:ℝ)*(J:ℝ))≤M := by exact_mod_cast hh
      apply (le_div_iff₀ hJR).2
      apply (le_div_iff₀ hpR).2
      nlinarith only [hhR]
    · have hqC := Finset.mem_toList.mp hq
      exact ((Nat.coprime_primes hpP (hCp q hqC)).2
        (fun e=> hp'.2 (e.symm ▸ hqC))).pow_left j.succ
  have hrs : ∀ r∈rs,r.1.Coprime P := by
    intro r hr
    obtain ⟨p,hp,j,hj,rfl,hL⟩ := hrow r hr
    obtain ⟨hpa,hnp⟩ := Finset.mem_sdiff.mp hp
    exact outside_coprime_carrier k C hC p (a.bases_prime p hpa) hnp j
  have hprefix := literal_annulus_error x0 M P hP C.toList
    (fun p hp => (hCp p (Finset.mem_toList.mp hp)).pos)
    (density_prime_coprime C hCp)
  have hN : t*ρ-err≤((anchoredBank x0 M P 1 C.toList).card:ℝ) := by
    have h := (abs_le.mp hprefix).1
    simp only [Finset.length_toList] at h
    dsimp [err,ρ,t]
    linarith only [h]
  have hW0 := weightedAnnulus_upper x0 M P J C.toList rs hP hJR
    (fun p hp => (hCp p (Finset.mem_toList.mp hp)).pos) (density_prime_coprime C hCp) hhrows
  have hW:weightedAnnulus x0 M P C.toList rs≤t*H*(ρ+err/(J:ℝ)) := by
    simp only [Finset.length_toList] at hW0
    exact hW0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass ht)
      (add_nonneg hρ.le (div_nonneg (pow_nonneg (by norm_num) _) hJR.le)))
  have hdpos : 0<factor := hd
  have hPay := payment_factor t ν ρ J K H err E0 E1
    ((anchoredBank x0 M P 1 C.toList).card:ℝ) (weightedAnnulus x0 M P C.toList rs)
    ht hνt hρ hJR hK (by norm_num [H]) (pow_nonneg (by norm_num) _)
    hE0 hE1 hE.1 hE.2 hN hW hdpos.le
  have hκ : (0:ℝ)<16/17 := by norm_num
  have hLam : 0≤lam := (div_nonneg (by norm_num) (mul_nonneg hκ.le hdpos.le)).trans hlam
  have hden : 0<(ν:ℝ)*ρ := mul_pos (by exact_mod_cast hν) hρ
  have hcoef : 0≤lam*(Q/((ν:ℝ)*ρ)) := mul_nonneg hLam (div_nonneg hQ hden.le)
  have hact := signed_actual_payment x0 M P K (lam*(Q/((ν:ℝ)*ρ))) C.toList rs hrs
  have hreq : Q/(16/17:ℝ)≤lam*Q*factor := by
    have hb := mul_le_mul_of_nonneg_right hlam (mul_nonneg hQ hdpos.le)
    have hr : (1/((16/17:ℝ)*factor))*(Q*factor)=Q/(16/17:ℝ) := by
      field_simp [hdpos.ne']
    rw [hr] at hb
    simpa [mul_assoc] using hb
  have hcalc : (lam*(Q/((ν:ℝ)*ρ)))*((ν:ℝ)*ρ*factor)=lam*Q*factor := by
    field_simp [hden.ne']
  calc
    _ ≤ _ := hreq
    _ = (lam*(Q/((ν:ℝ)*ρ)))*((ν:ℝ)*ρ*factor) := hcalc.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hPay hcoef
    _ = _ := by
      rw [←hact]
      apply Finset.sum_congr rfl
      intro x _
      rw [atomList_eval V L hcut]

/-- The all-scale tail lower payment is fully instantiated on actual
signed intervals and retained rows: multiplier exactly ten. -/
theorem original_tail_interval_payment (a : PrimeTable) (M k : ℕ) (x0 : ℤ)
    (rep : LocalCarrier a k) (hk:0<k) (hkM:k≤M)
    (hn:a.Nonneg) (hc:a.Capped) (hh:(96/17:ℝ)<score a k)
    (hMass:recMass a ≤ (1025/1024:ℝ)) (Q : ℝ) (hQ:0≤Q)
    (hTail:rounded a k rep.terminal < (1/32:ℝ)) :
    let C := rep.bases
    let θ := rounded a k rep.terminal
    let P := carrierProduct k C
    let J := complement C (Nat.floor (((96/17:ℝ)-2)/θ))
    let L := M/(P*J)
    let V := outsideTable a C θ L
    Q/(16/17:ℝ) ≤ ∑ x∈anchoredBank x0 M P 1 C.toList,
      ((10:ℝ)*(Q/(((M/P:ℕ):ℝ)*density C.toList))*(1-V.eval x/(9/8:ℝ))) := by
  intro C θ P J L V
  let j := Nat.floor (((96/17:ℝ)-2)/θ)
  let ρ := density C.toList
  let e := (2:ℝ)^C.card
  have hp:∀ p∈C,p.Prime := fun p hm => Nat.prime_of_mem_primeFactors (rep.support p hm).2
  have hθ : 0<θ := rep.theta_pos
  have hquarter:θ≤(1/4:ℝ) := (hTail.le).trans (by norm_num)
  have hnd := (List.nodup_append.mp rep.nodup_all).1
  have hnC : C.card=rep.pre.length+1 := by
    unfold C LocalCarrier.bases
    rw [List.toFinset_card_of_nodup hnd]
    simp
  have hhC : 1≤C.card := by omega
  have hrank : ((C.card-1:ℕ):ℝ)*θ≤1 := by
    have h := Erdos708.H6SourceCrossing.weightSum_lower (rounded a k) rep.pre θ rep.theta_min
    rw [hnC,Nat.add_sub_cancel]
    exact h.trans rep.first_before
  have hErrors := Erdos708.H6AllScaleDensity.tail_both_actual_errors C θ hp hθ hquarter hhC hrank
  have hν := (literal_source_cutoffs a k M rep.top rep.terminal rep.pre rep.post
    hk hkM hn hc rep.top_actual rep.top_max hh rep.order_eq rep.theta_pos rep.first_before
    rep.nodup_all (fun _ h => (rep.actual_all _ h).2)).2.2
  have hρ:0<ρ := literal_density_pos C hp
  have hj0:(0:ℝ)<(complement C j:ℝ) := by exact_mod_cast complement_pos C j
  have hj1:(0:ℝ)<(complement C (j+1):ℝ) := by exact_mod_cast complement_pos C (j+1)
  have he0 : 0<e := pow_pos (by norm_num) _
  let E : ℝ := e*10000
  have hE : 0<E := by dsimp [E]; positivity
  have hd0 := (div_le_iff₀ (mul_pos hρ hj0)).1 hErrors.1
  have hd1 := (div_le_iff₀ (mul_pos hρ hj1)).1 hErrors.2
  have hE0 : E≤((M/P:ℕ):ℝ)*ρ := by
    have h := (show E≤(complement C (j+1):ℝ)*ρ by dsimp [E]; nlinarith only [hd1])
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hν) hρ.le)
  have hE1 : E≤(J:ℝ)*ρ := by
    change E≤(complement C j:ℝ)*ρ
    dsimp [E]
    nlinarith only [hd0]
  have hratio : e/E=(1/10000:ℝ) := by
    dsimp [E]
    field_simp [he0.ne']
  have hd : 0 < 1-e/E-(1+e/E)*(1025/1024:ℝ)/(9/8:ℝ) := by rw [hratio]; norm_num
  have hlam : 1/((16/17:ℝ)*(1-e/E-(1+e/E)*(1025/1024:ℝ)/(9/8:ℝ)))≤10 := by
    rw [hratio]
    norm_num
  exact original_interval_payment a M k x0 rep hk hkM hn hc hh hMass (9/8) E E 10 Q
    (by norm_num) hE hE hQ ⟨hE0,hE1⟩ hd hlam

/-- Finite-band lower payment uses precisely the same positive signed
prefactor as the checked finite pointwise upper bound. -/
theorem original_finite_interval_payment (a : PrimeTable) (M k : ℕ) (x0 : ℤ)
    (rep : LocalCarrier a k) (hk:0<k) (hkM:k≤M)
    (hn:a.Nonneg) (hc:a.Capped) (hh:(96/17:ℝ)<score a k)
    (hMass:recMass a ≤ (1025/1024:ℝ)) (Q : ℝ) (hQ:0≤Q)
    (b : H6Finite.Band) (z : H6Finite.DyadicLabel) (cell:H6Finite.Cell)
    (hKr:0<(b.K.value:ℝ))
    (hPay:0<(H6Finite.rankPayment b z cell rep.bases.card:ℝ))
    (hMatch : H6Finite.basicHot ⟨z.coin,H6Finite.tcScale⟩ =
      Nat.floor (((96/17:ℝ)-2)/(rounded a k rep.terminal))+1)
    (hRange:H6Finite.basicHot ⟨z.coin,H6Finite.tcScale⟩ + rep.bases.card ≤ H6Finite.primes.length) :
    let C := rep.bases
    let θ := rounded a k rep.terminal
    let P := carrierProduct k C
    let J := complement C (Nat.floor (((96/17:ℝ)-2)/θ))
    let L := M/(P*J)
    let V := outsideTable a C θ L
    Q/(16/17:ℝ) ≤ ∑ x∈anchoredBank x0 M P 1 C.toList,
      ((1/(H6Finite.rankPayment b z cell C.card:ℝ))*
        (Q/(((M/P:ℕ):ℝ)*density C.toList))*(1-V.eval x/(b.K.value:ℝ))) := by
  intro C θ P J L V
  let j := Nat.floor (((96/17:ℝ)-2)/θ)
  let ρ := density C.toList
  let e := (2:ℝ)^C.card
  let E0 := ((H6Finite.D H6Finite.primes C.card (j+1)).value:ℝ)
  let E1 := ((H6Finite.D H6Finite.primes C.card j).value:ℝ)
  let p0 := (H6Finite.rankPayment b z cell C.card:ℝ)
  let K := (b.K.value:ℝ)
  have hp:∀ p∈C,p.Prime := fun p hm => Nat.prime_of_mem_primeFactors (rep.support p hm).2
  have hR0 : (j+1)+C.card≤H6Finite.primes.length := by simpa only [hMatch] using hRange
  have hR1 : j+C.card≤H6Finite.primes.length := by omega
  obtain ⟨h0,ha0⟩ := Erdos708.H6HotPrefix.checkedD_actual_lower C (j+1) hp hR0
  obtain ⟨h1,ha1⟩ := Erdos708.H6HotPrefix.checkedD_actual_lower C j hp hR1
  have h0' : 0<E0 := h0
  have h1' : 0<E1 := h1
  have hρ:= (literal_density_pos C hp).le
  have hν := (literal_source_cutoffs a k M rep.top rep.terminal rep.pre rep.post
    hk hkM hn hc rep.top_actual rep.top_max hh rep.order_eq rep.theta_pos rep.first_before
    rep.nodup_all (fun _ h => (rep.actual_all _ h).2)).2.2
  have hE0 : E0≤((M/P:ℕ):ℝ)*ρ := by
    have h := ha0.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hν : (complement C (j+1):ℝ)≤((M/P:ℕ):ℝ)) hρ)
    simpa only [mul_comm] using h
  have hE1 : E1≤(J:ℝ)*ρ := by simpa only [mul_comm] using ha1
  have hEq : p0=(16/17:ℝ)*(1-e/E0-(1+e/E1)*(1025/1024:ℝ)/K) := by
    unfold p0 H6Finite.rankPayment
    rw [hMatch]
    simp only [H6Finite.paymentAtRank,H6Finite.dCorrection,Rat.cast_mul,Rat.cast_sub,
      Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,Nat.add_sub_cancel]
    norm_num [H6Finite.κ,H6Finite.Hstar,H6Finite.Q.value,e,E0,E1,K,j,θ]
    ring
  have hpos : 0<1-e/E0-(1+e/E1)*(1025/1024:ℝ)/K := by
    have h : 0<p0 := hPay
    rw [hEq] at h
    exact pos_of_mul_pos_right h (by norm_num)
  have hlam : 1/((16/17:ℝ)*(1-e/E0-(1+e/E1)*(1025/1024:ℝ)/K))≤1/p0 := by rw [hEq]
  exact original_interval_payment a M k x0 rep hk hkM hn hc hh hMass K E0 E1 (1/p0) Q
    hKr h0' h1' hQ ⟨hE0,hE1⟩ hpos hlam

end Erdos708.H6ActualIntervalPayment
#print axioms Erdos708.H6ActualIntervalPayment.atomList_eval
#print axioms Erdos708.H6ActualIntervalPayment.atomList_mass
#print axioms Erdos708.H6ActualIntervalPayment.original_interval_payment

#print axioms Erdos708.H6ActualIntervalPayment.original_tail_interval_payment

#print axioms Erdos708.H6ActualIntervalPayment.original_finite_interval_payment
