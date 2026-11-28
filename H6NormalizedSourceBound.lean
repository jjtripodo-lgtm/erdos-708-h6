module

public import H6SourceProfiles
public import CheckedSourceCoefficient

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6NormalizedSourceBound
open Erdos708.H6 Erdos708.H6RoundedRows Erdos708.H6ActualCarriers
open Erdos708.H6DenseTransport Erdos708.H6RationalAnalytic
open Erdos708.H6HotPrefix Erdos708.H6SignedAnnulus Erdos708.H6CarrierKeys
open Erdos708.H6AssignedCofactors Erdos708.H6SourceProfiles
open Erdos708.H6ComplementMinimum Erdos708.H6LiteralLocalization Erdos708.H6AnnulusLabels

theorem eval_groupedHits (v : PrimeTable) (n : ℕ) :
    (groupedHits v.bases.toList v.depth v.inc n).sum = v.eval (n:ℤ) := by
  unfold groupedHits PrimeTable.eval
  rw [Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro j hj
  simp only [active,←Nat.cast_pow,Int.natCast_dvd_natCast]

theorem groupedMass_actual (v : PrimeTable) :
    (groupedMasses v.bases.toList v.depth v.inc).sum=recMass v := by
  unfold groupedMasses recMass
  rw [Finset.sum_map_toList]

theorem normalize_retained (a : PrimeTable) (C : Finset ℕ) (θ : ℝ) (L : ℕ)
    (hna:a.Nonneg) (hca:a.Capped) (ht:0<θ) :
    let V := outsideTable a C θ L
    let W := scaleTable V θ⁻¹
    W.Nonneg ∧ W.Capped ∧ recMass W≤recMass a/θ ∧ ∀ x,W.eval x=V.eval x/θ := by
  intro V W
  have hn := outside_nonneg a C θ L hna hca
  have hv : W.Nonneg := by
    intro p hp j hj
    exact mul_nonneg (inv_nonneg.mpr ht.le) (hn p hp j hj)
  have hcap : W.Capped := by
    intro p hp
    have hpa : p∈a.bases := (Finset.mem_sdiff.mp hp).1
    have h0 := outside_component_le_cap a C θ L hna hca ht.le p hpa (0:ℤ)
    have hsum : (∑ e∈Finset.range V.depth,V.inc p e)≤θ := by
      have hj := h0.trans (min_le_right _ _)
      simpa [Erdos708.H6ActualTrim.component,active,V] using hj
    change (∑ e∈Finset.range V.depth, θ⁻¹ * V.inc p e) ≤ 1
    rw [←Finset.mul_sum,mul_comm,←div_eq_mul_inv]
    exact (div_le_one ht).2 hsum
  refine ⟨hv,hcap,?_,?_⟩
  · change recMass (scaleTable V θ⁻¹)≤recMass a/θ
    rw [scale_mass,mul_comm,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (outside_mass_le a C θ L hna hca ht.le) ht.le
  · intro x
    change (scaleTable V θ⁻¹).eval x=V.eval x/θ
    rw [scale_eval,mul_comm,←div_eq_mul_inv]

/-- Actual representative and all its original sources supply the finite
    source coefficient without a supplied moment oracle. Only the
    literal numerical order conditions from the checked cell remain. -/
theorem assigned_group_finite_source
    (a : PrimeTable) (M r0 : ℕ) (rep : LocalCarrier a r0)
    (hr0:0<r0) (hrM:r0≤M) (hn:a.Nonneg) (hc:a.Capped)
    (hμ:recMass a≤(1025/1024:ℝ)) (T : Finset ℕ)
    (ht : ∀ k∈T,0<k ∧ k≤M ∧ (96/17:ℝ)<score a k ∧
      ∃ c:LocalCarrier a k, c.key=rep.key)
    (r v : ℕ)
    (hnum : let θ := rounded a r0 rep.terminal
       let A := ((96/17:ℝ)-1+θ-(Erdos708.H6SourceCrossing.weightSum (rounded a r0) rep.pre+θ))/θ
       2≤r ∧ (r:ℝ)-1≤A ∧ r≤v ∧ A≤(v:ℝ) ∧
       ((r:ℝ)-1)*(v:ℝ)≤(r:ℝ)*A ∧ (r:ℝ)*A≤((r:ℝ)-1)*((v:ℝ)+1) ∧
       (Nat.floor A+1-r)+rep.bases.card≤H6Finite.primes.length) :
    let θ := rounded a r0 rep.terminal
    let A := ((96/17:ℝ)-1+θ-(Erdos708.H6SourceCrossing.weightSum (rounded a r0) rep.pre+θ))/θ
    let N := M / carrierProduct r0 rep.bases
    let D : ℝ := ((H6Finite.D H6Finite.primes rep.bases.card (Nat.floor A+1-r)).value:ℚ)
    (∑ k∈T, (score a k-(96/17:ℝ))) / ((N:ℝ)*density rep.bases.toList) ≤
      epsilon θ A ((1025/1024:ℝ)/θ) D rep.bases.card r v := by
  classical
  intro θ A N D
  let C := rep.bases
  let P := carrierProduct r0 C
  let j := Nat.floor (((96/17:ℝ)-2)/θ)
  let L := M/(P*complement C j)
  let V := outsideTable a C θ L
  let W := scaleTable V θ⁻¹
  have ht0:0<θ := rep.theta_pos
  have hCP:C⊆r0.primeFactors := fun p hp => (rep.support p hp).2
  have hC:∀ p∈C,p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hCP hp)
  have hLP {k : ℕ} (hk:k∈T) : ∀ p∈C,k.factorization p=r0.factorization p := by
    obtain ⟨_,_,_,c,hkey⟩ := ht k hk
    have he := key_labels_eq k r0 c.bases C hkey
    rw [key_bases_eq k r0 c.bases C hkey] at he
    exact he
  have hPk (k : ℕ) (hk:k∈T) : P∣k := by
    apply (Nat.factorization_le_iff_dvd (product_pos _ C hCP).ne' (ht k hk).1.ne').1
    intro p
    rw [product_factorizations r0 C hCP p]
    by_cases hp:p∈C
    · rw [ite_eq_left hp,hLP hk p hp]
    · simp [hp]
  let e : ℕ ↪ ℤ := ⟨Int.ofNat,fun _ _ h => Int.ofNat.inj h⟩
  let S := (T.image fun k => k/P).map e
  have hmem (x : ℤ) (hx:x∈S) : ∃ k∈T,x=((k/P:ℕ):ℤ) := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨k,hk,rfl⟩
  have hCs : S⊆siteWindow 0 N := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := hmem x hx
    have hh := literal_cofactor_in_prefix k M r0 C hCP (ht k hk).1 (ht k hk).2.1 (hLP hk)
    change 0<k/P ∧ k/P≤N ∧ _ at hh
    change (((k/P:ℕ):ℤ)∈Finset.Ioc (0:ℤ) (0+(N:ℤ)))
    rw [zero_add]
    exact Finset.mem_Ioc.mpr ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2.1⟩
  have hCfree : ∀ x ∈ S,∀ p∈C,¬p∣x.natAbs := by
    intro x hx p hp
    obtain ⟨k,hk,rfl⟩ := hmem x hx
    simpa only [Int.natAbs_natCast] using
      (literal_cofactor_in_prefix k M r0 C hCP (ht k hk).1 (ht k hk).2.1 (hLP hk)).2.2 p hp
  obtain ⟨hWN,hWC,hWM,hWE⟩ := normalize_retained a C θ L hn hc ht0
  have hcond (x : ℤ) (hx:x∈S) :
    let U := (groupedHits W.bases.toList W.depth W.inc x.natAbs).sum
    score a (P*x.natAbs)-(96/17:ℝ)≤θ*(U-A) ∧ A<U := by
    obtain ⟨k,hk,rfl⟩ := hmem x hx
    obtain ⟨hkp,hkm,hHot,c,hkey⟩ := ht k hk
    have h := literal_assigned_source_point a k r0 M c rep hkp hr0 hkm hn hc hHot hkey
    dsimp
    simp only [←Int.natCast_ediv,Int.natAbs_natCast]
    rw [eval_groupedHits,hWE,Nat.mul_div_cancel' (hPk k hk)]
    exact h
  have hMass : (groupedMasses W.bases.toList W.depth W.inc).sum≤(1025/1024:ℝ)/θ := by
    rw [groupedMass_actual]
    exact hWM.trans (div_le_div_of_nonneg_right hμ ht0.le)
  obtain ⟨hr,ha,hrv,hav,hl,hu,hRange⟩ := hnum
  have hSum := checked_hot_source_coefficient C S W.bases.toList W.depth W.inc r v N
    hC
    (fun p hp => ⟨W.bases_prime p (Finset.mem_toList.mp hp),
      (Finset.mem_sdiff.mp (Finset.mem_toList.mp hp)).2⟩)
    (fun p hp => hWN p (Finset.mem_toList.mp hp)) (Finset.nodup_toList _)
    (fun p hp => hWC p (Finset.mem_toList.mp hp)) hCs hCfree
    θ A ((1025/1024:ℝ)/θ) ht0.le hMass hr ha hrv hav hl hu
    (fun x hx => (hcond x hx).2) hRange
    (fun x => score a (P*x.natAbs)-(96/17:ℝ)) (fun x hx => (hcond x hx).1)
  have hSrc : (∑ k∈T, (score a k-(96/17:ℝ))) =
      ∑ x∈S, (score a (P*x.natAbs)-(96/17:ℝ)) := by
    rw [cofactor_charge_sum T P hPk]
    unfold S
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro n _
    change score a (P*n)-(96/17:ℝ) = score a (P*(n:ℤ).natAbs)-(96/17:ℝ)
    rw [Int.natAbs_natCast]
  have hN : 0<N := by
    have hR := literal_cofactor_in_prefix r0 M r0 C hCP hr0 hrM (fun _ _ => rfl)
    exact hR.1.trans_le hR.2.1
  have hρ : 0<density C.toList := Erdos708.H6DensityPayment.literal_density_pos C hC
  have hNρ : (0:ℝ)<(N:ℝ)*density C.toList := mul_pos (by exact_mod_cast hN) hρ
  rw [hSrc]
  apply (div_le_iff₀ hNρ).2
  dsimp at hSum
  simpa [D,C,N,mul_comm] using hSum

end Erdos708.H6NormalizedSourceBound
#print axioms Erdos708.H6NormalizedSourceBound.eval_groupedHits
#print axioms Erdos708.H6NormalizedSourceBound.normalize_retained
#print axioms Erdos708.H6NormalizedSourceBound.assigned_group_finite_source
