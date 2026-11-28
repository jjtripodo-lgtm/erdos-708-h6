module

public import H6RoundedRows
public import H6TailAdapter
public import H6RationalDyadic
public import AllScaleDensity
public import H6SourceProfiles

@[expose] public section


/-! Exact retained real-to-rational outside-row semantics for the H6 tail.
The original arbitrary real weights are rounded by the verified grid,
not assumed rational. -/

open scoped BigOperators

namespace Erdos708.H6ActualTailRows
open H6 H6ActualTrim H6DenseTransport H6RoundedRows H6WeightedExpansion H6TailAdapter

noncomputable def row (a : PrimeTable) (θ : ℚ) (L p : ℕ) : PrimePowerRow :=
  ⟨p, (Finset.range a.depth).toList.map (fun j => (j+1,retainedRat a θ L p j))⟩

noncomputable def rows (a : PrimeTable) (C : Finset ℕ) (θ : ℚ) (L : ℕ) : List PrimePowerRow :=
  (a.bases \ C).toList.map (row a θ L)

private theorem qsum_cast (f : Choice → ℚ) (l : List Choice) :
    (qsum f l:ℝ) = (l.map (fun x => (f x:ℝ))).sum := by
  induction l with
  | nil => simp [qsum]
  | cons x l ih => simp [qsum,Rat.cast_add,ih]

private theorem mass_cast (l : List ℚ) :
    (H6RationalMassBound.mass l:ℝ) = (List.map (α := ℚ) (β := ℝ) (fun x => (x:ℝ)) l).sum := by
  induction l with
  | nil => simp [H6RationalMassBound.mass]
  | cons x l ih => simp [H6RationalMassBound.mass,Rat.cast_add,ih]

private theorem moment_mass_eq (l : List ℚ) : H6RationalMoment.mass l = H6RationalMassBound.mass l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [H6RationalMoment.mass,H6RationalMassBound.mass,ih]

theorem rows_pairwise (a : PrimeTable) (C : Finset ℕ) (θ : ℚ) (L : ℕ) :
    (rows a C θ L).Pairwise basesCoprime := by
  apply List.pairwise_map.mpr
  refine (Finset.nodup_toList (a.bases \ C)).imp_of_mem ?_
  intro p q hp hq hn
  have hpa := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hp)).1
  have hqa := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hq)).1
  exact (Nat.coprime_primes (a.bases_prime p hpa) (a.bases_prime q hqa)).mpr hn

theorem rows_valid (a : PrimeTable) (C : Finset ℕ) (θ : ℚ) (L : ℕ)
    (hn : a.Nonneg) (hc : a.Capped) :
    ∀ r ∈ rows a C θ L, validPowerRow r := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hpC := Finset.mem_toList.mp hp
  have hpa := (Finset.mem_sdiff.mp hpC).1
  refine ⟨(a.bases_prime p hpa).pos,?_⟩
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [retainedRat_cast a θ L C hn hc p j hpa]
  exact H6RoundedRows.outside_nonneg a C (θ:ℝ) L hn hc p hpC j (Finset.mem_toList.mp hj)

theorem row_eval_cast (a : PrimeTable) (C : Finset ℕ) (θ : ℚ) (L p n : ℕ)
    (hn : a.Nonneg) (hc : a.Capped) (hp : p ∈ a.bases) :
    (outsideAt n (row a θ L p):ℝ) = component (outsideTable a C (θ:ℝ) L) p (n:ℤ) := by
  unfold outsideAt atoms row component
  rw [qsum_cast]
  simp only [List.map_map,Function.comp_apply,Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [eval,active,←Nat.cast_pow,Int.natCast_dvd_natCast]
  split
  · rw [retainedRat_cast a θ L C hn hc p j hp]
  · simp

theorem row_footprint_cast (a : PrimeTable) (C : Finset ℕ) (θ : ℚ) (L p : ℕ)
    (hn : a.Nonneg) (hc : a.Capped) (hp : p ∈ a.bases) :
    (rowFootprint (row a θ L p):ℝ) =
      ∑ j ∈ Finset.range a.depth, (outsideTable a C (θ:ℝ) L).inc p j/((p:ℝ)^(j+1)) := by
  unfold rowFootprint row
  rw [qsum_cast]
  simp only [List.map_map,Function.comp_apply,Finset.sum_map_toList,density]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Rat.cast_div,Rat.cast_natCast,retainedRat_cast a θ L C hn hc p j hp]
  push_cast
  rfl

theorem footprint_cast (a : PrimeTable) (C : Finset ℕ) (θ : ℚ) (L : ℕ)
    (hn : a.Nonneg) (hc : a.Capped) :
    (footprintMass (rows a C θ L):ℝ) = recMass (outsideTable a C (θ:ℝ) L) := by
  unfold footprintMass rows
  rw [mass_cast,List.map_map,List.map_map]
  change ((a.bases \ C).toList.map
    (fun p => (rowFootprint (row a θ L p):ℝ))).sum = _
  rw [Finset.sum_map_toList]
  unfold recMass
  apply Finset.sum_congr rfl
  intro p hp
  exact row_footprint_cast a C θ L p hn hc (Finset.mem_sdiff.mp hp).1

theorem eval_cast (a : PrimeTable) (C : Finset ℕ) (θ : ℚ) (L n : ℕ)
    (hn : a.Nonneg) (hc : a.Capped) :
    (H6RationalMoment.mass ((rows a C θ L).map (outsideAt n)):ℝ) =
      (outsideTable a C (θ:ℝ) L).eval (n:ℤ) := by
  unfold rows
  rw [moment_mass_eq,mass_cast,List.map_map,List.map_map]
  change ((a.bases \ C).toList.map
    (fun p => (outsideAt n (row a θ L p):ℝ))).sum = _
  rw [Finset.sum_map_toList]
  unfold PrimeTable.eval
  apply Finset.sum_congr rfl
  intro p hp
  exact row_eval_cast a C θ L p n hn hc (Finset.mem_sdiff.mp hp).1

theorem actual_row_cap_mass (a : PrimeTable) (C : Finset ℕ) (θ : ℚ) (L : ℕ)
    (hn : a.Nonneg) (hc : a.Capped) (hθ : 0 ≤ θ)
    (hμ : recMass a ≤ (1025/1024:ℝ)) :
    (∀ r ∈ rows a C θ L, ∀ n, outsideAt n r ≤ θ) ∧ footprintMass (rows a C θ L) ≤ 1025/1024 := by
  have ht : 0 ≤ (θ:ℝ) := Rat.cast_nonneg.mpr hθ
  constructor
  · intro r hr n
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have hpa := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hp)).1
    apply (Rat.cast_le (K := ℝ)).mp
    rw [row_eval_cast a C θ L p n hn hc hpa]
    exact (outside_component_le_cap a C (θ:ℝ) L hn hc ht p hpa (n:ℤ)).trans (min_le_right _ _)
  · apply (Rat.cast_le (K := ℝ)).mp
    rw [footprint_cast a C θ L hn hc]
    exact (outside_mass_le a C (θ:ℝ) L hn hc ht).trans (by norm_num; exact hμ)


private theorem eval_scaled_sum (n : ℕ) (a : ℚ) (rs : List PrimePowerRow) :
    H6RationalMoment.mass ((rs.map (scaleRow a)).map (outsideAt n)) =
      a*H6RationalMoment.mass (rs.map (outsideAt n)) := by
  induction rs with
  | nil => simp [H6RationalMoment.mass]
  | cons r rs ih =>
    simp only [List.map_cons,H6RationalMoment.mass,outsideAt_scale,ih,Rat.mul_add]

private theorem psum_cast (f : ℕ → ℚ) (N : ℕ) :
    (psum f N:ℝ) = ∑ n ∈ Finset.Ioc 0 N, (f n:ℝ) := by
  induction N with
  | zero => simp [psum]
  | succ n ih =>
    rw [psum,Rat.cast_add,ih,←Finset.insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n)]
    rw [Finset.sum_insert (by simp)]
    exact add_comm _ _

private theorem positivePart_cast (q : ℚ) :
    (H6RationalMoment.positivePart q:ℝ) = max (q:ℝ) 0 := by
  unfold H6RationalMoment.positivePart
  by_cases hh : 0 ≤ q
  · rw [ite_eq_left hh,max_eq_left (Rat.cast_nonneg.mpr hh)]
  · have h : (q:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hh)
    rw [ite_eq_right hh,Rat.cast_zero,max_eq_right h]

/-- Run the exact rational bound of #1335 on arbitrary-original-real
rounded/capped rows, already truncated in the actual constructor.
All mass and row-cap hypotheses are discharged from real table premises. -/
theorem actual_tail_source_moment (a : PrimeTable) (C : Finset ℕ) (θ : ℚ)
    (L N k t : ℕ) (hn : a.Nonneg) (hc : a.Capped) (ht : 0 < θ)
    (hμ : recMass a ≤ (1025/1024:ℝ))
    (hScale : 1/(θ:ℝ) ≤ (t:ℝ)+1) :
    (7/2:ℝ)^(k+1)*(∑ n ∈ Finset.Ioc 0 N,
      max ((outsideTable a C (θ:ℝ) L).eval (n:ℤ)/(θ:ℝ)-(k:ℝ)) 0) ≤
      (N:ℝ)*(49/4:ℝ)^(t+1) := by
  let rs := rows a C θ L
  let ss := rs.map (scaleRow (1/θ))
  have hr : 0 < (θ:ℝ) := (Rat.cast_pos (K := ℝ)).2 ht
  have ha : 0 ≤ (1:ℚ)/θ := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    push_cast
    positivity
  obtain ⟨hCap,hMass⟩ := actual_row_cap_mass a C θ L hn hc ht.le hμ
  have hp : ss.Pairwise basesCoprime := List.pairwise_map.mpr (rows_pairwise _ _ _ _)
  have hg : ∀ r ∈ ss, validPowerRow r := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    have hh := rows_valid a C θ L hn hc x hx
    refine ⟨hh.1,?_⟩
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    exact Rat.mul_nonneg ha (hh.2 e he)
  have hv : ∀ r ∈ ss, ∀ n, outsideAt n r ≤ 1 := by
    intro r hm n
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    rw [outsideAt_scale]
    have hh := Rat.mul_le_mul_of_nonneg_left (hCap x hx n) ha
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt ht)] at hh
  have hm : ((7/2:ℚ)-1)*footprintMass ss ≤ (5125/2048:ℚ)*((t+1:ℕ):ℚ) := by
    unfold ss
    rw [footprintMass_scale]
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    have hmass := (Rat.cast_le (K := ℝ)).2 hMass
    push_cast at hmass
    have hmul := mul_le_mul_of_nonneg_left hmass
      (show 0 ≤ ((7/2:ℝ)-1)*(1/(θ:ℝ)) by positivity)
    have hbound := mul_le_mul_of_nonneg_left hScale (show (0:ℝ) ≤ 5125/2048 by norm_num)
    nlinarith only [hmul,hbound]
  have h := H6TailAdapter.filtered_tail_source_bound N k t (7/2) (k:ℚ) ss
    (by decide +kernel) le_rfl hp hg hv hm (fun _ => true)
  simp only [ite_true] at h
  have hreal := (Rat.cast_le (K := ℝ)).2 h
  rw [Rat.cast_mul,psum_cast,Rat.cast_mul,Rat.cast_pow,Rat.cast_pow] at hreal
  push_cast at hreal
  convert hreal using 1
  apply congrArg (fun x : ℝ => (7/2:ℝ)^(k+1)*x)
  apply Finset.sum_congr rfl
  intro n hn'
  rw [positivePart_cast,Rat.cast_sub,Rat.cast_natCast,eval_scaled_sum,Rat.cast_mul,
    Rat.cast_div,Rat.cast_one,eval_cast a C θ L n hn hc]
  rw [one_div,mul_comm,←div_eq_mul_inv]


/-- Normalize the literal assigned source charge by the actual positive
prefix length and distinct-prime carrier density. Source charge admission is
an explicit superior bound on each actual cofactor, not independent sampling. -/
theorem actual_tail_charge_cap (a : PrimeTable) (C S : Finset ℕ) (θ : ℚ)
    (L N : ℕ) (A : ℝ) (charge : ℕ → ℝ)
    (hn : a.Nonneg) (hc : a.Capped) (ht0 : 0 < θ)
    (hθ : (θ:ℝ) ≤ 1/32) (hμ : recMass a ≤ (1025/1024:ℝ)) (hN : 0 < N)
    (hCp : ∀ p∈C, p.Prime)
    (hRank : ((C.card:ℝ)-1)*(θ:ℝ) ≤ 1)
    (hA : (62/17:ℝ)/(θ:ℝ) ≤ A)
    (hS : S ⊆ Finset.Ioc 0 N)
    (hCharge : ∀ n∈S, charge n ≤
      (θ:ℝ)*((outsideTable a C (θ:ℝ) L).eval (n:ℤ)/(θ:ℝ)-A)) :
    (∑ n∈S,charge n)/((N:ℝ)*H6SignedAnnulus.density C.toList) ≤
      (17/16:ℝ)*(49/4)*(5/39:ℝ)^(Nat.floor (1/(θ:ℝ))) := by
  let t := Nat.floor (1/(θ:ℝ))
  let k := (62*t)/17
  let ρ := H6SignedAnnulus.density C.toList
  let q := (7/2:ℝ)^(k+1)
  let β := (49/4:ℝ)^(t+1)
  have hθpos : 0 < (θ:ℝ) := Rat.cast_pos.mpr ht0
  have ht : 1/(θ:ℝ) ≤ (t:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have htn : (t:ℝ) ≤ 1/(θ:ℝ) := Nat.floor_le (by positivity)
  have hk0 : (k:ℝ)*17 ≤ 62*(t:ℝ) := by exact_mod_cast Nat.div_mul_le_self (62*t) 17
  have hk : (k:ℝ) ≤ A := by
    have hl := mul_le_mul_of_nonneg_left htn (by norm_num : (0:ℝ) ≤ 62/17)
    rw [mul_one_div] at hl
    linarith
  have hqp : 0 < q := by unfold q; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  have hNr : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hρp : 0 < ρ := H6DensityPayment.literal_density_pos C hCp
  have hρ := H6AllScaleDensity.density_card_lower C hCp
  have hcard : (0:ℝ) < (C.card:ℝ)+1 := by positivity
  have hρ' : 1 ≤ ρ*((C.card:ℝ)+1) := by
    apply (div_le_iff₀ hcard).mp
    simpa [ρ,Nat.cast_add] using hρ
  have hθρ : (θ:ℝ) ≤ (17/16:ℝ)*ρ := by
    apply (mul_le_mul_iff_of_pos_right hcard).mp
    nlinarith only [hρ',hRank,hθ]
  let V := outsideTable a C (θ:ℝ) L
  let f : ℕ → ℝ := fun n => max (V.eval (n:ℤ)/(θ:ℝ)-(k:ℝ)) 0
  have hsrc : (∑ n∈S,charge n) ≤ (θ:ℝ)*(∑ n∈Finset.Ioc 0 N, f n) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun n hn' => (hCharge n hn').trans ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ =>
        mul_nonneg hθpos.le (le_max_right _ _)))
    exact mul_le_mul_of_nonneg_left ((sub_le_sub_left hk _).trans (le_max_left _ _)) hθpos.le
  have hm : q*(∑ n∈Finset.Ioc 0 N, f n) ≤ (N:ℝ)*β :=
    actual_tail_source_moment a C θ L N k t hn hc ht0 hμ ht
  have hRate0 := H6RationalDyadic.source_rate_all_scales k t
    (H6RationalDyadic.actual_source_exponent_floor t)
  have hRate := (Rat.cast_le (K := ℝ)).2 hRate0
  have hqrate : β ≤ ((49/4:ℝ)*(5/39:ℝ)^t)*q := by
    simpa [β,q,H6RationalDyadic.sourceBeta,H6RationalDyadic.sourceQ,
      H6RationalDyadic.sourceRate] using hRate
  apply (div_le_iff₀ (mul_pos hNr hρp)).mpr
  apply (mul_le_mul_iff_of_pos_right hqp).mp
  change (∑ n∈S,charge n)*q ≤ ((17/16:ℝ)*(49/4)*(5/39:ℝ)^t)*((N:ℝ)*ρ)*q
  calc
    _ ≤ ((θ:ℝ)*(∑ n∈Finset.Ioc 0 N, f n))*q := mul_le_mul_of_nonneg_right hsrc hqp.le
    _ = (θ:ℝ)*(q*(∑ n∈Finset.Ioc 0 N,f n)) := by ring
    _ ≤ (θ:ℝ)*((N:ℝ)*β) := mul_le_mul_of_nonneg_left hm hθpos.le
    _ ≤ ((17/16:ℝ)*ρ)*((N:ℝ)*β) := mul_le_mul_of_nonneg_right hθρ (mul_nonneg hNr.le hβ)
    _ = ((17/16:ℝ)*ρ*(N:ℝ))*β := by ring
    _ ≤ ((17/16:ℝ)*ρ*(N:ℝ))*(((49/4:ℝ)*(5/39:ℝ)^t)*q) :=
      mul_le_mul_of_nonneg_left hqrate (by positivity)
    _ = _ := by ring


open H6ActualCarriers H6CarrierKeys H6SourceCrossing H6LiteralLocalization
open H6AnnulusLabels H6ComplementMinimum H6AssignedCofactors H6SourceProfiles

/-- The actual small-theta coefficient of the original complete key fibre.
All source moment, cofactor assignment, row caps, density and source-price
hypotheses are now obtained from the literal carrier and original inputs. -/
theorem assigned_group_tail_source
    (a : PrimeTable) (M r : ℕ) (rep : LocalCarrier a r)
    (hr : 0 < r) (hrM : r ≤ M) (hn : a.Nonneg) (hc : a.Capped)
    (hμ : recMass a ≤ (1025/1024:ℝ)) (T : Finset ℕ)
    (hT : ∀ k∈T, 0<k ∧ k≤M ∧ (96/17:ℝ)<score a k ∧
      ∃ c:LocalCarrier a k, c.key=rep.key)
    (hsmall : rounded a r rep.terminal < 1/32) :
    let θ := rounded a r rep.terminal
    let N := M/carrierProduct r rep.bases
    (∑ k∈T, (score a k-(96/17:ℝ))) /
      ((N:ℝ)*H6SignedAnnulus.density rep.bases.toList) ≤
      (17/16:ℝ)*(49/4)*(5/39:ℝ)^(Nat.floor (1/θ)) := by
  classical
  intro θ N
  let C := rep.bases
  let P := carrierProduct r C
  let L := M/(P*complement C (Nat.floor (((96/17:ℝ)-2)/θ)))
  let s := weightSum (rounded a r) rep.pre+θ
  let A := ((96/17:ℝ)-1+θ-s)/θ
  let S := T.image (fun k => k/P)
  have hθp : 0<θ := rep.theta_pos
  have hCP : C⊆r.primeFactors := fun p hp => (rep.support p hp).2
  have hP0 : 0<P := product_pos r C hCP
  have hC : ∀ p∈C,p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hCP hp)
  have hLP {k : ℕ} (hk:k∈T) : ∀ p∈C,k.factorization p=r.factorization p := by
    obtain ⟨_,_,_,c,hkey⟩ := hT k hk
    have he := key_labels_eq k r c.bases C hkey
    rw [key_bases_eq k r c.bases C hkey] at he
    exact he
  have hPk (k : ℕ) (hk:k∈T) : P∣k := by
    apply (Nat.factorization_le_iff_dvd hP0.ne' (hT k hk).1.ne').1
    intro p
    rw [product_factorizations r C hCP p]
    by_cases hp:p∈C
    · rw [ite_eq_left hp,hLP hk p hp]
    · simp [hp]
  have hS : S ⊆ Finset.Ioc 0 N := by
    intro n h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    have hh := literal_cofactor_in_prefix k M r C hCP (hT k hk).1 (hT k hk).2.1 (hLP hk)
    exact Finset.mem_Ioc.mpr ⟨hh.1,hh.2.1⟩
  have hN : 0<N := by
    have hR := literal_cofactor_in_prefix r M r C hCP hr hrM (fun _ _ => rfl)
    exact hR.1.trans_le hR.2.1
  have htC : rep.terminal∈C := by simp [C,LocalCarrier.bases]
  have htMass := (rep.support _ htC).1
  let raw := component a rep.terminal (r:ℤ)
  have hRound : θ = H6RealRound.round raw := by
    unfold θ rounded raw
    rw [ite_eq_left htMass]
  have hraw : 0 < raw := by
    have hnn : 0 ≤ raw := component_nonneg a hn _ htMass _
    by_contra h
    have hz := le_antisymm (le_of_not_gt h) hnn
    rw [hRound,hz] at hθp
    simp [H6RealRound.round] at hθp
  let θQ := (H6RealRound.realLabel raw).value
  have hQeq : (θQ:ℝ)=θ := (H6RealRound.label_cast hraw).trans hRound.symm
  have hQt : 0<θQ := by apply (Rat.cast_pos (K := ℝ)).mp; rwa [hQeq]
  have hA : (62/17:ℝ)/θ ≤ A := by
    apply div_le_div_of_nonneg_right _ hθp.le
    have hh := rep.first_before
    unfold s
    linarith
  have hRank : ((C.card:ℝ)-1)*θ ≤ 1 := by
    have hlen : C.card = rep.pre.length+1 := by
      unfold C LocalCarrier.bases
      rw [List.toFinset_card_of_nodup (List.nodup_append.mp rep.nodup_all).1]
      simp
    rw [hlen,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact (weightSum_lower _ _ _ rep.theta_min).trans rep.first_before
  have hCharge : ∀ n∈S, score a (P*n)-(96/17:ℝ) ≤
      θ*((outsideTable a C θ L).eval (n:ℤ)/θ-A) := by
    intro n hn'
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn'
    obtain ⟨hkp,hkm,hHot,c,hkey⟩ := hT k hk
    rw [Nat.mul_div_cancel' (hPk k hk)]
    exact (literal_assigned_source_point a k r M c rep hkp hr hkm hn hc hHot hkey).1
  rw [cofactor_charge_sum T P hPk]
  have h := actual_tail_charge_cap a C S θQ L N A
    (fun n => score a (P*n)-(96/17:ℝ)) hn hc hQt
    (by rw [hQeq]; exact hsmall.le) hμ hN hC
    (by rw [hQeq]; exact hRank) (by rw [hQeq]; exact hA) hS
    (by rw [hQeq]; exact hCharge)
  simpa only [hQeq] using h

end Erdos708.H6ActualTailRows
#print axioms Erdos708.H6ActualTailRows.rows_pairwise
#print axioms Erdos708.H6ActualTailRows.rows_valid
#print axioms Erdos708.H6ActualTailRows.eval_cast
#print axioms Erdos708.H6ActualTailRows.footprint_cast
#print axioms Erdos708.H6ActualTailRows.actual_row_cap_mass
#print axioms Erdos708.H6ActualTailRows.actual_tail_source_moment
#print axioms Erdos708.H6ActualTailRows.actual_tail_charge_cap
#print axioms Erdos708.H6ActualTailRows.assigned_group_tail_source
