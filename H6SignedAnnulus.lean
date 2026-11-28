module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section



namespace Erdos708.H6SignedAnnulus

def siteWindow (L : ℤ) (M : ℕ) : Finset ℤ := Finset.Ioc L (L + M)

noncomputable def countMultiples (L : ℤ) (M q : ℕ) : ℝ :=
  ((siteWindow L M).filter (fun x => (q : ℤ) ∣ x)).card

theorem signed_quotient_error (L : ℤ) (M q : ℕ) (hq : 0 < q) :
    |((((L + (M : ℤ)) / (q : ℤ) - L / (q : ℤ)) : ℤ) : ℝ) -
       (M : ℝ) / (q : ℝ)| < 1 := by
  have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hL := Int.mul_ediv_add_emod L (q : ℤ)
  have hR := Int.mul_ediv_add_emod (L + (M : ℤ)) (q : ℤ)
  have hpL := Int.emod_nonneg L (Int.ne_of_gt hqz)
  have hpR := Int.emod_nonneg (L + (M : ℤ)) (Int.ne_of_gt hqz)
  have hmL := Int.emod_lt_of_pos L hqz
  have hmR := Int.emod_lt_of_pos (L + (M : ℤ)) hqz
  have hi : ((L + (M : ℤ)) / (q : ℤ) - L / (q : ℤ)) * (q : ℤ) =
      (M : ℤ) + (L % (q : ℤ) - (L + (M : ℤ)) % (q : ℤ)) := by
    rw [Int.sub_mul]
    ring_nf at hL hR ⊢
    linarith only [hL, hR]
  have hj : (((((L + (M : ℤ)) / (q : ℤ) - L / (q : ℤ)) : ℤ) : ℝ) * (q : ℝ)) =
      (M : ℝ) + (((L % (q : ℤ)) : ℤ) : ℝ) -
      ((((L + (M : ℤ)) % (q : ℤ)) : ℤ) : ℝ) := by
    norm_cast
    linarith only [hi]
  have hbot : -(q : ℝ) < (((L % (q : ℤ)) : ℤ) : ℝ) -
      ((((L + (M : ℤ)) % (q : ℤ)) : ℤ) : ℝ) := by
    have p : (0 : ℝ) ≤ ((L % (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hpL
    have m : (((L + (M : ℤ)) % (q : ℤ) : ℤ) : ℝ) < (q : ℝ) := by exact_mod_cast hmR
    linarith only [p,m]
  have htop : (((L % (q : ℤ)) : ℤ) : ℝ) -
      ((((L + (M : ℤ)) % (q : ℤ)) : ℤ) : ℝ) < (q : ℝ) := by
    have p : (0 : ℝ) ≤ (((L + (M : ℤ)) % (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hpR
    have m : ((L % (q : ℤ) : ℤ) : ℝ) < (q : ℝ) := by exact_mod_cast hmL
    linarith only [p,m]
  have hx : ((((L + (M : ℤ)) / (q : ℤ) - L / (q : ℤ)) : ℤ) : ℝ) -
        (M : ℝ)/(q : ℝ) =
      ((((L % (q : ℤ)) : ℤ) : ℝ) - ((((L + (M : ℤ)) % (q : ℤ)) : ℤ) : ℝ))/(q : ℝ) := by
    apply (eq_div_iff hqr.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hqr.ne', hj]
    ring
  rw [hx,abs_lt]
  refine ⟨(lt_div_iff₀ hqr).2 ?_, (div_lt_iff₀ hqr).2 ?_⟩
  · simpa using hbot
  · simpa using htop

theorem signed_count_error (L : ℤ) (M q : ℕ) (hq : 0 < q) :
    |countMultiples L M q - (M : ℝ) / (q : ℝ)| < 1 := by
  have hpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have f (x : ℤ) : ⌊(x : ℚ)/((q : ℤ) : ℚ)⌋ = x/(q : ℤ) := by
    simpa only [Int.cast_natCast] using Rat.floor_intCast_div_natCast x q
  have ht := Int.Ioc_filter_dvd_card L (L+(M : ℤ)) hpos
  rw [f (L+(M : ℤ)), f L] at ht
  have hnon : 0 ≤ (L + (M : ℤ))/(q : ℤ) - L/(q : ℤ) := by
    have hle : L ≤ L + (M : ℤ) := by omega
    have hf := Int.ediv_le_ediv hpos hle
    omega
  rw [max_eq_left hnon] at ht
  have hr : countMultiples L M q =
      ((((L + (M : ℤ)) / (q : ℤ) - L / (q : ℤ)) : ℤ) : ℝ) := by
    unfold countMultiples siteWindow
    exact_mod_cast ht
  rw [hr]
  exact signed_quotient_error L M q hq

noncomputable def density : List ℕ → ℝ
  | [] => 1
  | p :: ps => (1 - 1/(p : ℝ)) * density ps

/-- Literal recursive inclusion-exclusion expansion of the positive
    multiples count, before proving a specific source's cofactor admission. -/
noncomputable def excludeCount (L : ℤ) (M P : ℕ) : List ℕ → ℝ
  | [] => countMultiples L M P
  | p :: ps => excludeCount L M P ps - excludeCount L M (P*p) ps

theorem excludeCount_error (L : ℤ) (M P : ℕ) (hP : 0 < P) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 0 < p) :
    |excludeCount L M P ps - (M : ℝ)/(P : ℝ)*density ps| ≤ (2 : ℝ)^ps.length := by
  induction ps generalizing P with
  | nil =>
    simpa [excludeCount, density] using (signed_count_error L M P hP).le
  | cons p ps ih =>
    have hpos : 0 < p := hp p (by simp)
    have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpos
    have ht : ∀ q ∈ ps, 0 < q := fun q hq => hp q (by simp [hq])
    have ha := ih P hP ht
    have hb := ih (P*p) (Nat.mul_pos hP hpos) ht
    have hm :
        (M : ℝ)/(P : ℝ)*density (p::ps) =
          (M : ℝ)/(P : ℝ)*density ps - (M : ℝ)/((P*p : ℕ) : ℝ)*density ps := by
      simp only [density, Nat.cast_mul, div_mul_eq_div_div, one_div]
      rw [div_eq_mul_inv ((M:ℝ)/(P:ℝ))]
      ring
    rw [excludeCount, hm]
    have hdiff : (excludeCount L M P ps - excludeCount L M (P*p) ps) -
        ((M : ℝ)/(P : ℝ)*density ps - (M : ℝ)/((P*p : ℕ) : ℝ)*density ps)
        = (excludeCount L M P ps - (M : ℝ)/(P : ℝ)*density ps) -
          (excludeCount L M (P*p) ps - (M : ℝ)/((P*p : ℕ) : ℝ)*density ps) := by ring
    rw [hdiff]
    have ht := abs_sub_le
      (excludeCount L M P ps - (M : ℝ)/(P : ℝ)*density ps) (0 : ℝ)
      (excludeCount L M (P*p) ps - (M : ℝ)/((P*p : ℕ) : ℝ)*density ps)
    simp only [sub_zero, zero_sub, abs_neg] at ht
    apply ht.trans
    simpa [List.length_cons, pow_succ, mul_two] using add_le_add ha hb

theorem excludeCount_two_sided (L : ℤ) (M P : ℕ) (hP : 0 < P) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 0 < p) :
    (M : ℝ)/(P : ℝ)*density ps - (2 : ℝ)^ps.length ≤ excludeCount L M P ps ∧
    excludeCount L M P ps ≤ (M : ℝ)/(P : ℝ)*density ps + (2 : ℝ)^ps.length := by
  obtain ⟨ha,hb⟩ := abs_le.mp (excludeCount_error L M P hP ps hp)
  exact ⟨by linarith only [ha], by linarith only [hb]⟩

noncomputable def anchoredBank (L : ℤ) (M B d : ℕ) (ps : List ℕ) : Finset ℤ := by
  classical
  exact (siteWindow L M).filter (fun x =>
    (B : ℤ) ∣ x ∧ d ∣ (x / (B : ℤ)).natAbs ∧
    ∀ p ∈ ps, ¬p ∣ (x / (B : ℤ)).natAbs)

theorem anchoredBank_nil (L : ℤ) (M B d : ℕ) :
    anchoredBank L M B d [] = (siteWindow L M).filter (fun x => ((B*d : ℕ) : ℤ) ∣ x) := by
  classical
  ext x
  simp only [anchoredBank, Finset.mem_filter, List.not_mem_nil, false_implies, implies_true, and_true]
  rw [Nat.cast_mul]
  constructor
  · rintro ⟨hi,hb,hd⟩
    have hz : (d : ℤ) ∣ x/(B:ℤ) := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa using hd
    exact ⟨hi, (Int.dvd_ediv_iff_mul_dvd hb).1 hz⟩
  · rintro ⟨hi,hh⟩
    have hb : (B : ℤ) ∣ x := dvd_trans (dvd_mul_right _ _) hh
    have hz := (Int.dvd_ediv_iff_mul_dvd hb).2 hh
    exact ⟨hi, hb, by simpa using Int.natAbs_dvd_natAbs.2 hz⟩

theorem anchoredBank_cons_excluded (L : ℤ) (M B d p : ℕ) (ps : List ℕ) :
    anchoredBank L M B d (p::ps) =
      (anchoredBank L M B d ps).filter
        (fun x => ¬p ∣ (x / (B : ℤ)).natAbs) := by
  classical
  ext x
  simp only [anchoredBank, Finset.mem_filter]
  constructor
  · rintro ⟨hi,hb,hd,hall⟩
    exact ⟨⟨hi,hb,hd,fun q hq => hall q (by simp [hq])⟩, hall p (by simp)⟩
  · rintro ⟨⟨hi,hb,hd,ht⟩,hp⟩
    refine ⟨hi,hb,hd,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with h | h
    · subst q
      exact hp
    · exact ht q h

theorem anchoredBank_cons_included (L : ℤ) (M B d p : ℕ) (ps : List ℕ)
    (hdp : d.Coprime p) :
    anchoredBank L M B (d*p) ps =
      (anchoredBank L M B d ps).filter
        (fun x => p ∣ (x / (B : ℤ)).natAbs) := by
  classical
  ext x
  simp only [anchoredBank, Finset.mem_filter]
  constructor
  · rintro ⟨hI,hB,hdp',hps⟩
    have hd := dvd_trans (dvd_mul_right d p) hdp'
    have hp := dvd_trans (dvd_mul_left p d) hdp'
    exact ⟨⟨hI,hB,hd,hps⟩,hp⟩
  · rintro ⟨⟨hI,hB,hd,hps⟩,hp⟩
    exact ⟨hI,hB,hdp.mul_dvd_of_dvd_of_dvd hd hp,hps⟩

theorem anchoredBank_count (L : ℤ) (M B d : ℕ) (ps : List ℕ)
    (hpair : ps.Pairwise Nat.Coprime)
    (hd : ∀ p ∈ ps, d.Coprime p) :
    ((anchoredBank L M B d ps).card : ℝ) = excludeCount L M (B*d) ps := by
  classical
  induction ps generalizing d with
  | nil => simp [anchoredBank_nil, excludeCount, countMultiples]
  | cons p ps ih =>
    have hpair' := List.pairwise_cons.mp hpair
    have hdp := hd p (by simp)
    have htail : ∀ q ∈ ps, d.Coprime q := fun q hq => hd q (by simp [hq])
    have hnext : ∀ q ∈ ps, (d*p).Coprime q :=
      fun q hq => Nat.Coprime.mul_left (htail q hq) (hpair'.1 q hq)
    have ha := ih d hpair'.2 htail
    have hb := ih (d*p) hpair'.2 hnext
    have hc := Finset.card_filter_add_card_filter_not (s := anchoredBank L M B d ps)
      (fun x : ℤ => p ∣ (x / (B : ℤ)).natAbs)
    rw [← anchoredBank_cons_excluded, ← anchoredBank_cons_included L M B d p ps hdp] at hc
    have hr : ((anchoredBank L M B (d*p) ps).card : ℝ) +
        ((anchoredBank L M B d (p::ps)).card : ℝ) =
        ((anchoredBank L M B d ps).card : ℝ) := by exact_mod_cast hc
    rw [ha,hb] at hr
    rw [excludeCount, Nat.mul_assoc]
    linarith only [hr]

/-- Signed count in the actual interval restricted to B-multiples with none
    of the listed pairwise-coprime moduli dividing the real cofactor x/B. -/
theorem literal_annulus_error (L : ℤ) (M B : ℕ) (hB : 0 < B) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 0 < p) (hpair : ps.Pairwise Nat.Coprime) :
    |((anchoredBank L M B 1 ps).card : ℝ) - (M : ℝ)/(B : ℝ)*density ps| ≤
      (2 : ℝ)^ps.length := by
  rw [anchoredBank_count L M B 1 ps hpair (fun _ _ => Nat.coprime_one_left _)]
  simpa using excludeCount_error L M B hB ps hp

/-- For a divisor coprime to the carrier product, activation at the actual
signed site is exactly activation at the carrier's signed cofactor. -/
theorem outside_active_iff (x : ℤ) (P q : ℕ) (hx : (P : ℤ) ∣ x)
    (hc : q.Coprime P) : ((q : ℤ) ∣ x) ↔ q ∣ (x / (P : ℤ)).natAbs := by
  have hf : x.natAbs = P * (x/(P:ℤ)).natAbs := by
    calc
      x.natAbs = ((P:ℤ)*(x/(P:ℤ))).natAbs := congrArg Int.natAbs (Int.mul_ediv_cancel_of_dvd hx).symm
      _ = _ := by simp [Int.natAbs_mul]
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hf]
  exact ⟨hc.dvd_of_dvd_mul_left, fun hd => dvd_trans hd (dvd_mul_left _ _)⟩

theorem outsideBank_eq_filter (L : ℤ) (M P q : ℕ) (ps : List ℕ) (hc : q.Coprime P) :
    anchoredBank L M P q ps =
      (anchoredBank L M P 1 ps).filter (fun x => (q : ℤ) ∣ x) := by
  classical
  ext x
  simp only [anchoredBank, Finset.mem_filter, one_dvd, true_and]
  constructor
  · rintro ⟨hI,hP,hq,hex⟩
    exact ⟨⟨hI,hP,hex⟩, (outside_active_iff x P q hP hc).2 hq⟩
  · rintro ⟨⟨hI,hP,hex⟩,hq⟩
    exact ⟨hI,hP,(outside_active_iff x P q hP hc).1 hq,hex⟩

noncomputable def reciprocalMass (rs : List (ℕ × ℝ)) : ℝ :=
  (rs.map fun r => r.2/(r.1 : ℝ)).sum

noncomputable def weightedAnnulus (L : ℤ) (M P : ℕ) (ps : List ℕ)
    (rs : List (ℕ × ℝ)) : ℝ :=
  (rs.map fun r => r.2 * ((anchoredBank L M P r.1 ps).card : ℝ)).sum

/-- All outside increments at actual modulus q, weighted and truncated at
    q≤(M/P)/R, obey the source manuscript's signed-target error budget. -/
theorem weightedAnnulus_upper (L : ℤ) (M P : ℕ) (R : ℝ) (ps : List ℕ)
    (rs : List (ℕ × ℝ)) (hP : 0 < P) (_hR : 0 < R)
    (hp : ∀ p ∈ ps, 0 < p) (hp2 : ps.Pairwise Nat.Coprime)
    (hrs : ∀ r ∈ rs, 0 < r.1 ∧ 0 ≤ r.2 ∧
        (r.1 : ℝ) ≤ ((M : ℝ)/(P : ℝ))/R ∧
        ∀ p ∈ ps, r.1.Coprime p) :
    weightedAnnulus L M P ps rs ≤
      ((M : ℝ)/(P : ℝ))*reciprocalMass rs*(density ps + (2:ℝ)^ps.length/R) := by
  induction rs with
  | nil => simp [weightedAnnulus, reciprocalMass]
  | cons r rs ih =>
    have hr := hrs r (by simp)
    have htail : ∀ a ∈ rs, 0 < a.1 ∧ 0 ≤ a.2 ∧
        (a.1 : ℝ) ≤ ((M : ℝ)/(P : ℝ))/R ∧
        ∀ p ∈ ps, a.1.Coprime p := fun a ha => hrs a (by simp [ha])
    have ha := ih htail
    have hcount := (excludeCount_two_sided L M (P*r.1) (Nat.mul_pos hP hr.1) ps hp).2
    rw [← anchoredBank_count L M P r.1 ps hp2 hr.2.2.2] at hcount
    have he := mul_le_mul_of_nonneg_left hcount hr.2.1
    have hq : (0:ℝ) < (r.1:ℝ) := by exact_mod_cast hr.1
    have hm : 0 ≤ r.2/(r.1 : ℝ) := div_nonneg hr.2.1 hq.le
    have hpow : 0 ≤ (2 : ℝ)^ps.length := pow_nonneg (by norm_num) _
    have hqMul := mul_le_mul_of_nonneg_right hr.2.2.1 (mul_nonneg hm hpow)
    rw [show (r.1:ℝ)*(r.2/(r.1:ℝ)*(2:ℝ)^ps.length) = r.2*(2:ℝ)^ps.length by
      rw [← mul_assoc, mul_comm (r.1 : ℝ) (r.2/(r.1:ℝ)), div_mul_cancel₀ _ hq.ne']] at hqMul
    have hb : r.2 * ((anchoredBank L M P r.1 ps).card : ℝ) ≤
        ((M : ℝ)/(P : ℝ))*(r.2/(r.1:ℝ))*(density ps + (2:ℝ)^ps.length/R) := by
      refine he.trans ?_
      simp only [Nat.cast_mul, div_mul_eq_div_div] 
      simp only [div_eq_mul_inv] at hqMul ⊢
      nlinarith only [hqMul]
    simp only [weightedAnnulus, reciprocalMass, List.map_cons, List.sum_cons] at *
    linarith only [ha,hb]

/-- The signed target subtotal retains negative contributions. The
    formula is the count minus the outside-increment penalty; the weighted
    errors are controlled with the same physical set of signed sites. -/
theorem signed_annulus_subtotal (L : ℤ) (M P : ℕ) (R K : ℝ) (ps : List ℕ)
    (rs : List (ℕ × ℝ)) (hP : 0 < P) (hR : 0 < R) (hK : 0 < K)
    (hp : ∀ p ∈ ps, 0 < p) (hpair : ps.Pairwise Nat.Coprime)
    (hrs : ∀ r ∈ rs, 0 < r.1 ∧ 0 ≤ r.2 ∧
        (r.1 : ℝ) ≤ ((M : ℝ)/(P : ℝ))/R ∧
        ∀ p ∈ ps, r.1.Coprime p) :
    ((M : ℝ)/(P : ℝ)*density ps - (2 : ℝ)^ps.length) -
       ((M : ℝ)/(P : ℝ))*reciprocalMass rs*(density ps + (2:ℝ)^ps.length/R)/K ≤
       ((anchoredBank L M P 1 ps).card : ℝ) - weightedAnnulus L M P ps rs/K := by
  obtain ⟨ha,_⟩ := abs_le.mp (literal_annulus_error L M P hP ps hp hpair)
  have hb := weightedAnnulus_upper L M P R ps rs hP hR hp hpair hrs
  exact sub_le_sub (by linarith only [ha]) (div_le_div_of_nonneg_right hb hK.le)

end Erdos708.H6SignedAnnulus

#print axioms Erdos708.H6SignedAnnulus.signed_quotient_error
#print axioms Erdos708.H6SignedAnnulus.signed_count_error

#print axioms Erdos708.H6SignedAnnulus.excludeCount_error
#print axioms Erdos708.H6SignedAnnulus.excludeCount_two_sided

#print axioms Erdos708.H6SignedAnnulus.anchoredBank_count
#print axioms Erdos708.H6SignedAnnulus.literal_annulus_error

#print axioms Erdos708.H6SignedAnnulus.outside_active_iff
#print axioms Erdos708.H6SignedAnnulus.outsideBank_eq_filter
#print axioms Erdos708.H6SignedAnnulus.weightedAnnulus_upper

#print axioms Erdos708.H6SignedAnnulus.signed_annulus_subtotal
