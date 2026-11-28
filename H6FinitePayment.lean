module

public import MaxRankSemantics
public import ActualMissSemantics
public import H6PointwiseCombine

@[expose] public section


namespace H6Finite

theorem actualMiss_positive (b : Band) (hb : bandCheck b = true) (xs : List Rat) :
    0 < actualOutsideMiss b xs := by
  simp only [bandCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at hb
  obtain ⟨_,_,_,hn,hd,_,_⟩ := hb.1.1.1.1
  have hh : 0 < b.α.value ∧ b.α.value < 1 := by
    unfold Q.value
    have hd' : (0:ℚ) < b.α.d := by exact_mod_cast hn.trans hd
    refine ⟨div_pos (by exact_mod_cast hn) hd',?_⟩
    apply (div_lt_one hd').2
    exact_mod_cast hd
  induction xs with
  | nil => norm_num [actualOutsideMiss]
  | cons x xs ih =>
    have hx' : eligibleProbabilityCoordinate (bandLower b) x ≤ 1 := min_le_right _ _
    have h := mul_le_mul_of_nonneg_left hx' hh.1.le
    change 0 < (1-b.α.value*eligibleProbabilityCoordinate (bandLower b) x) * actualOutsideMiss b xs
    exact mul_pos (by linarith only [h,hh.2]) ih


def rankPayment (b : Band) (t : DyadicLabel) (_c : Cell) (h : Nat) : ℚ :=
  paymentAtRank κ.value (Hstar.value/b.K.value)
    (basicHot ⟨t.coin,tcScale⟩) h

def rankSourceMajorant (t : DyadicLabel) (c : Cell) (h : Nat) : ℚ :=
  let θ : Q := ⟨t.coin,tcScale⟩
  let ss : Q := ⟨c.w+t.coin,tcScale⟩
  let a := aScore θ ss
  let m := qfloor a+1
  let v := qfloor (qdiv (qmul (natQ c.r) a) (natQ (c.r-1)))
  momentAtRank (momentBaseValue θ a c.r v) (m-c.r) h

/-- Same witnessed finite carrier data give the full pointwise signed
    upper bound for a supplied true normalized source charge. The
    chosen moment order and computed miss-probability bin never differ. -/
theorem checked_finite_payment
    (t : DyadicLabel) (ls : List DyadicLabel)
    (ht : t.valid) (hcut : (1:Rat)/32 ≤ t.value)
    (hvalid : ∀ d∈ls, d.valid) (hmin : ∀ d∈ls, t.value ≤ d.value)
    (hprev : (ls.map DyadicLabel.value).sum ≤ 1)
    (hcross : 1 < (ls.map DyadicLabel.value).sum+t.value) :
    let h := ls.length+1
    let gap : Rat := (ls.map DyadicLabel.value).sum+t.value-1
    ∃ (b : Band) (d : Nat) (cells : List Cell) (c : Cell),
      b ∈ [band0,band1,band2,band3,band4] ∧ bandCheck b = true ∧
      bandLower b ≤ t.value ∧
      (t.value < 2*bandLower b ∨ bandLower b = (1:Rat)/2 ∧ t.value=1) ∧
      c ∈ cells ∧ c.w = (ls.map DyadicLabel.coin).sum ∧
      cellCheck primes b t.coin d c = true ∧
      0<rankPayment b t c h ∧
      ∀ (xs : List Rat), (∀ x∈xs, 0≤x) → ∀ (u:Rat), cappedMass t.value xs≤u →
        0≤u → ∀ (charge T : ℝ), 0≤charge →
        charge≤(rankSourceMajorant t c h:ℝ) → ((gap+u:Rat):ℝ)≤T →
        (charge/(rankPayment b t c h:ℝ))*(1-(u:ℝ)/(b.K.value:ℝ)) ≤
        ((((b.billionths:Rat)/10^9:Rat):ℝ))*T*
          (((b.α.value^h*actualOutsideMiss b xs : Rat):ℝ)) := by
  have hj := (finite_carrier_coordinates t ls ht hcut hvalid hmin hprev hcross).1
  obtain ⟨b,d,cells,c,hb,hBand,hθ,hup,hc,hw,hRank,hCell,hbin⟩ :=
    actual_carrier_with_miss t ls ht hcut hvalid hmin hprev hcross
  obtain ⟨hp,hBudget⟩ := checked_max_rank_budget hj hBand hCell hRank
  refine ⟨b,d,cells,c,hb,hBand,hθ,hup,hc,hw,hCell,hp,?_⟩
  intro xs hxs u hcap hu charge T hc0 hcε hT
  have hBandNum := hBand
  simp only [bandCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at hBandNum
  obtain ⟨_,hKn,hKd,hαn,hαnd,_,_⟩ := hBandNum.1.1.1.1
  have hK : 0<b.K.value := by unfold Q.value; positivity
  have hαd := hαn.trans hαnd
  have hα : 0<b.α.value := by unfold Q.value; positivity
  have hm := actualMiss_positive b hBand xs
  have hg : 0 < (ls.map DyadicLabel.value).sum+t.value-1 := sub_pos.mpr hcross
  have hpR : (0:ℝ)< (rankPayment b t c (ls.length+1):ℝ) := by exact_mod_cast hp
  have hαR : (0:ℝ)<(b.α.value:ℝ) := by exact_mod_cast hα
  have hmR : (0:ℝ)<(actualOutsideMiss b xs:ℝ) := by exact_mod_cast hm
  have hKR : (0:ℝ)<(b.K.value:ℝ) := by exact_mod_cast hK
  have hgR : (0:ℝ)<(((ls.map DyadicLabel.value).sum+t.value-1:Rat):ℝ) := by exact_mod_cast hg
  have huR : (0:ℝ)≤(u:ℝ) := by exact_mod_cast hu
  have hγ : (0:ℝ)≤(((b.billionths:Rat)/10^9:Rat):ℝ) := by positivity
  have hActualHead (hU : (u:ℝ)<(b.K.value:ℝ)) :
      ((1-(u:ℝ)/(b.K.value:ℝ))/(((((ls.map DyadicLabel.value).sum+t.value-1:Rat):ℝ))+(u:ℝ)))/
          (actualOutsideMiss b xs:ℝ) ≤ (((c.outsideCeil:Rat)/(fixedScale:Rat):Rat):ℝ) := by
    have hUR : u<b.K.value := by exact_mod_cast hU
    obtain ⟨k,_,_,_,_,hb⟩ := hbin xs hxs u hcap hu hUR
    rw [←div_eq_mul_inv] at hb
    exact_mod_cast hb
  have hActualBudget :
      ((rankSourceMajorant t c (ls.length+1):ℝ)/
        ((rankPayment b t c (ls.length+1):ℝ)*(b.α.value:ℝ)^(ls.length+1)))*
          (((c.outsideCeil:Rat)/(fixedScale:Rat):Rat):ℝ) ≤
        (((b.billionths:Rat)/10^9:Rat):ℝ) := by
    change (rankSourceMajorant t c (ls.length+1)/
      (rankPayment b t c (ls.length+1)*b.α.value^(ls.length+1)))*
        ((c.outsideCeil:Rat)/(fixedScale:Rat)) ≤ (b.billionths:Rat)/10^9 at hBudget
    exact_mod_cast hBudget
  have hTR : (((ls.map DyadicLabel.value).sum+t.value-1:Rat):ℝ)+(u:ℝ)≤T := by
    simpa only [Rat.cast_add] using hT
  simpa only [Rat.cast_mul,Rat.cast_pow] using
    Erdos708.H6PointwiseCombine.combine_finite_signed _ _ _ _ _ _ _ _ _ _ _
      (ls.length+1) hc0 hcε hpR hαR hmR hγ hgR huR hKR hTR hActualHead hActualBudget

end H6Finite
#print axioms H6Finite.checked_finite_payment
