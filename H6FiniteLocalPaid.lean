module

public import H6ActualFiniteTarget
public import H6ActualIntervalPayment
public import H6FiniteParameters
public import LocalCarrierCell

@[expose] public section


open scoped BigOperators
namespace Erdos708.H6FiniteLocalPaid
open Erdos708.H6 Erdos708.H6ActualCarriers Erdos708.H6CarrierKeys Erdos708.H6RoundedRows
open Erdos708.H6LiteralLocalization Erdos708.H6ComplementMinimum Erdos708.H6SignedAnnulus
open Erdos708.H6OriginalSiteCap Erdos708.H6CommonPayment Erdos708.H6DenseTransport
open Erdos708.H6ActualFiniteTarget Erdos708.H6ActualIntervalPayment H6Finite

/-- For each genuine finite carrier, the same chosen checked band/cell
supplies both its original lower interval payment and original upper
pointwise payment. No separate source, target, or rank oracle. -/
theorem finite_local_paid
    (a : PrimeTable) (M k : ℕ) (rep : LocalCarrier a k)
    (hk:0<k) (hkM:k≤M) (hHot:(96/17:ℝ)<score a k)
    (hn:a.Nonneg) (hc:a.Capped) (hMass:recMass a≤(1025/1024:ℝ))
    (S : Finset ℕ) (hS:∀ n∈S,0<n ∧ n≤M ∧ (96/17:ℝ)<score a n ∧
      ∃ q : LocalCarrier a n, q.key=rep.key)
    (hLarge:(1:ℝ)/32≤rounded a k rep.terminal) :
    let C := rep.bases
    let θ := rounded a k rep.terminal
    let P := carrierProduct k C
    let J := complement C (Nat.floor (((96/17:ℝ)-2)/θ))
    let L := M/(P*J)
    let V := outsideTable a C θ L
    let Q := ∑ n∈S,(score a n-(96/17:ℝ))
    let charge := Q/(((M/P:ℕ):ℝ)*density C.toList)
    ∃ b : Band, b∈[band0,band1,band2,band3,band4] ∧ (bandLower b:ℝ)≤θ ∧
      ∃ lam : ℝ, 0<lam ∧
      (∀ x0:ℤ, Q/(16/17:ℝ)≤∑ x∈anchoredBank x0 M P 1 C.toList,
        (lam*charge*(1-V.eval x/(b.K.value:ℝ)))) ∧
      ∀ x:ℤ, x≠0 → (∀ p∈C,x.natAbs.factorization p=k.factorization p) →
        let E := eligibleAt (fun p : a.bases=>full x.natAbs p.val) L \ onSupport a C
        let T := max ((∑ p∈a.bases,signedRounded a p x)-1) 0
        lam*charge*(1-V.eval x/(b.K.value:ℝ))≤
          (((b.billionths:ℚ)/10^9:ℚ):ℝ)*T*
            ((b.α.value:ℝ)^C.card*
              ∏ p∈E,(1-(b.α.value:ℝ)*min (signedRounded a p.val x/(bandLower b:ℝ)) 1)) := by
  classical
  intro C θ P J L V Q charge
  let t := Erdos708.H6LocalCarrierCell.terminalLabel rep
  let ls := Erdos708.H6LocalCarrierCell.precedingLabels rep
  let gap : ℚ := (ls.map DyadicLabel.value).sum+t.value-1
  obtain ⟨b,d,cells,cp,hb,hBand,hLower,hUpper,hcp,hw,hr,hRank,hCell,hCoin,htR,hθ,hs,hg,hPay,hUpperPoint⟩ :=
    Erdos708.H6LocalCarrierCell.local_checked_finite_payment a k rep hk hn hc hLarge
  have htVal : 0≤t.value := by
    have h : (0:ℝ)≤(t.value:ℝ) := by rw [htR]; exact rep.theta_pos.le
    exact_mod_cast h
  have hgap : 0≤gap := by
    have h : (0:ℝ)≤(gap:ℝ) := by rw [hg]; exact sub_nonneg.mpr rep.first_after.le
    exact_mod_cast h
  have hBnum := hBand
  simp only [bandCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at hBnum
  obtain ⟨_,hKn,hKd,_,_,_,_⟩ := hBnum.1.1.1.1
  have hKr : 0<(b.K.value:ℝ) := by unfold H6Finite.Q.value; positivity
  have hpayR : (0:ℝ)< (rankPayment b t cp C.card:ℝ) := by exact_mod_cast hPay
  let lam : ℝ := 1/(rankPayment b t cp C.card:ℝ)
  have hnQ : 0≤Q := Finset.sum_nonneg (fun n h => sub_nonneg.mpr (hS n h).2.2.1.le)
  have hprim : C⊆k.primeFactors := fun p hp => (rep.support p hp).2
  have hρ := Erdos708.H6DensityPayment.literal_density_pos C (fun p hp => Nat.prime_of_mem_primeFactors (hprim hp))
  have hcharge : 0≤charge := div_nonneg hnQ (mul_nonneg (Nat.cast_nonneg _) hρ.le)
  have hcap := original_finite_charge_at_cell a M k rep hk hkM hn hc hMass S hS b t d cp
       hCell hRank hCoin hθ hs
  have hcheck := checkedParameters b t cp d C.card hCell hRank hCoin (by
    have h₀ : (((⟨cp.w+t.coin,tcScale⟩:H6Finite.Q).value):ℝ)≤
         1+(((⟨t.coin,tcScale⟩:H6Finite.Q).value):ℝ) := by
      rw [hs,hθ]; linarith [rep.first_before]
    exact_mod_cast h₀)
  have hr0 := hcheck.2.2.2.2.2.2.2.1
  have hIndex := physical_hot_index t hCoin
  rw [hθ] at hIndex
  have hLowerR : (bandLower b:ℝ)≤θ := by
    change (bandLower b:ℝ)≤rounded a k rep.terminal
    rw [←htR]
    exact_mod_cast hLower
  refine ⟨b,hb,hLowerR,lam,div_pos (by norm_num) hpayR,?_,?_⟩
  · intro x0
    exact original_finite_interval_payment a M k x0 rep hk hkM hn hc hHot hMass Q hnQ
      b t cp hKr hpayR hIndex hr0
  · intro x hx hX
    have h := original_finite_target a M k rep hk hn hc x hx hX b t cp gap hgap htVal htR hg
      charge hcharge hcap (fun xs hx u hm hu T hT => hUpperPoint xs hx u hm hu charge T hcharge hcap hT)
    have hh : charge/(rankPayment b t cp C.card:ℝ) = lam*charge := by
      unfold lam
      ring
    dsimp only [] at h
    rw [hh] at h
    exact h

end Erdos708.H6FiniteLocalPaid
#print axioms Erdos708.H6FiniteLocalPaid.finite_local_paid
