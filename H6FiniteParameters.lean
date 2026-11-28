module

public import H6NormalizedSourceBound
public import H6FinitePayment

@[expose] public section


namespace H6Finite
open Erdos708.H6HotPrefix

theorem checkedParameters (b : Band) (t : DyadicLabel) (c : Cell) (d h : ℕ)
    (hc : cellCheck primes b t.coin d c = true) (hrank : h≤heightAt d c.w)
    (ht : 0<t.coin)
    (hs : (⟨c.w+t.coin,tcScale⟩:Q).value≤1+(⟨t.coin,tcScale⟩:Q).value) :
    let θ : Q := ⟨t.coin,tcScale⟩
    let ss : Q := ⟨c.w+t.coin,tcScale⟩
    let a := aScore θ ss
    let r := c.r
    let A : ℝ := (a.value:ℝ)
    let v := qfloor (qdiv (qmul (natQ r) a) (natQ (r-1)))
    2≤r ∧ (r:ℝ)-1≤A ∧ r≤v ∧ A≤(v:ℝ) ∧
      ((r:ℝ)-1)*(v:ℝ)≤(r:ℝ)*A ∧ (r:ℝ)*A≤((r:ℝ)-1)*((v:ℝ)+1) ∧
      (Nat.floor A+1-r)+h≤primes.length ∧
      basicHot θ+h≤primes.length ∧
      (a.value:ℝ) = ((96/17:ℝ)-1+(θ.value:ℝ)-(ss.value:ℝ))/(θ.value:ℝ) := by
  intro θ ss a r A v
  have hθd:0<θ.d := by change 0<tcScale; decide
  have hsD:0<ss.d := by change 0<tcScale; decide
  have Hθn:0<θ.n := ht
  have hav : (a.value:ℝ) = ((96/17:ℝ)-1+(θ.value:ℝ)-(ss.value:ℝ))/(θ.value:ℝ) := by
    have h := congrArg (fun q:ℚ => (q:ℝ)) (aScore_value_eq θ ss hθd hsD hs)
    norm_num [T,Q.value] at h ⊢
    simpa using h
  have hAden : 0<a.d := by
    change 0<(qdiv (qsub (qadd (qsub T one) θ) ss) θ).d
    simp only [qadd,qsub,qdiv]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hθd) hsD) Hθn
  have hθn : 0<θ.value := by unfold Q.value; positivity
  have he := hc
  unfold cellCheck at he
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at he
  have hnum := he.1.1.1.1.1
  have ha0 := he.1.1.1.1.2
  have ha1 := he.1.1.1.2
  have hr : 2≤r := hnum.2.2.2.2.1
  have hrv : r≤v := hnum.2.2.2.2.2.2.1
  have hrange : qfloor a+1+c.h≤primes.length := hnum.2.2.2.2.2.2.2.1
  have hhot : basicHot θ+c.h≤primes.length := hnum.2.2.2.2.2.2.2.2
  have hrank' : h≤c.h := by rw [hnum.2.2.1]; exact hrank
  have ha₀ : (r:ℝ)-1≤A := by
    have hq := of_decide_eq_true ha0
    change (r-1)*a.d≤a.n*1 at hq
    have hR : (((r-1:Nat):ℝ)*(a.d:ℝ))≤(a.n:ℝ) := by exact_mod_cast (by simpa using hq)
    have hR' : (((r-1:Nat):ℝ))≤(a.value:ℝ) := by
      simp only [Q.value,Rat.cast_div,Rat.cast_natCast]
      exact (le_div_iff₀ (by exact_mod_cast hAden)).2 hR
    simpa [A,Nat.cast_sub (by omega : 1≤r)] using hR'
  have ha₁ : A≤(v:ℝ) := by
    have hq := of_decide_eq_true ha1
    change a.n*1<v*a.d at hq
    have hR : (a.n:ℝ)<(v:ℝ)*(a.d:ℝ) := by exact_mod_cast (by simpa using hq)
    have hR' : (a.value:ℝ)<(v:ℝ) := by
      simp only [Q.value,Rat.cast_div,Rat.cast_natCast]
      exact (div_lt_iff₀ (by exact_mod_cast hAden)).2 hR
    exact hR'.le
  have hd : 0 < (qdiv (qmul (natQ r) a) (natQ (r-1))).d := by
    change 0<1*a.d*(r-1)
    exact Nat.mul_pos (Nat.mul_pos (by decide) hAden) (by omega)
  have hf : Nat.floor ((r:ℝ)*A/((r:ℝ)-1))=v := by
    have hv := actual_Q_natFloor (qdiv (qmul (natQ r) a) (natQ (r-1))) hd
    have hrepr :
      ((qdiv (qmul (natQ r) a) (natQ (r-1))).value:ℝ) =
        (r:ℝ)*A/((r:ℝ)-1) := by
      rw [Q.value,Rat.cast_div]
      change (Rat.cast ((r*a.n*1:ℕ):Rat):ℝ)/(Rat.cast ((1*a.d*(r-1):ℕ):Rat):ℝ) =
        (r:ℝ)*A/((r:ℝ)-1)
      simp only [Rat.cast_natCast,Nat.cast_mul,Nat.cast_one,one_mul,mul_one,
        Nat.cast_sub (by omega : 1≤r),A,Q.value,Rat.cast_div]
      push_cast
      rw [div_mul_eq_div_div]
      ring
    rw [hrepr] at hv
    exact hv
  have hp : (0:ℝ)<(r:ℝ)-1 := by
    have : (2:ℝ)≤(r:ℝ) := by exact_mod_cast hr
    linarith
  have hpos : 0≤(r:ℝ)*A/((r:ℝ)-1) := by
    have : (0:ℝ)≤A := by linarith only [ha₀,hp]
    positivity
  have hl := Nat.floor_le hpos
  have hu := Nat.lt_floor_add_one ((r:ℝ)*A/((r:ℝ)-1))
  rw [hf] at hl hu
  have hl' := (le_div_iff₀ hp).1 hl
  have hu' := (div_lt_iff₀ hp).1 hu
  have hm : Nat.floor A=qfloor a := actual_Q_natFloor a hAden
  refine ⟨hr,ha₀,hrv,ha₁,by simpa [mul_comm] using hl',by simpa [mul_comm] using hu'.le,
    ?_,hhot.trans' (Nat.add_le_add_left hrank' _),hav⟩
  rw [hm]
  omega

theorem physical_hot_index (t : DyadicLabel) (h : 0<t.coin) :
    basicHot ⟨t.coin,tcScale⟩ =
      Nat.floor (((96/17:ℝ)-2)/((⟨t.coin,tcScale⟩:Q).value:ℝ))+1 := by
  let θ : Q := ⟨t.coin,tcScale⟩
  let u := qdiv (qsub T (natQ 2)) θ
  have hd : 0<u.d := by
    change 0 < (qsub T (natQ 2)).d * t.coin
    exact Nat.mul_pos (by decide) h
  have hh := actual_Q_natFloor u hd
  have hh' : (u.value:ℝ)=((96/17:ℝ)-2)/(θ.value:ℝ) := by
    norm_num [u,θ,qdiv,qsub,natQ,T,Q.value,tcScale]
    ring
  rw [hh'] at hh
  unfold basicHot
  rw [hh]

open scoped BigOperators
open Erdos708.H6 Erdos708.H6ActualCarriers Erdos708.H6CarrierKeys
open Erdos708.H6DenseTransport Erdos708.H6SignedAnnulus
open Erdos708.H6LiteralLocalization Erdos708.H6NormalizedSourceBound

theorem original_finite_charge_at_cell (a : PrimeTable) (M k : ℕ)
    (rep : LocalCarrier a k) (hk:0<k) (hkM:k≤M)
    (hna:a.Nonneg) (hca:a.Capped) (hMass:recMass a≤(1025/1024:ℝ))
    (S : Finset ℕ) (hS:∀ n∈S,0<n ∧ n≤M ∧ (96/17:ℝ)<score a n ∧
      ∃ q : LocalCarrier a n, q.key=rep.key)
    (b : Band) (t : DyadicLabel) (d : ℕ) (c : Cell)
    (hCell:cellCheck primes b t.coin d c=true) (hRank:rep.bases.card≤heightAt d c.w)
    (hCoin:0<t.coin)
    (hθ : ((⟨t.coin,tcScale⟩:Q).value:ℝ)=rounded a k rep.terminal)
    (hs : ((⟨c.w+t.coin,tcScale⟩:Q).value:ℝ)=
      Erdos708.H6SourceCrossing.weightSum (rounded a k) rep.pre+rounded a k rep.terminal) :
    let P := carrierProduct k rep.bases
    (∑ n∈S,(score a n-(96/17:ℝ)))/(((M/P:ℕ):ℝ)*density rep.bases.toList)≤
      (rankSourceMajorant t c rep.bases.card:ℝ) := by
  let θ : Q := ⟨t.coin,tcScale⟩
  let ss : Q := ⟨c.w+t.coin,tcScale⟩
  let A := aScore θ ss
  let v := qfloor (qdiv (qmul (natQ c.r) A) (natQ (c.r-1)))
  have hs' : ss.value ≤ 1+θ.value := by
    have hR : (ss.value:ℝ)≤1+(θ.value:ℝ) := by rw [hs,hθ]; linarith [rep.first_before]
    exact_mod_cast hR
  have h := checkedParameters b t c d rep.bases.card hCell hRank hCoin hs'
  change
    2≤c.r ∧ (c.r:ℝ)-1≤(A.value:ℝ) ∧ c.r≤v ∧ (A.value:ℝ)≤(v:ℝ) ∧
    ((c.r:ℝ)-1)*(v:ℝ)≤(c.r:ℝ)*(A.value:ℝ) ∧
    (c.r:ℝ)*(A.value:ℝ)≤((c.r:ℝ)-1)*((v:ℝ)+1) ∧
    (Nat.floor (A.value:ℝ)+1-c.r)+rep.bases.card≤primes.length ∧
    basicHot θ+rep.bases.card≤primes.length ∧
    (A.value:ℝ)=((96/17:ℝ)-1+(θ.value:ℝ)-(ss.value:ℝ))/(θ.value:ℝ) at h
  obtain ⟨hr,ha,hrv,hav,hal,hau,hh,_,he⟩ := h
  have hek := he
  rw [hθ,hs] at hek
  have hFinal := assigned_group_finite_source a M k rep hk hkM hna hca hMass S hS c.r v
    (by dsimp; rw [←hek]; exact ⟨hr,ha,hrv,hav,hal,hau,hh⟩)
  dsimp at hFinal
  rw [←hek,←hθ] at hFinal
  have hAd : 0<A.d := by
    change 0<(((17*1)*tcScale)*tcScale)*t.coin
    exact Nat.mul_pos (by decide) hCoin
  have hfloor := actual_Q_natFloor A hAd
  rw [hfloor] at hFinal
  have hj := epsilon_eq_checked_moment θ A rep.bases.card (qfloor A+1) c.r v hrv
  have hStar : (Hstar.value:ℝ)=1025/1024 := by norm_num [Hstar,Q.value]
  rw [hStar] at hj
  rw [hj] at hFinal
  exact hFinal

end H6Finite
#print axioms H6Finite.checkedParameters

#print axioms H6Finite.physical_hot_index
#print axioms H6Finite.original_finite_charge_at_cell
