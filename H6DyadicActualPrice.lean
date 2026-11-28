module

public import H6RationalAnalytic
public import H6RationalDyadic
public import H6CommonPayment
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section


/-! Pointwise original-tail price with rational constants and integer powers.
The source normalization and target valuation/cap inputs stay explicit. -/

open scoped BigOperators Nat

namespace Erdos708.H6DyadicActualPrice

private theorem ceil_pow_le {x r z : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) (hz : 0 ≤ z)
    (A B t : ℕ) (hB : 0 < B)
    (hX : x ≤ ((A : ℝ) / (B : ℝ))*((t : ℝ)+1))
    (hRoot : r^A ≤ z^B) :
    r^⌈x⌉₊ ≤ r*z^(t+1) := by
  have hB' : (0:ℝ) < (B:ℝ) := by exact_mod_cast hB
  have hsc : x*(B:ℝ) ≤ (A:ℝ)*((t:ℝ)+1) := by
    calc
      _ ≤ (((A:ℝ)/(B:ℝ))*((t:ℝ)+1))*(B:ℝ) :=
        mul_le_mul_of_nonneg_right hX hB'.le
      _ = _ := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hB'.ne']
  have hN : ⌈x⌉₊*B ≤ A*(t+1)+B := by
    have hc0 := Nat.ceil_lt_add_one hx
    have hc := mul_le_mul_of_nonneg_right hc0.le hB'.le
    exact_mod_cast (show ((⌈x⌉₊:ℕ):ℝ)*(B:ℝ) ≤ (A:ℝ)*((t:ℝ)+1)+(B:ℝ) by linarith)
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hpow : (r^⌈x⌉₊)^B ≤ (r*z^(t+1))^B := by
    calc
      _ = r^(⌈x⌉₊*B) := (pow_mul _ _ _).symm
      _ ≤ r^(A*(t+1)+B) := pow_le_pow_right₀ hr hN
      _ = (r^A)^(t+1)*r^B := by rw [pow_add,pow_mul]
      _ ≤ (z^B)^(t+1)*r^B := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (pow_nonneg hr0 _) hRoot _) (pow_nonneg hr0 _)
      _ = (r*z^(t+1))^B := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm B (t+1), mul_comm]
  exact le_of_not_gt (fun hh => (not_lt_of_ge hpow)
    (pow_lt_pow_left₀ hh (mul_nonneg hr0 (pow_nonneg hz _)) (Nat.ne_of_gt hB)))

/-- A finite literal eligible-outside product is bounded using the real
mass compaction from #1329, without floor or probability on valuations. -/
theorem miss_finset_pow {I : Type} (N : Finset I) (w : I → ℝ)
    {b u θ : ℝ} (hb : 0 < b) (hbθ : b ≤ θ)
    (hw : ∀ i ∈ N, 0 ≤ w i)
    (hCap : (∑ i ∈ N, min (w i) θ) ≤ u) :
    (3/5 : ℝ)^⌈u/b⌉₊ ≤ ∏ i ∈ N, (1-(2/5:ℝ)*min (w i / b) 1) := by
  let X := N.toList.map (fun i => min (w i / b) 1)
  have hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ⟨le_min (div_nonneg (hw i (Finset.mem_toList.mp hi)) hb.le) zero_le_one,
      min_le_right _ _⟩
  have hMass : X.sum ≤ (⌈u/b⌉₊ : ℕ) := by
    dsimp [X]
    rw [Finset.sum_map_toList]
    have hEach : ∀ i ∈ N, min (w i / b) 1 ≤ min (w i) θ / b := by
      intro i hi
      have hp : (1:ℝ) = b/b := (div_self hb.ne').symm
      rw [hp, min_div_div_right hb.le]
      exact div_le_div_of_nonneg_right (min_le_min_left _ hbθ) hb.le
    calc
      _ ≤ ∑ i ∈ N, min (w i) θ / b := Finset.sum_le_sum hEach
      _ = (∑ i ∈ N, min (w i) θ) / b := by simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ u / b := div_le_div_of_nonneg_right hCap hb.le
      _ ≤ (⌈u/b⌉₊ : ℕ) := Nat.le_ceil _
  have hp := H6RationalAnalytic.missProd_lower_of_mass
    (by norm_num : (0:ℝ) ≤ 2/5) (by norm_num : (2/5:ℝ) ≤ 1) X hX
    ⌈u/b⌉₊ (f := 0) le_rfl zero_lt_one (by simpa using hMass)
  unfold H6RationalAnalytic.missProd X at hp
  rw [List.map_map, Finset.prod_map_toList] at hp
  norm_num at hp
  exact hp

/-- The actual one-band event has enough mass for the reciprocal price
factor used by both omitted-tail regimes. -/
theorem actual_probability_inverse {I : Type} [Fintype I] [DecidableEq I]
    (C Q : Finset I) (hCQ : C ⊆ Q) (w : I → ℝ) {b u θ : ℝ}
    (hb : 0 < b) (hbθ : b ≤ θ) (hw : ∀ i ∈ Q \ C, 0 ≤ w i)
    (hCb : ∀ i ∈ C, b ≤ w i)
    (hCap : (∑ i ∈ Q \ C, min (w i) θ) ≤ u) :
    1 ≤ ((5/2:ℝ)^C.card*(5/3:ℝ)^⌈u/b⌉₊) *
      H6Bernoulli.probability (H6Bernoulli.bandProb (2/5) b w)
        (H6Bernoulli.carrierEvent C Q) := by
  rw [H6Bernoulli.bandCarrierEvent_probability hb w C Q hCQ hCb]
  have hP := miss_finset_pow (Q \ C) w hb hbθ hw hCap
  have hc : (5/2:ℝ)* (2/5:ℝ) = 1 := by norm_num
  have hm : (5/3:ℝ)* (3/5:ℝ) = 1 := by norm_num
  calc
    1 = (5/2:ℝ)^C.card*(5/3:ℝ)^⌈u/b⌉₊ *
        ((2/5:ℝ)^C.card*(3/5:ℝ)^⌈u/b⌉₊) := by
      rw [mul_mul_mul_comm, ←mul_pow, ←mul_pow, hc,hm,one_pow,one_pow,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hP (by positivity)) (by positivity)


noncomputable def chargeCap (t : ℕ) : ℝ := (17/16:ℝ)*(49/4)*(5/39:ℝ)^t
noncomputable def coeff : ℝ := 10*(17/16)*(49/4)*(5/2)*(5/3)
noncomputable def base (z : ℝ) : ℝ := (5/39)*(5/2)*z
noncomputable def reversePrice (h : ℕ) (u b : ℝ) : ℝ :=
  (5/2:ℝ)^h*(5/3:ℝ)^⌈u/b⌉₊
noncomputable def pointPay (c u : ℝ) : ℝ := 10*c*(1-u/(9/8))

private theorem scaled_charge_le {c z u b : ℝ} (h t A B : ℕ)
    (hb : 0 < b) (hz : 0 ≤ z) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hcCap : c ≤ chargeCap t) (hh : h ≤ t+1) (hB : 0 < B)
    (hSlope : u/b ≤ ((A:ℝ)/(B:ℝ))*((t:ℝ)+1))
    (hRoot : (5/3:ℝ)^A ≤ z^B) :
    10*c*reversePrice h u b ≤ coeff*z*(base z)^t := by
  have hMiss := ceil_pow_le (div_nonneg hu hb.le) (by norm_num : (1:ℝ) ≤ 5/3)
    hz A B t hB hSlope hRoot
  have hIncl : (5/2:ℝ)^h ≤ (5/2:ℝ)^(t+1) := pow_le_pow_right₀ (by norm_num) hh
  unfold reversePrice
  calc
    _ ≤ (10*chargeCap t)*((5/2:ℝ)^(t+1)*((5/3:ℝ)*z^(t+1))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hcCap (by norm_num))
        (mul_le_mul hIncl hMiss (by positivity) (by positivity)) (by positivity)
      exact mul_nonneg (by norm_num) (hc.trans hcCap)
    _ = _ := by simp only [chargeCap, coeff, base, pow_succ, mul_pow]; ring

private theorem pay_scaled_large {c z C u b s : ℝ} (h t A B : ℕ)
    (hb : 0 < b) (hz : 0 ≤ z) (hu : (9/16:ℝ) ≤ u) (huK : u < 9/8)
    (hs : 0 ≤ s-1) (hc : 0 ≤ c) (hcCap : c ≤ chargeCap t) (hh : h ≤ t+1)
    (hB : 0 < B) (hSlope : u/b ≤ ((A:ℝ)/(B:ℝ))*((t:ℝ)+1))
    (hRoot : (5/3:ℝ)^A ≤ z^B) (hC : coeff*z*(8/9) ≤ C) :
    pointPay c u*reversePrice h u b ≤ C*(base z)^t*(s-1+u) := by
  have hu0 : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 9/16).trans hu
  have hd : 0 ≤ s-1+u := add_nonneg hs hu0
  have hR : 1-u/(9/8:ℝ) ≤ (8/9)*(s-1+u) := by linarith
  have hR0 : 0 ≤ 1-u/(9/8:ℝ) := by linarith
  have hb0 : 0 ≤ base z := by unfold base; positivity
  have hU := scaled_charge_le h t A B hb hz hu0 hc hcCap hh hB hSlope hRoot
  calc
    _ = (10*c*reversePrice h u b)*(1-u/(9/8:ℝ)) := by unfold pointPay; ring
    _ ≤ (coeff*z*(base z)^t)*((8/9)*(s-1+u)) :=
      mul_le_mul hU hR hR0 (by unfold coeff; positivity)
    _ = (coeff*z*(8/9))*((base z)^t*(s-1+u)) := by ring
    _ ≤ C*((base z)^t*(s-1+u)) := mul_le_mul_of_nonneg_right hC (mul_nonneg (pow_nonneg hb0 _) hd)
    _ = _ := by ring

private theorem pay_scaled_small {c u b s θ : ℝ} (h t : ℕ)
    (hb : 0 < b) (hθ : 0 < θ)
    (hu : 0 ≤ u) (hu' : u ≤ 9/16)
    (hs : θ/31 ≤ s-1) (hc : 0 ≤ c) (hcCap : c ≤ chargeCap t)
    (hh : h ≤ t+1) (hθt : 1/θ ≤ (t:ℝ)+1)
    (hSlope : u/b ≤ (3/4:ℝ)*((t:ℝ)+1)) :
    pointPay c u*reversePrice h u b ≤ 25218*((t:ℝ)+1)*(25/52:ℝ)^t*(s-1+u) := by
  have hθb : 1 ≤ ((t:ℝ)+1)*θ := (div_le_iff₀ hθ).mp hθt
  have hS : θ/31 ≤ s-1+u := by linarith
  have ht : 0 ≤ (t:ℝ)+1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hS ht
  have hR : 1-u/(9/8:ℝ) ≤ 31*((t:ℝ)+1)*(s-1+u) := by linarith
  have hR0 : 0 ≤ 1-u/(9/8:ℝ) := by linarith
  have hD : 0 ≤ s-1+u := by linarith
  have hRoot : (5/3:ℝ)^3 ≤ (3/2:ℝ)^4 := by norm_num
  have hZ : base (3/2) = (25/52:ℝ) := by norm_num [base]
  have hU := scaled_charge_le h t 3 4 hb (by norm_num : (0:ℝ) ≤ 3/2) hu hc hcCap hh
    (by decide) (by simpa using hSlope) hRoot
  have hConst : coeff*(3/2)*31 ≤ (25218:ℝ) := by norm_num [coeff]
  calc
    _ = (10*c*reversePrice h u b)*(1-u/(9/8:ℝ)) := by unfold pointPay; ring
    _ ≤ (coeff*(3/2)*(base (3/2))^t)*(31*((t:ℝ)+1)*(s-1+u)) :=
      mul_le_mul hU hR hR0 (by rw [hZ]; unfold coeff; positivity)
    _ = (coeff*(3/2)*31)*(((t:ℝ)+1)*(25/52:ℝ)^t*(s-1+u)) := by rw [hZ]; ring
    _ ≤ 25218*(((t:ℝ)+1)*(25/52:ℝ)^t*(s-1+u)) :=
      mul_le_mul_of_nonneg_right hConst (mul_nonneg (mul_nonneg ht (by positivity)) hD)
    _ = _ := by ring

private theorem linear_pow_antitone (r : ℝ) (hr : 0 ≤ r) (h2r : 2*r ≤ 1)
    (m n : ℕ) (hmn : m ≤ n) :
    ((n:ℝ)+1)*r^n ≤ ((m:ℝ)+1)*r^m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg _
    have hlin : ((n:ℝ)+1)+1 ≤ 2*((n:ℝ)+1) := by linarith
    calc
      _ = (((n:ℝ)+1)+1)*r^n*r := by rw [Nat.cast_succ,pow_succ]; ring
      _ ≤ (2*((n:ℝ)+1))*r^n*r :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlin (pow_nonneg hr _)) hr
      _ = (((n:ℝ)+1)*r^n)*(2*r) := by ring
      _ ≤ (((n:ℝ)+1)*r^n)*1 :=
        mul_le_mul_of_nonneg_left h2r (by positivity)
      _ ≤ _ := by simpa using ih


private theorem outside_slope {u b θ U V T : ℝ} (hb : 0 < b) (hθ : 0 < θ)
    (hu : 0 ≤ u) (huU : u ≤ U) (hV : θ/b ≤ V) (hT : 1/θ ≤ T) :
    u/b ≤ (U*V)*T := by
  have hi : 0 ≤ 1/θ := by positivity
  have hv : 0 ≤ θ/b := by positivity
  have ht := hi.trans hT
  have hU := hu.trans huU
  have hV0 := hv.trans hV
  calc
    _ = (u*(1/θ))*(θ/b) := by field_simp
    _ ≤ (U*T)*V := mul_le_mul (mul_le_mul huU hT hi hU) hV hv (mul_nonneg hU ht)
    _ = _ := by ring

private theorem paid_by_profile {c u b s θ z C T Pr : ℝ} (h t m A B : ℕ)
    (hb : 0 < b) (hθ : 0 < θ) (hu : 0 ≤ u) (hs : θ/31 ≤ s-1)
    (hc : 0 ≤ c) (hcCap : c ≤ chargeCap t) (hh : h ≤ t+1)
    (hθt : 1/θ ≤ (t:ℝ)+1) (hmt : m ≤ t)
    (hSmall : u ≤ 9/16 → u/b ≤ (3/4:ℝ)*((t:ℝ)+1))
    (hB : 0 < B) (hLarge : u < 9/8 → u/b ≤ ((A:ℝ)/(B:ℝ))*((t:ℝ)+1))
    (hRoot : (5/3:ℝ)^A ≤ z^B) (hz : 0 ≤ z) (hz1 : base z ≤ 1)
    (hC : coeff*z*(8/9) ≤ C) (hC0 : 0 ≤ C)
    (hT0 : 0 ≤ T) (hTarget : u < 9/8 → s-1+u ≤ T)
    (hPr0 : 0 ≤ Pr) (hPr : 1 ≤ reversePrice h u b * Pr) :
    pointPay c u ≤ (C*(base z)^m + 25218*((m:ℝ)+1)*(25/52:ℝ)^m)*T*Pr := by
  let G := C*(base z)^m + 25218*((m:ℝ)+1)*(25/52:ℝ)^m
  have hbase0 : 0 ≤ base z := by unfold base; positivity
  have hg0 : 0 ≤ G := by unfold G; positivity
  have hd : 0 ≤ s-1+u := by linarith
  by_cases huK : u < 9/8
  · have hL : pointPay c u*reversePrice h u b ≤ G*(s-1+u) := by
      by_cases hS : u ≤ 9/16
      · have hp := pay_scaled_small h t hb hθ hu hS hs hc hcCap hh hθt (hSmall hS)
        have hM := linear_pow_antitone (25/52:ℝ) (by norm_num) (by norm_num) m t hmt
        refine hp.trans (mul_le_mul_of_nonneg_right ?_ hd)
        unfold G
        have hMul := mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 25218)
        have hpos : 0 ≤ C*(base z)^m := by positivity
        linarith
      · have hs0 : 0 ≤ s-1 := by linarith
        have hp := pay_scaled_large h t A B hb hz (le_of_lt (lt_of_not_ge hS)) huK hs0
          hc hcCap hh hB (hLarge huK) hRoot hC
        refine hp.trans (mul_le_mul_of_nonneg_right ?_ hd)
        unfold G
        apply (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hbase0 hz1 hmt) hC0).trans
        apply le_add_of_nonneg_right
        positivity
    have hpay0 : 0 ≤ pointPay c u := by
      unfold pointPay
      have hf : 0 ≤ 1-u/(9/8:ℝ) := by linarith
      positivity
    calc
      _ ≤ pointPay c u * (reversePrice h u b*Pr) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hPr hpay0
      _ = (pointPay c u * reversePrice h u b)*Pr := (mul_assoc _ _ _).symm
      _ ≤ (G*(s-1+u))*Pr := mul_le_mul_of_nonneg_right hL hPr0
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hTarget huK) hg0) hPr0
  · have hneg : 1-u/(9/8:ℝ) ≤ 0 := by linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 10*c) hneg).trans
      (mul_nonneg (mul_nonneg hg0 hT0) hPr0)

inductive TailGroup
  | lo | mid | hi

def TailGroup.jMin : TailGroup → ℕ | .lo => 16 | .mid => 22 | .hi => 28
def TailGroup.jMax : TailGroup → ℕ | .lo => 21 | .mid => 27 | .hi => 31
def TailGroup.m : TailGroup → ℕ | .lo => 48 | .mid => 37 | .hi => 33
def TailGroup.z : TailGroup → ℚ | .lo => 213/100 | .mid => 81/40 | .hi => 189/100
def TailGroup.C : TailGroup → ℚ | .lo => 1027 | .mid => 977 | .hi => 912
def TailGroup.profile (g : TailGroup) (v : ℕ) : ℚ := H6RationalDyadic.groupTail g.m g.z g.C v

private theorem group_prices (g : TailGroup) :
    0 < g.jMin ∧ 0 ≤ (g.z:ℝ) ∧ base (g.z:ℝ) ≤ 1 ∧ 0 ≤ (g.C:ℝ) ∧
      ((g.jMax:ℕ):ℝ) / ((g.jMin:ℕ):ℝ) ≤ 4/3 ∧
      (5/3:ℝ)^(9*g.jMax) ≤ (g.z:ℝ)^(8*g.jMin) ∧
      coeff*(g.z:ℝ)*(8/9) ≤ (g.C:ℝ) ∧ g.m*g.jMax ≤ 1024 := by
  cases g <;> norm_num [TailGroup.jMin,TailGroup.jMax,TailGroup.m,TailGroup.z,TailGroup.C,base,coeff]
  have hh := (Rat.cast_le (K := ℝ)).2
    H6RationalConstants.group_ceiling_and_price.2.2.2.2.1.le
  norm_num [H6RationalConstants.qpow] at hh
  exact hh

private theorem profile_cast (g : TailGroup) (v : ℕ) :
    (g.profile v:ℝ) =
      (g.C:ℝ)*(base (g.z:ℝ))^(g.m*2^v) + 25218*((((g.m*2^v):ℕ):ℝ)+1)*(25/52:ℝ)^(g.m*2^v) := by
  unfold TailGroup.profile H6RationalDyadic.groupTail H6RationalDyadic.dyadicTerm
    H6RationalConstants.groupZ H6RationalConstants.groupW H6RationalConstants.qpow base
  push_cast
  rw [←pow_mul, ←pow_mul]


noncomputable def denominator (v : ℕ) : ℝ := 1024*(2:ℝ)^v
noncomputable def TailGroup.lower (g : TailGroup) (v : ℕ) : ℝ := (g.jMin:ℝ)/denominator v
noncomputable def terminal (j v : ℕ) : ℝ := (j:ℝ)/denominator v
noncomputable def sourceIndex (θ : ℝ) : ℕ := ⌊1/θ⌋₊

/-- An actual tail carrier's written signed payment is bounded pointwise by
the checked rational band profile times the original target hinge and the
event probability from the one common Bernoulli law. No restriction on
finite support size. Source-charge normalization, actual lattice gap and
eligible outside cap are explicit interfaces. -/
theorem actual_tail_target_dominance {I : Type} [Fintype I] [DecidableEq I]
    (g : TailGroup) (v j : ℕ) (hj₁ : g.jMin ≤ j) (hj₂ : j ≤ g.jMax)
    (C Q : Finset I) (hCQ : C ⊆ Q) (w : I → ℝ)
    (hcWeight : ∀ i ∈ C, g.lower v ≤ w i) (hw : ∀ i ∈ Q \ C, 0 ≤ w i)
    (c u s T : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hcCap : c ≤ chargeCap (sourceIndex (terminal j v)))
    (hh : C.card ≤ sourceIndex (terminal j v)+1)
    (hs : terminal j v / 31 ≤ s-1)
    (hCap : (∑ i ∈ Q \ C, min (w i) (terminal j v)) ≤ u)
    (hT0 : 0 ≤ T) (hT : u < 9/8 → s-1+u ≤ T) :
    pointPay c u ≤ (g.profile v:ℝ)*T*
      H6Bernoulli.probability (H6Bernoulli.bandProb (2/5) (g.lower v) w)
        (H6Bernoulli.carrierEvent C Q) := by
  obtain ⟨hb0,hz,hz1,hC,hRatio,hRoot,hRound,hm⟩ := group_prices g
  have hD : 0 < denominator v := by unfold denominator; positivity
  have hb0r : (0:ℝ) < (g.jMin:ℝ) := by exact_mod_cast hb0
  have hj₁r : (g.jMin:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj₁
  have hj₂r : (j:ℝ) ≤ (g.jMax:ℝ) := by exact_mod_cast hj₂
  have hb : 0 < g.lower v := div_pos hb0r hD
  have hbθ : g.lower v ≤ terminal j v := div_le_div_of_nonneg_right hj₁r hD.le
  have hθ : 0 < terminal j v := hb.trans_le hbθ
  have hθtr : (terminal j v)/(g.lower v) ≤ (g.jMax:ℝ)/(g.jMin:ℝ) := by
    unfold terminal TailGroup.lower
    rw [div_div_div_cancel_right₀ hD.ne']
    exact div_le_div_of_nonneg_right hj₂r hb0r.le
  have hθt : 1/(terminal j v) ≤ (sourceIndex (terminal j v):ℝ)+1 :=
    (Nat.lt_floor_add_one _).le
  have hmt : g.m*2^v ≤ sourceIndex (terminal j v) := by
    apply Nat.le_floor
    apply (le_div_iff₀ hθ).mpr
    calc
      _ = ((g.m:ℝ)*(2:ℝ)^v) * ((j:ℝ)/denominator v) := by push_cast; rfl
      _ ≤ ((g.m:ℝ)*(2:ℝ)^v) * ((g.jMax:ℝ)/denominator v) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hj₂r hD.le) (by positivity)
      _ = (g.m:ℝ)*(g.jMax:ℝ)/1024 := by
        unfold denominator
        have hs : (2:ℝ)^v ≠ 0 := by positivity
        field_simp
      _ ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast hm)
  have hSmall (huS : u ≤ 9/16) :
      u / (g.lower v) ≤ (3/4:ℝ)*((sourceIndex (terminal j v):ℝ)+1) := by
    have hS := outside_slope hb hθ hu huS (hθtr.trans hRatio) hθt
    norm_num at hS
    exact hS
  have hLarge (huL : u < 9/8) :
      u/(g.lower v) ≤
        (((9*g.jMax:ℕ):ℝ)/((8*g.jMin:ℕ):ℝ))*((sourceIndex (terminal j v):ℝ)+1) := by
    have hL := outside_slope hb hθ hu huL.le hθtr hθt
    convert hL using 1
    push_cast
    ring
  have hPr0 := (H6Bernoulli.bandCarrierEvent_probability_pos
    (by norm_num : (0:ℝ)<2/5) (by norm_num : (2/5:ℝ)<1) hb w C Q hCQ hcWeight).le
  have hPr := actual_probability_inverse C Q hCQ w hb hbθ hw hcWeight hCap
  rw [profile_cast]
  exact paid_by_profile C.card _ (g.m*2^v) (9*g.jMax) (8*g.jMin)
    hb hθ hu hs hc hcCap hh hθt hmt hSmall (Nat.mul_pos (by decide) hb0)
    hLarge hRoot hz hz1 hRound hC hT0 hT hPr0 hPr

/-- The actual profiles used pointwise above have the verified total
geometric budget, even when the three groups end at different horizons. -/
theorem tail_profile_sum_lt (N₁ N₂ N₃ : ℕ) :
    H6RationalDyadic.sum0 (TailGroup.profile .lo) N₁ +
    H6RationalDyadic.sum0 (TailGroup.profile .mid) N₂ +
    H6RationalDyadic.sum0 (TailGroup.profile .hi) N₃ < 1/4500 :=
  H6RationalDyadic.all_dyadic_groups_lt N₁ N₂ N₃


/-- True one-band aggregate on one fixed site. A carrier label is in S
only if its signed annulus is active. This uses the same draw for all
terminal mantissas in the group, rather than separately normalizing them. -/
theorem actual_tail_group_target_dominance {I K : Type} [Fintype I] [DecidableEq I]
    (S : Finset K) (g : TailGroup) (v M : ℕ)
    (C : K → Finset I) (j P J : K → ℕ) (fullFactor : I → ℕ) (w : I → ℝ)
    (c u s : K → ℝ) (T : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hpos : ∀ a ∈ S, 0 < P a * J a)
    (hP : ∀ {a d : K}, a∈S → d∈S → C a ⊆ C d → P a ≤ P d)
    (hJ : ∀ {a d : K}, a∈S → d∈S → C a ⊆ C d → J a ≤ J d)
    (hext : ∀ {a d : K}, a∈S → d∈S → C a = C d → a = d)
    (hEligible : ∀ a ∈ S, ∀ i ∈ C a, fullFactor i ≤ M/(P a*J a))
    (hWeight : ∀ a ∈ S, ∀ i ∈ C a, g.lower v ≤ w i)
    (hBand : ∀ a ∈ S, g.jMin ≤ j a ∧ j a ≤ g.jMax)
    (hc : ∀ a ∈ S, 0 ≤ c a)
    (hu : ∀ a ∈ S, 0 ≤ u a)
    (hcCap : ∀ a ∈ S, c a ≤ chargeCap (sourceIndex (terminal (j a) v)))
    (hh : ∀ a ∈ S, (C a).card ≤ sourceIndex (terminal (j a) v)+1)
    (hs : ∀ a ∈ S, terminal (j a) v / 31 ≤ s a-1)
    (hCap : ∀ a ∈ S, (∑ i ∈ H6CommonPayment.eligibleAt fullFactor (M/(P a*J a)) \ C a,
        min (w i) (terminal (j a) v)) ≤ u a)
    (hT0 : 0 ≤ T) (hT : ∀ a ∈ S, u a < 9/8 → s a-1+u a ≤ T) :
    (∑ a ∈ S, pointPay (c a) (u a)) ≤ (g.profile v:ℝ)*T := by
  let Q : K → Finset I :=
    fun a => H6CommonPayment.eligibleAt fullFactor (M/(P a*J a))
  let Pr : K → ℝ := fun a =>
    H6Bernoulli.probability (H6Bernoulli.bandProb (2/5) (g.lower v) w)
      (H6Bernoulli.carrierEvent (C a) (Q a))
  have hCq : ∀ a ∈ S, C a ⊆ Q a := by
    intro a ha i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,hEligible a ha i hi⟩
  obtain ⟨hb0,hz,_,hC,_,_,_,_⟩ := group_prices g
  have hb0r : (0:ℝ) < (g.jMin:ℝ) := by exact_mod_cast hb0
  have hb : 0 < g.lower v := div_pos hb0r (by unfold denominator; positivity)
  have hp : 0 ≤ (g.profile v:ℝ) := by rw [profile_cast]; unfold base; positivity
  refine H6GlobalPayment.one_band_budget S (fun a => pointPay (c a) (u a)) Pr
    (g.profile v:ℝ) T hp hT0 ?_ ?_
  · calc
      _ = ∑ a ∈ S, (2/5:ℝ)^(C a).card *
          ∏ i ∈ Q a \ C a, (1-(2/5:ℝ)*min (w i / g.lower v) 1) := by
        exact Finset.sum_congr rfl (fun a ha =>
          H6Bernoulli.bandCarrierEvent_probability hb w (C a) (Q a) (hCq a ha) (hWeight a ha))
      _ ≤ 1 := H6CommonPayment.band_actual_factor_budget S C M P J fullFactor
        hpos @hP @hJ @hext hEligible (by norm_num) (by norm_num) hb w hw hWeight
  · intro a ha
    exact actual_tail_target_dominance g v (j a) (hBand a ha).1 (hBand a ha).2
      (C a) (Q a) (hCq a ha) w (hWeight a ha) (fun i _ => hw i) (c a) (u a) (s a) T
      (hc a ha) (hu a ha) (hcCap a ha) (hh a ha) (hs a ha) (hCap a ha) hT0 (hT a ha)

private theorem sum0_cast (f : ℕ → ℚ) (n : ℕ) :
    (H6RationalDyadic.sum0 f n : ℝ) = ∑ v ∈ Finset.range n, (f v : ℝ) := by
  induction n with
  | zero => simp [H6RationalDyadic.sum0]
  | succ n ih => rw [H6RationalDyadic.sum0,Rat.cast_add,ih,Finset.sum_range_succ]

/-- Finite-horizon total in the real codomain of the signed payments. -/
theorem tail_profile_sum_real_lt (N₁ N₂ N₃ : ℕ) :
    (∑ v ∈ Finset.range N₁, ((TailGroup.lo.profile v):ℝ)) +
    (∑ v ∈ Finset.range N₂, ((TailGroup.mid.profile v):ℝ)) +
    (∑ v ∈ Finset.range N₃, ((TailGroup.hi.profile v):ℝ)) < 1/4500 := by
  have h := (Rat.cast_lt (K := ℝ)).2 (tail_profile_sum_lt N₁ N₂ N₃)
  simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,sum0_cast] using h

end Erdos708.H6DyadicActualPrice

#print axioms Erdos708.H6DyadicActualPrice.miss_finset_pow
#print axioms Erdos708.H6DyadicActualPrice.actual_probability_inverse
#print axioms Erdos708.H6DyadicActualPrice.actual_tail_target_dominance
#print axioms Erdos708.H6DyadicActualPrice.tail_profile_sum_lt
#print axioms Erdos708.H6DyadicActualPrice.actual_tail_group_target_dominance
#print axioms Erdos708.H6DyadicActualPrice.tail_profile_sum_real_lt
