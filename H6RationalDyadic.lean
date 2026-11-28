module

public import Lean
public import H6RationalConstantsCore

@[expose] public section


/-! A finite geometric majorant for every dyadic H6 tail scale. -/
namespace Erdos708.H6RationalDyadic

def sum0 (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | N+1 => sum0 f N+f N

def dyadicTerm (C D Z W : Rat) (m v : Nat) : Rat :=
  C*Z^((2:Nat)^v) + D*((m*(2:Nat)^v+1:Nat):Rat)*W^((2:Nat)^v)

private theorem sum0_mono (f g : Nat → Rat) (h : ∀ v, f v ≤ g v) (N : Nat) :
    sum0 f N ≤ sum0 g N := by
  induction N with
  | zero => exact Rat.le_refl
  | succ N ih =>
    have hv := h N
    change sum0 f N+f N ≤ sum0 g N+g N
    grind

private theorem sum0_add (f g : Nat → Rat) (N : Nat) :
    sum0 (fun n => f n+g n) N = sum0 f N+sum0 g N := by
  induction N with
  | zero => simp [sum0,Rat.add_zero]
  | succ N ih => simp only [sum0,ih]; grind

private theorem sum0_mul (a : Rat) (f : Nat → Rat) (N : Nat) :
    sum0 (fun n => a*f n) N = a*sum0 f N := by
  induction N with
  | zero => simp [sum0,Rat.mul_zero]
  | succ N ih => simp only [sum0,ih]; grind

private theorem cancelRight {a b d : Rat} (hd : 0 < d) (hab : a*d ≤ b*d) : a ≤ b := by
  by_cases he : a ≤ b
  · exact he
  · have hr : b < a := by grind
    have hz := (Rat.mul_lt_mul_right hd).2 hr
    grind

private theorem geomIdentity (a : Rat) (N : Nat) :
    sum0 (fun n => a^n) N * (1-a) = 1-a^N := by
  induction N with
  | zero => simp only [sum0,Rat.pow_zero,Rat.zero_mul]; grind
  | succ N ih =>
    simp only [sum0,Rat.pow_succ a N]
    grind

theorem geometric_partial {a : Rat} (ha : 0 ≤ a) (ha1 : a < 1) (N : Nat) :
    sum0 (fun n => a^n) N ≤ 1/(1-a) := by
  have hp : 0 < 1-a := by grind
  apply cancelRight hp
  rw [geomIdentity,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  have hpow : 0 ≤ a^N := Rat.pow_nonneg ha
  grind

private theorem powDrop {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n m : Nat) (hnm : n ≤ m) : q^m ≤ q^n := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero hnm
    rw [hn]
    exact Rat.le_refl
  | succ m ih =>
    by_cases h : n = m+1
    · rw [h]
      exact Rat.le_refl
    · have hm : n ≤ m := by omega
      calc
        q^(m+1) = q^m*q := Rat.pow_succ _ _
        _ ≤ q^m*1 := Rat.mul_le_mul_of_nonneg_left hq1 (Rat.pow_nonneg hq0)
        _ = q^m := Rat.mul_one _
        _ ≤ q^n := ih n hm

private theorem mulPow (a b : Rat) (u : Nat) : (a*b)^u = a^u*b^u := by
  induction u with
  | zero => simp [Rat.pow_zero,Rat.mul_one]
  | succ u ih =>
    rw [Rat.pow_succ (a*b),Rat.pow_succ a,Rat.pow_succ b,ih]
    grind

private theorem dyadic_exp (v : Nat) : v+1 ≤ (2:Nat)^v := by
  induction v with
  | zero => exact Nat.le_refl 1
  | succ v ih =>
    have hp : 1 ≤ 2^v := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le v)) ih
    calc
      v.succ+1 = (v+1)+1 := rfl
      _ ≤ 2^v+2^v := Nat.add_le_add ih hp
      _ = 2^(v+1) := by rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]

theorem dyadic_term_le {C D Z W : Rat} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hZ : 0 ≤ Z) (hZ₁ : Z ≤ 1) (hW : 0 ≤ W) (hW₁ : W ≤ 1) (m v : Nat) :
    dyadicTerm C D Z W m v ≤ (C*Z)*Z^v + (D*((m:Rat)+1)*W)*(2*W)^v := by
  have hv := dyadic_exp v
  have hLarge : C*Z^((2:Nat)^v) ≤ (C*Z)*Z^v := by
    calc
      _ ≤ C*Z^(v+1) := Rat.mul_le_mul_of_nonneg_left (powDrop hZ hZ₁ _ _ hv) hC
      _ = _ := by rw [Rat.pow_succ]; grind
  have h2vNat : 1 ≤ (2:Nat)^v := by omega
  have h2v := Rat.natCast_le_natCast.mpr h2vNat
  have hc : (((m*(2:Nat)^v+1:Nat):Rat)) ≤ ((m:Rat)+1)*(2:Rat)^v := by
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow] at *
    grind
  have hn : 0 ≤ D*(((m:Rat)+1)*(2:Rat)^v) := by
    have hm : (0:Rat) ≤ (m:Rat) := Rat.natCast_le_natCast.2 (Nat.zero_le _)
    have hp : 0 ≤ (2:Rat)^v := Rat.pow_nonneg (by decide : (0:Rat) ≤ 2)
    exact Rat.mul_nonneg hD (Rat.mul_nonneg (by grind) hp)
  have hSmall : D*((m*(2:Nat)^v+1:Nat):Rat)*W^((2:Nat)^v)
      ≤ (D*((m:Rat)+1)*W)*(2*W)^v := by
    have hleft := Rat.mul_le_mul_of_nonneg_left hc hD
    have hp := Rat.pow_nonneg hW (n := (2:Nat)^v)
    have hright := powDrop hW hW₁ _ _ hv
    calc
      _ ≤ (D*(((m:Rat)+1)*(2:Rat)^v))*W^((2:Nat)^v) :=
        Rat.mul_le_mul_of_nonneg_right hleft hp
      _ ≤ (D*(((m:Rat)+1)*(2:Rat)^v))*W^(v+1) :=
        Rat.mul_le_mul_of_nonneg_left hright hn
      _ = _ := by rw [Rat.pow_succ W,mulPow]; grind
  unfold dyadicTerm
  grind

theorem dyadic_tail_partial {C D Z W : Rat} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hZ : 0 ≤ Z) (hZ₁ : Z < 1) (hW : 0 ≤ W) (hW₁ : 2*W < 1) (m N : Nat) :
    sum0 (dyadicTerm C D Z W m) N ≤
      C*Z/(1-Z) + D*((m:Rat)+1)*W/(1-2*W) := by
  have hWle : W ≤ 1 := by grind
  have h2W : 0 ≤ 2*W := Rat.mul_nonneg (by decide : (0:Rat) ≤ 2) hW
  have hm : (0:Rat) ≤ (m:Rat) := Rat.natCast_le_natCast.2 (Nat.zero_le _)
  have hc := Rat.mul_nonneg hC hZ
  have hd := Rat.mul_nonneg (Rat.mul_nonneg hD (by grind : 0 ≤ (m:Rat)+1)) hW
  have hb := sum0_mono _ _ (dyadic_term_le hC hD hZ (Rat.le_of_lt hZ₁) hW hWle m) N
  rw [sum0_add,sum0_mul,sum0_mul] at hb
  have h1 := Rat.mul_le_mul_of_nonneg_left (geometric_partial hZ hZ₁ N) hc
  have h2 := Rat.mul_le_mul_of_nonneg_left (geometric_partial h2W hW₁ N) hd
  simp only [Rat.div_def,Rat.one_mul] at h1 h2 ⊢
  grind

open H6RationalConstants

def groupTail (m : Nat) (z C : Rat) : Nat → Rat :=
  dyadicTerm C 25218 (groupZ m z) (groupW m) m

private theorem group_to_budget (m : Nat) (z C : Rat) (hC : 0 ≤ C)
    (hg : validGeomGroup m z) (N : Nat) :
    sum0 (groupTail m z C) N ≤ groupBudget m z C := by
  obtain ⟨hZ,hZ',hW,hW'⟩ := hg
  have h := dyadic_tail_partial (C := C) (D := 25218)
    (Z := groupZ m z) (W := groupW m) hC (by decide +kernel) hZ hZ' hW hW' m N
  unfold groupTail groupBudget
  have hOne : ((1:Nat):Rat) = 1 := by decide +kernel
  simpa only [Rat.natCast_add,hOne] using h

/-- All three denominator groups, with independently arbitrary finite horizons. -/
theorem all_dyadic_groups_bound (N₁ N₂ N₃ : Nat) :
    sum0 (groupTail 48 (213/100) 1027) N₁ +
    sum0 (groupTail 37 (81/40) 977) N₂ +
    sum0 (groupTail 33 (189/100) 912) N₃ ≤ tailBudget := by
  have h₁ := group_to_budget 48 (213/100) 1027 (by decide +kernel) geometry_denominators.1 N₁
  have h₂ := group_to_budget 37 (81/40) 977 (by decide +kernel) geometry_denominators.2.1 N₂
  have h₃ := group_to_budget 33 (189/100) 912 (by decide +kernel) geometry_denominators.2.2 N₃
  unfold tailBudget
  grind

theorem all_dyadic_groups_lt (N₁ N₂ N₃ : Nat) :
    sum0 (groupTail 48 (213/100) 1027) N₁ +
    sum0 (groupTail 37 (81/40) 977) N₂ +
    sum0 (groupTail 33 (189/100) 912) N₃ < 1/4500 :=
  by
    have h := all_dyadic_groups_bound N₁ N₂ N₃
    have hb := complete_tail_below
    grind

/-- If pointwise actual group budgets are bounded by the audited dyadic
profiles, every finite total is <1/4500; no infinite reordering is needed. -/
theorem abstract_group_profiles_lt (g₁ g₂ g₃ : Nat → Rat) (N₁ N₂ N₃ : Nat)
    (h₁ : ∀ v, g₁ v ≤ groupTail 48 (213/100) 1027 v)
    (h₂ : ∀ v, g₂ v ≤ groupTail 37 (81/40) 977 v)
    (h₃ : ∀ v, g₃ v ≤ groupTail 33 (189/100) 912 v) :
    sum0 g₁ N₁ + sum0 g₂ N₂ + sum0 g₃ N₃ < 1/4500 := by
  have hu := all_dyadic_groups_lt N₁ N₂ N₃
  have hp₁ := sum0_mono _ _ h₁ N₁
  have hp₂ := sum0_mono _ _ h₂ N₂
  have hp₃ := sum0_mono _ _ h₃ N₃
  grind

private theorem powAdd (a : Rat) (n m : Nat) : a^(n+m)=a^n*a^m := by
  induction m with
  | zero => simp [Rat.pow_zero,Rat.mul_one]
  | succ m ih =>
    rw [Nat.add_succ,Rat.pow_succ a (n+m),Rat.pow_succ a m,ih,Rat.mul_assoc]

private theorem powPow (a : Rat) (n m : Nat) : (a^n)^m = a^(n*m) := by
  induction m with
  | zero => simp [Rat.pow_zero]
  | succ m ih => rw [Nat.mul_succ,Rat.pow_succ,ih,powAdd]

private theorem pow_mono_base {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  have hb := Rat.le_trans ha hab
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg hb))

private theorem pow_strict_succ {a b : Rat} (ha : 0 ≤ a) (hab : a < b) (n : Nat) :
    a^(n+1) < b^(n+1) := by
  have hb : 0 < b := by grind
  induction n with
  | zero => simp [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,hab]
  | succ n ih =>
    rw [Rat.pow_succ a (n+1), Rat.pow_succ b (n+1)]
    have hm := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hab) (Rat.pow_nonneg ha (n:=n+1))
    have hs := (Rat.mul_lt_mul_right hb).2 ih
    grind

private theorem pow_cancel_succ {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b) (n : Nat)
    (hp : a^(n+1)≤b^(n+1)) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have hh : b < a := by grind
    have := pow_strict_succ hb hh n
    grind

private theorem pow_mono_exp {q : Rat} (hQ : 1 ≤ q) (n m : Nat) (hnm : n ≤ m) :
    q^n ≤ q^m := by
  have hQ0 : 0 ≤ q := by grind
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero hnm
    rw [hn]
    exact Rat.le_refl
  | succ m ih =>
    by_cases he : n=m+1
    · rw [he]
      exact Rat.le_refl
    · have hnm' : n≤m := by omega
      calc
        _ ≤ q^m := ih n hnm'
        _ = q^m*1 := (Rat.mul_one _).symm
        _ ≤ q^m*q := Rat.mul_le_mul_of_nonneg_left hQ (Rat.pow_nonneg hQ0)
        _ = _ := (Rat.pow_succ _ _).symm

def sourceQ : Rat := 7/2
def sourceBeta : Rat := 49/4
def sourceRate : Rat := 5/39

/-- The exact source exponent comparison at every t. The arithmetic
floor k=floor((62/17)t) implies the stated undivided cutoff inequality. -/
theorem source_rate_all_scales (k t : Nat) (hk : 62*t ≤ 17*(k+1)) :
    sourceBeta^(t+1) ≤ (sourceBeta*sourceRate^t)*sourceQ^(k+1) := by
  let b : Rat := sourceBeta*(39/5)
  have hb : 0 ≤ b := by
    change (0:Rat) ≤ (49/4)*(39/5)
    decide +kernel
  have hq : 1 ≤ sourceQ := by
    change (1:Rat) ≤ 7/2
    decide +kernel
  have hq0 : 0 ≤ sourceQ := by grind
  have hr : 0 ≤ sourceRate := by
    change (0:Rat) ≤ 5/39
    decide +kernel
  have hbr : b*sourceRate=sourceBeta := by
    change ((49/4:Rat)*(39/5))*(5/39)=49/4
    decide +kernel
  have hrate : b^(17:Nat) ≤ sourceQ^(62:Nat) := Rat.le_of_lt source_rate
  have hchain : (b^t)^(17:Nat) ≤ (sourceQ^(k+1))^(17:Nat) := by
    calc
      _ = (b^(17:Nat))^t := by rw [powPow,powPow,Nat.mul_comm t 17]
      _ ≤ (sourceQ^(62:Nat))^t := pow_mono_base (Rat.pow_nonneg hb) hrate t
      _ = sourceQ^(62*t) := powPow _ _ _
      _ ≤ sourceQ^(17*(k+1)) := pow_mono_exp hq _ _ hk
      _ = _ := by rw [powPow,Nat.mul_comm (k+1) 17]
  have hbq : b^t ≤ sourceQ^(k+1) :=
    pow_cancel_succ (Rat.pow_nonneg hb) (Rat.pow_nonneg hq0) 16 hchain
  calc
    _ = ((b*sourceRate)^t)*sourceBeta := by rw [hbr,Rat.pow_succ]
    _ = (b^t)*((sourceBeta)*sourceRate^t) := by rw [mulPow]; grind
    _ ≤ sourceQ^(k+1)*(sourceBeta*sourceRate^t) :=
      Rat.mul_le_mul_of_nonneg_right hbq
        (Rat.mul_nonneg (by change (0:Rat) ≤ 49/4; decide +kernel) (Rat.pow_nonneg hr))
    _ = _ := Rat.mul_comm _ _

/-- Normalize the source charge by the actual positive prefix length
and carrier density. The cap, depletion and density estimates are
explicit hypotheses to discharge from the carrier constructor. -/
theorem source_charge_normalized (k t h : Nat) (nu rho theta Q V : Rat)
    (hk : 62*t ≤ 17*(k+1)) (hnu : 0 < nu) (hrho : 0 < rho) (htheta : 0 ≤ theta)
    (hDensity : 1 ≤ ((h:Rat)+1)*rho) (hCap : theta*((h:Rat)+1) ≤ 17/16)
    (hCharge : Q ≤ theta*V) (hMoment : sourceQ^(k+1)*V ≤ nu*sourceBeta^(t+1)) :
    Q/(nu*rho) ≤ (17/16)*sourceBeta*sourceRate^t := by
  have hc : (0:Rat) ≤ 17/16 := by decide +kernel
  have hH : 0 < (h:Rat)+1 := by
    have := Rat.natCast_le_natCast.2 (Nat.zero_le h)
    grind
  have htr : theta ≤ (17/16)*rho := by
    apply cancelRight hH
    have hx := Rat.mul_le_mul_of_nonneg_left hDensity hc
    grind
  have hq : 0 < sourceQ := by change (0:Rat)<7/2; decide +kernel
  have hB : 0 < sourceBeta := by change (0:Rat)<49/4; decide +kernel
  have hp : 0 < sourceQ^(k+1) := Rat.pow_pos hq
  have hNS : 0 < nu*rho := Rat.mul_pos hnu hrho
  have hL : Q*sourceQ^(k+1) ≤ ((17/16)*sourceBeta*sourceRate^t*(nu*rho))*sourceQ^(k+1) := by
    have hStep := source_rate_all_scales k t hk
    calc
      _ ≤ (theta*V)*sourceQ^(k+1) := Rat.mul_le_mul_of_nonneg_right hCharge (Rat.le_of_lt hp)
      _ = theta*(sourceQ^(k+1)*V) := by grind
      _ ≤ theta*(nu*sourceBeta^(t+1)) := Rat.mul_le_mul_of_nonneg_left hMoment htheta
      _ ≤ ((17/16)*rho)*(nu*sourceBeta^(t+1)) :=
        Rat.mul_le_mul_of_nonneg_right htr (Rat.mul_nonneg (Rat.le_of_lt hnu) (Rat.pow_nonneg (Rat.le_of_lt hB)))
      _ = ((17/16)*(nu*rho))*sourceBeta^(t+1) := by grind
      _ ≤ ((17/16)*(nu*rho))*((sourceBeta*sourceRate^t)*sourceQ^(k+1)) :=
        Rat.mul_le_mul_of_nonneg_left hStep (Rat.mul_nonneg hc (Rat.le_of_lt hNS))
      _ = _ := by grind
  have hL' := cancelRight hp hL
  apply cancelRight hNS
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hNS)]
  exact hL'

def intervalMargin : Rat := 1-1/10000-(1+1/10000)*(1025/1024)/(9/8)

/-- Conditional signed interval payment. The true annulus count lower
bound and the penalized-value upper bound remain explicit hypotheses. -/
theorem signed_interval_payment (nu t rho c ann penalty : Rat)
    (hnu : 0 ≤ nu) (ht : nu ≤ t) (hr : 0 ≤ rho) (hc : 0 ≤ c)
    (hAnn : t*rho*(1-1/10000) ≤ ann)
    (hPenalty : penalty ≤ t*rho*(1+1/10000)*(1025/1024)) :
    nu*rho*c ≤ (16/17)*10*c*(ann-penalty/(9/8)) := by
  have hMulStrict : 1 < (16/17:Rat)*10*intervalMargin := by
    have h := signed_multiplier
    unfold intervalMargin
    grind
  have ht0 : 0 ≤ t := Rat.le_trans hnu ht
  have htr := Rat.mul_nonneg ht0 hr
  have h1 := Rat.mul_le_mul_of_nonneg_right ht hr
  have hRate : (0:Rat) ≤ (16/17)*10 := by decide +kernel
  have hinv : (0:Rat) ≤ ((9/8:Rat)⁻¹) := by decide +kernel
  have hpen := Rat.mul_le_mul_of_nonneg_right hPenalty hinv
  have hPaid : t*rho*intervalMargin ≤ ann-penalty/(9/8) := by
    simp only [intervalMargin,Rat.div_def]
    grind
  calc
    _ ≤ (t*rho)*c := Rat.mul_le_mul_of_nonneg_right h1 hc
    _ = 1*((t*rho)*c) := (Rat.one_mul _).symm
    _ ≤ (((16/17:Rat)*10)*intervalMargin)*((t*rho)*c) :=
      Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hMulStrict) (Rat.mul_nonneg htr hc)
    _ = ((16/17:Rat)*10*c)*(t*rho*intervalMargin) := by grind
    _ ≤ _ := Rat.mul_le_mul_of_nonneg_left hPaid (Rat.mul_nonneg hRate hc)

theorem actual_source_exponent_floor (t : Nat) :
    62*t ≤ 17*((62*t)/17+1) := by
  have hd := Nat.mod_add_div (62*t) 17
  have hm := Nat.mod_lt (62*t) (by decide : 0 < (17:Nat))
  omega

theorem small_theta_density_cap (h : Nat) (theta : Rat)
    (htheta : theta ≤ 1/32) (hr : theta*((h:Rat)-1) ≤ 1) :
    theta*((h:Rat)+1) ≤ 17/16 := by
  have ht := Rat.mul_le_mul_of_nonneg_left htheta (by decide : (0:Rat)≤2)
  grind

end Erdos708.H6RationalDyadic
#print axioms Erdos708.H6RationalDyadic.geometric_partial
#print axioms Erdos708.H6RationalDyadic.dyadic_term_le
#print axioms Erdos708.H6RationalDyadic.dyadic_tail_partial
#print axioms Erdos708.H6RationalDyadic.all_dyadic_groups_lt
#print axioms Erdos708.H6RationalDyadic.abstract_group_profiles_lt
#print axioms Erdos708.H6RationalDyadic.source_rate_all_scales
#print axioms Erdos708.H6RationalDyadic.source_charge_normalized
#print axioms Erdos708.H6RationalDyadic.signed_interval_payment
#print axioms Erdos708.H6RationalDyadic.actual_source_exponent_floor
#print axioms Erdos708.H6RationalDyadic.small_theta_density_cap
