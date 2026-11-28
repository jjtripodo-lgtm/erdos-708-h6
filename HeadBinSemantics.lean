module

public import GridBridge
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! Semantic consumer of the finite checked head-bin comparison. -/
namespace H6Finite

private theorem nth_eq_at (xs : List Nat) (k : Nat) (h : k < xs.length) :
    nth xs k = xs[k] := by
  induction xs generalizing k with
  | nil => simp at h
  | cons v vs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk : k < vs.length := by simpa using h
      exact ih k hk

private theorem checked_head_at {b : Band} {k g O : Nat}
    (hk : k < b.upperPows.length) (h : allBinsOK b g O = true) :
    headBinOK b g O k (nth b.upperPows k) = true := by
  have hq : (nth b.upperPows k,k) ∈ b.upperPows.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?]
    rw [nth_eq_at _ _ hk]
    simp [hk]
  exact List.all_eq_true.mp h _ hq

private theorem rat_pow_envelope {b : Band} {k : Nat}
    (hr : 0 < b.rootNum) (hk : k < b.upperPows.length)
    (hpow : powChain b.rootNum fixedScale b.upperPows = true) :
    ((rootQ b).value)⁻¹^(k+1) ≤ (nth b.upperPows k : ℚ)/(fixedScale : ℚ) := by
  have h := powChain_sound b.rootNum fixedScale b.upperPows k hk hpow
  have hr' : (0:ℚ)<(b.rootNum : ℚ) := by exact_mod_cast hr
  have hS : (0:ℚ)<(fixedScale:ℚ) := by unfold fixedScale; positivity
  unfold rootQ Q.value
  rw [inv_div, div_pow, div_le_div_iff₀ (pow_pos hr' _) hS]
  calc
    (rootScale:ℚ)^(k+1)*(fixedScale:ℚ) = (fixedScale:ℚ)*(rootScale:ℚ)^(k+1) := mul_comm _ _
    _ ≤ _ := by exact_mod_cast h

/-- The exact ground product inequality is the endpoint ratio inequality.
The endpoint is k/binDen, not the right side of the interval. -/
theorem headBinOK_endpoint {b : Band} {g O k gp : Nat}
    (hDen : 0 < binDen b) (hKn : 0 < b.K.n) (hKd : 0 < b.K.d)
    (hg : 0 < g) (hLeft : (k:ℚ)/(binDen b:ℚ) < b.K.value)
    (hCheck : headBinOK b g O k gp = true) :
    ((1-((k:ℚ)/(binDen b:ℚ))/b.K.value)/(scaled g+(k:ℚ)/(binDen b:ℚ))) *
      ((gp:ℚ)/(fixedScale:ℚ)) ≤ (O:ℚ)/(fixedScale:ℚ) := by
  have hB : (0:ℚ)<(binDen b:ℚ) := by exact_mod_cast hDen
  have hn : (0:ℚ)<(b.K.n:ℚ) := by exact_mod_cast hKn
  have hd : (0:ℚ)<(b.K.d:ℚ) := by exact_mod_cast hKd
  have hs : (0:ℚ)<(fixedScale:ℚ) := by unfold fixedScale; positivity
  have hgr : (0:ℚ)<(g:ℚ) := by exact_mod_cast hg
  let B := binDen b
  let N := b.K.n
  let D := b.K.d
  have hND : D*k < N*B := by
    unfold Q.value at hLeft
    have hraw := (div_lt_div_iff₀ hB hd).mp hLeft
    exact_mod_cast (show (D:ℚ)*(k:ℚ)<(N:ℚ)*(B:ℚ) by simpa [B,N,D,mul_comm] using hraw)
  have hsub : (((N*B-D*k : Nat):ℚ))=(N:ℚ)*(B:ℚ)-(D:ℚ)*(k:ℚ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hND)]
    push_cast
    rfl
  have hground : 512*(N*B-D*k)*gp ≤ O*N*(g*B+512*k) :=
    of_decide_eq_true hCheck
  have hbpos : (0:ℚ) < (N:ℚ) * ((g:ℚ)*(B:ℚ)+512*(k:ℚ)) := by
    change (0:ℚ) < (b.K.n:ℚ) * ((g:ℚ)*(binDen b:ℚ)+512*(k:ℚ))
    positivity
  have hq : ((512:ℚ)*(((N*B-D*k:Nat):ℚ))*(gp:ℚ)) /
        ((N:ℚ)*((g:ℚ)*(B:ℚ)+512*(k:ℚ))*(fixedScale:ℚ)) ≤
      (O:ℚ)/(fixedScale:ℚ) := by
    apply (div_le_div_iff₀ (mul_pos hbpos hs) hs).2
    rw [← mul_assoc (O:ℚ) _ _]
    apply mul_le_mul_of_nonneg_right _ hs.le
    have H : (512:ℚ)*(((N*B-D*k:Nat):ℚ))*(gp:ℚ) ≤
        (O:ℚ)*(N:ℚ)*((g:ℚ)*(B:ℚ)+512*(k:ℚ)) := by exact_mod_cast hground
    simpa only [mul_assoc] using H
  convert hq using 1
  rw [hsub]
  unfold scaled Q.value
  change ((1-(k:ℚ)/(B:ℚ)/((N:ℚ)/(D:ℚ)))/((g:ℚ)/512+(k:ℚ)/(B:ℚ)))*
      ((gp:ℚ)/(fixedScale:ℚ)) =
    (512*((N:ℚ)*(B:ℚ)-(D:ℚ)*(k:ℚ))*(gp:ℚ))/
      ((N:ℚ)*((g:ℚ)*(B:ℚ)+512*(k:ℚ))*(fixedScale:ℚ))
  have hB' : (0:ℚ)<(B:ℚ) := hB
  have hN' : (0:ℚ)<(N:ℚ) := hn
  have hD' : (0:ℚ)<(D:ℚ) := hd
  have hd0 : (0:ℚ)<(g:ℚ)/512+(k:ℚ)/(B:ℚ) := by positivity
  field_simp

private theorem decreasing_head {K g x u : ℚ}
    (hK : 0<K) (hg : 0<g) (hx : 0≤x) (hxu : x≤u) (hu : u<K) :
    (1-u/K)/(g+u) ≤ (1-x/K)/(g+x) := by
  have hxl : 0<g+x := by positivity
  have hul : 0<g+u := by have := le_trans hx hxu; positivity
  have hn : 0 ≤ 1-u/K := sub_nonneg.mpr ((div_le_iff₀ hK).2 (by simpa using hu.le))
  have he : 1-u/K ≤ 1-x/K := sub_le_sub_left (div_le_div_of_nonneg_right hxu hK.le) _
  apply (div_le_div_iff₀ hul hxl).2
  have hdle : g+x≤g+u := by linarith
  exact (mul_le_mul_of_nonneg_left hdle hn).trans
    (mul_le_mul_of_nonneg_right he hul.le)

/-- On each actual outside bin, the full positive ratio times the verified
reciprocal power is at most the cell's fixed-point ceiling.
The reciprocal power is the proposed common-law bound for the inverse
outside selection probability; proving that law is separate. -/
theorem checked_outside_bin_bound (b : Band)
    (hb : b ∈ [band0,band1,band2,band3,band4]) (hBand : bandCheck b = true)
    (g O : Nat) (hg : 0 < g) (hBins : allBinsOK b g O = true)
    (u : ℚ) (hu : 0≤u) (hKu : u < b.K.value) :
    ∃ k : Nat, k < nBins b ∧
      (k:ℚ)/(binDen b:ℚ) ≤ u ∧ u < ((k+1:Nat):ℚ)/(binDen b:ℚ) ∧
      (1-u/b.K.value)/(scaled g+u) * ((rootQ b).value)⁻¹^(k+1) ≤
        (O:ℚ)/(fixedScale:ℚ) := by
  obtain ⟨k,hk,hxu,hupper⟩ := actual_outside_bin b hb u hu hKu
  simp only [bandCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at hBand
  have hLen := hBand.1.2
  have hPow := hBand.2
  obtain ⟨hRden,hKn,hKd,_,_,hroot,_⟩ := hBand.1.1.1.1
  have hB : 0 < binDen b := by unfold binDen; positivity
  have hk' : k < b.upperPows.length := by rw [hLen]; exact hk
  have hKr : 0 < b.K.value := by unfold Q.value; positivity
  have hg' : 0 < scaled g := by unfold scaled; positivity
  let x : ℚ := (k:ℚ)/(binDen b:ℚ)
  have hx : 0≤x := by unfold x; positivity
  have hleft : x < b.K.value := lt_of_le_of_lt hxu hKu
  have hrat := decreasing_head hKr hg' hx hxu hKu
  have hInvNonneg : 0≤((rootQ b).value)⁻¹^(k+1) := by
    unfold rootQ Q.value
    positivity
  have hposNumer : 0 ≤ 1-x/b.K.value := sub_nonneg.mpr ((div_le_iff₀ hKr).2 (by simpa using hleft.le))
  have hEdgeNonneg : 0 ≤ (1-x/b.K.value)/(scaled g+x) :=
    div_nonneg hposNumer (le_trans (le_of_lt hg') (le_add_of_nonneg_right hx))
  have hout := rat_pow_envelope hroot hk' hPow
  have hcheck := headBinOK_endpoint hB hKn hKd hg hleft (checked_head_at hk' hBins)
  exact ⟨k,hk,hxu,hupper,(mul_le_mul_of_nonneg_right hrat hInvNonneg).trans
    ((mul_le_mul_of_nonneg_left hout hEdgeNonneg).trans hcheck)⟩

#print axioms headBinOK_endpoint
#print axioms checked_outside_bin_bound

end H6Finite

namespace H6Finite

theorem checked_cell_outside_bound (b : Band)
    (hb : b ∈ [band0,band1,band2,band3,band4]) (hBand : bandCheck b = true)
    (j d : Nat) (c : Cell) (hc : cellCheck primes b j d c = true)
    (u : ℚ) (hu : 0≤u) (hKu : u < b.K.value) :
    ∃ k : Nat, k < nBins b ∧
      (k:ℚ)/(binDen b:ℚ) ≤ u ∧ u < ((k+1:Nat):ℚ)/(binDen b:ℚ) ∧
      (1-u/b.K.value)/(scaled (c.w+j-tcScale)+u) * ((rootQ b).value)⁻¹^(k+1) ≤
        (c.outsideCeil:ℚ)/(fixedScale:ℚ) := by
  simp only [cellCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  exact checked_outside_bin_bound b hb hBand _ _
    (Nat.sub_pos_of_lt hc.1.1.1.1.1.2.1) hc.1.2 u hu hKu

private theorem sum_scaled_valid (ls : List DyadicLabel)
    (hv : ∀ d∈ls, d.valid) (hc : ∀ d∈ls, (1:Rat)/32 ≤ d.value) :
    (ls.map DyadicLabel.value).sum = scaled (ls.map DyadicLabel.coin).sum := by
  induction ls with
  | nil => norm_num [scaled]
  | cons d ls ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [(finite_coin d (hv d (by simp)) (hc d (by simp))).2, scaled_add]
    rw [ih (fun x hx => hv x (by simp [hx])) (fun x hx => hc x (by simp [hx]))]

/-- No supplied bin or lower-edge score from the caller: the actual rounded
shortest-prefix carrier supplies the finite cell; for arbitrary rational u
the returned bound uses the original score s-1 from the genuine dyadic sum. -/
theorem actual_carrier_checked_outside
    (t : DyadicLabel) (ls : List DyadicLabel)
    (ht : t.valid) (hcut : (1:Rat)/32 ≤ t.value)
    (hvalid : ∀ d∈ls, d.valid) (hmin : ∀ d∈ls, t.value ≤ d.value)
    (hprev : (ls.map DyadicLabel.value).sum ≤ 1)
    (hcross : 1 < (ls.map DyadicLabel.value).sum+t.value) :
    ∃ (b : Band) (d : Nat) (cells : List Cell) (c : Cell),
      b ∈ [band0,band1,band2,band3,band4] ∧ bandCheck b = true ∧
      bandLower b ≤ t.value ∧
      (t.value < 2*bandLower b ∨ bandLower b = (1:Rat)/2 ∧ t.value=1) ∧
      c ∈ cells ∧ c.w = (ls.map DyadicLabel.coin).sum ∧
      ls.length+1 ≤ heightAt d c.w ∧ cellCheck primes b t.coin d c = true ∧
      ∀ (u:ℚ), 0≤u → u<b.K.value →
        ∃ k : Nat, k < nBins b ∧
          (k:ℚ)/(binDen b:ℚ) ≤ u ∧ u < ((k+1:Nat):ℚ)/(binDen b:ℚ) ∧
          (1-u/b.K.value)/((ls.map DyadicLabel.value).sum+t.value-1+u) *
            ((rootQ b).value)⁻¹^(k+1) ≤ (c.outsideCeil:ℚ)/(fixedScale:ℚ) := by
  obtain ⟨b,d,cells,c,hb,hbck,_,hl,hupper,hc,hw,hr,hcc⟩ :=
    finite_carrier_in_actual_band t ls ht hcut hvalid hmin hprev hcross
  have hmass : 512 < c.w+t.coin := by
    rw [hw]
    exact (finite_carrier_coordinates t ls ht hcut hvalid hmin hprev hcross).2.2.2
  have hg : scaled (c.w+t.coin-tcScale) = (ls.map DyadicLabel.value).sum+t.value-1 := by
    have hcut' : ∀ v∈ls, (1:Rat)/32 ≤ v.value := fun v hv => hcut.trans (hmin v hv)
    rw [sum_scaled_valid ls hvalid hcut', (finite_coin t ht hcut).2, ← hw, ← scaled_add]
    have hh : tcScale ≤ c.w+t.coin := Nat.le_of_lt hmass
    rw [scaled, scaled, Nat.cast_sub hh, sub_div]
    norm_num [tcScale]
  refine ⟨b,d,cells,c,hb,hbck,hl,hupper,hc,hw,hr,hcc,?_⟩
  intro u hu hKu
  simpa only [hg] using checked_cell_outside_bound b hb hbck t.coin d c hcc u hu hKu

#print axioms checked_cell_outside_bound
#print axioms actual_carrier_checked_outside

end H6Finite
