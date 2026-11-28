module

public import H6Finite.Certificate
public import Init.Data.Rat.Lemmas

@[expose] public section


/-! Actual rounded mantissas select the finite certificate exactly. -/
namespace H6Finite

structure DyadicLabel where
  j : Nat
  e : Nat

def DyadicLabel.valid (d : DyadicLabel) : Prop :=
  16 ≤ d.j ∧ d.j ≤ 31 ∧ d.j ≤ 2^d.e

/-- This is the actual rounded grid weight, before 512-scaling. -/
def DyadicLabel.value (d : DyadicLabel) : Rat :=
  (d.j : Rat) / ((2^d.e : Nat) : Rat)

def DyadicLabel.coin (d : DyadicLabel) : Nat :=
  d.j * 2^(9-d.e)

def scaled (w : Nat) : Rat := (w : Rat) / 512

private theorem div_le_iff_pos {x y z : Rat} (hy : 0<y) :
    x/y ≤ z ↔ x ≤ z*y := by
  simpa only [Rat.not_lt] using (not_congr (Rat.lt_div_iff (a:=z) (b:=x) hy))

private theorem le_div_iff_pos {x y z : Rat} (hz : 0<z) :
    x ≤ y/z ↔ x*z ≤ y := by
  simpa only [Rat.not_lt] using (not_congr (Rat.div_lt_iff (a:=y) (c:=x) hz))

private theorem frac_le_iff {x y u v : Rat} (hy : 0<y) (hv : 0<v) :
    x/y ≤ u/v ↔ x*v ≤ u*y := by
  rw [le_div_iff_pos hv]
  have hh : x / y * v = (x * v) / y := by
    calc
      x / y * v = (x * y⁻¹) * v := by rw [Rat.div_def]
      _ = x * (y⁻¹ * v) := Rat.mul_assoc _ _ _
      _ = x * (v * y⁻¹) := by rw [Rat.mul_comm y⁻¹ v]
      _ = (x * v) / y := by rw [Rat.div_def, Rat.mul_assoc]
  rw [hh, div_le_iff_pos hy]

private theorem denPos (d : DyadicLabel) : 0<(((2^d.e : Nat) : Rat)) :=
  Rat.natCast_pos.mpr (Nat.pow_pos (by decide))

/-- No valid mantissa at exponent ≥10 can lie in a finite H6 band. -/
theorem finite_cutoff_iff (d : DyadicLabel) :
    (1:Rat)/32 ≤ d.value ↔ 2^d.e ≤ 32*d.j := by
  unfold DyadicLabel.value
  rw [frac_le_iff (by decide : (0:Rat)<32) (denPos d)]
  rw [Rat.one_mul, Rat.mul_comm (d.j : Rat) 32, ← Rat.natCast_ofNat (a:=32),
    ← Rat.natCast_mul, Rat.natCast_le_natCast]

theorem finite_exponent (d : DyadicLabel) (hd : d.valid)
    (hcut : (1:Rat)/32 ≤ d.value) : 4 ≤ d.e ∧ d.e ≤ 9 := by
  have hup : 2^d.e ≤ 32*31 :=
    Nat.le_trans ((finite_cutoff_iff d).mp hcut) (Nat.mul_le_mul_left 32 hd.2.1)
  constructor
  · by_cases h : 4 ≤ d.e
    · exact h
    · have he : d.e ≤ 3 := by omega
      have h8 : 2^d.e ≤ 2^3 := Nat.pow_le_pow_right (by decide) he
      unfold DyadicLabel.valid at hd
      omega
  · by_cases h : d.e ≤ 9
    · exact h
    · have he : 10 ≤ d.e := by omega
      have h10 : 2^10 ≤ 2^d.e := Nat.pow_le_pow_right (by decide) he
      omega

private theorem checked_small_shapes :
    ((List.range 10).all fun e => (List.range 32).all fun j =>
      let d : DyadicLabel := ⟨j,e⟩
      decide ((16≤j ∧ j≤31 ∧ j≤2^e) →
        d.coin ∈ levels ∧ j*512=d.coin*2^e)) = true := by decide +kernel

/-- Membership and an exact cross-product identity, not merely a label convention. -/
theorem finite_coin (d : DyadicLabel) (hd : d.valid)
    (hcut : (1:Rat)/32 ≤ d.value) :
    d.coin ∈ levels ∧ d.value = scaled d.coin := by
  obtain ⟨j,e⟩ := d
  have hj : j ∈ List.range 32 := by
    rw [List.mem_range]
    exact Nat.lt_succ_of_le hd.2.1
  have he : e ∈ List.range 10 := by
    rw [List.mem_range]
    exact Nat.lt_succ_of_le (finite_exponent ⟨j,e⟩ hd hcut).2
  have h := (List.all_eq_true.mp (List.all_eq_true.mp checked_small_shapes e he) j hj)
  have h' := of_decide_eq_true h hd
  refine ⟨h'.1, ?_⟩
  unfold DyadicLabel.value scaled
  simp only [← Rat.intCast_natCast]
  change ((j : Int) : Rat) / (((2^e : Nat) : Int) : Rat) =
    (((DyadicLabel.coin ⟨j,e⟩ : Nat) : Int) : Rat) / ((512 : Int) : Rat)
  rw [← Rat.divInt_eq_div, ← Rat.divInt_eq_div]
  have hp : 0 < (2^e : Nat) := Nat.pow_pos (by decide)
  have hn : ((2^e : Nat) : Int) ≠ 0 := by omega
  apply (Rat.divInt_eq_divInt_iff hn (by decide)).2
  change (j : Int) * ((512 : Nat) : Int) =
    ((DyadicLabel.coin ⟨j,e⟩ : Nat) : Int) * ((2^e : Nat) : Int)
  rw [← Int.natCast_mul, ← Int.natCast_mul, h'.2]

theorem scaled_mono_iff (a b : Nat) : scaled a ≤ scaled b ↔ a≤b := by
  unfold scaled
  have hp : (0:Rat)<512 := by decide
  rw [frac_le_iff hp hp]
  have h := not_congr (Rat.mul_lt_mul_right (a:=(b:Rat)) (b:=(a:Rat)) hp)
  exact (by simpa only [Rat.not_lt] using h : _ ↔ (a:Rat) ≤ (b:Rat)).trans Rat.natCast_le_natCast

theorem scaled_add (a b : Nat) : scaled (a+b) = scaled a + scaled b := by
  unfold scaled
  simp [Rat.natCast_add, Rat.div_def, Rat.add_mul]

private theorem sum_coins (ls : List DyadicLabel)
    (hd : ∀ d∈ls, d.valid) (hc : ∀ d∈ls, (1:Rat)/32 ≤ d.value) :
    (ls.map DyadicLabel.value).sum = scaled (ls.map DyadicLabel.coin).sum := by
  induction ls with
  | nil => decide +kernel
  | cons d ls ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [(finite_coin d (hd d (by simp)) (hc d (by simp))).2, scaled_add]
    rw [ih (fun x hx => hd x (by simp [hx])) (fun x hx => hc x (by simp [hx]))]

theorem finite_carrier_coordinates (t : DyadicLabel) (ls : List DyadicLabel)
    (ht : t.valid) (hcut : (1:Rat)/32 ≤ t.value)
    (hd : ∀ d∈ls, d.valid) (hmin : ∀ d∈ls, t.value ≤ d.value)
    (hprev : (ls.map DyadicLabel.value).sum ≤ 1)
    (hcross : 1 < (ls.map DyadicLabel.value).sum+t.value) :
    t.coin ∈ levels ∧ (∀ c∈ls.map DyadicLabel.coin, c ∈ allowed t.coin) ∧
    (ls.map DyadicLabel.coin).sum ≤ 512 ∧ 512 < (ls.map DyadicLabel.coin).sum+t.coin := by
  have hsCut (v) (hv : v∈ls) := Rat.le_trans hcut (hmin v hv)
  obtain ⟨hj,je⟩ := finite_coin t ht hcut
  let coins := ls.map DyadicLabel.coin
  have coin_legal : ∀ c∈coins, c ∈ allowed t.coin := by
    intro c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    obtain ⟨ok,he⟩ := finite_coin v (hd v hv) (hsCut v hv)
    have h := hmin v hv
    rw [je,he,scaled_mono_iff] at h
    simp [allowed,ok,h]
  have psum : (ls.map DyadicLabel.value).sum = scaled coins.sum := sum_coins ls hd hsCut
  have hone : scaled 512 = 1 := by decide +kernel
  have hmass : coins.sum≤512 := by
    rw [psum,← hone] at hprev
    exact (scaled_mono_iff ..).mp hprev
  have hx : 512<coins.sum+t.coin := by
    by_cases hh : 512 < coins.sum+t.coin
    · exact hh
    · have casele : coins.sum+t.coin≤512 := by omega
      rw [psum,je,← scaled_add] at hcross
      have hb := (scaled_mono_iff ..).mpr casele
      rw [hone] at hb
      exact False.elim ((Rat.not_lt.mpr hb) hcross)
  exact ⟨hj,coin_legal,hmass,hx⟩

/-- Any true rounded list ending at a finite terminal, with ≤1 preceding weight
and >1 total, produces a literal finite moment-and-bin witness. The inputs
are actual dyadic rationals with mixed denominators. -/
theorem finite_carrier_certificate (t : DyadicLabel) (ls : List DyadicLabel)
    (ht : t.valid) (hcut : (1:Rat)/32 ≤ t.value)
    (hd : ∀ d∈ls, d.valid) (hmin : ∀ d∈ls, t.value ≤ d.value)
    (hprev : (ls.map DyadicLabel.value).sum ≤ 1)
    (hcross : 1 < (ls.map DyadicLabel.value).sum+t.value) :
    ∃ (b : Band) (d : Nat) (cells : List Cell) (x : Cell),
      b ∈ [band0,band1,band2,band3,band4] ∧ bandCheck b = true ∧
      x ∈ cells ∧ x.w = (ls.map DyadicLabel.coin).sum ∧
      ls.length+1 ≤ heightAt d x.w ∧ cellCheck primes b t.coin d x = true := by
  obtain ⟨hj,hcoins,hmass,hx⟩ := finite_carrier_coordinates t ls ht hcut hd hmin hprev hcross
  obtain ⟨b,d,cells,hb,hband,hrow⟩ := certified_terminal t.coin hj
  obtain ⟨x,hx1,hx2,hrank,hcert⟩ := row_sound hrow (ls.map DyadicLabel.coin) hcoins hmass hx
  exact ⟨b,d,cells,x,hb,hband,hx1,hx2,by simpa using hrank,hcert⟩

#print axioms finite_cutoff_iff
#print axioms finite_exponent
#print axioms finite_coin
#print axioms finite_carrier_certificate

end H6Finite

namespace H6Finite
/-! Exact band routing, retaining the special upper endpoint in the first band. -/
abbrev InBand (b : Band) (j : Nat) : Prop :=
  0 < b.rootDen ∧ b.rootDen ≤ 32 ∧ 512 ≤ b.rootDen*j ∧
    (b.rootDen*j < 1024 ∨ b.rootDen=2 ∧ j=512)

private theorem inBand0 : (band0Levels.all fun j => decide (InBand band0 j)) = true := by decide +kernel
private theorem inBand1 : (band1Levels.all fun j => decide (InBand band1 j)) = true := by decide +kernel
private theorem inBand2 : (band2Levels.all fun j => decide (InBand band2 j)) = true := by decide +kernel
private theorem inBand3 : (band3Levels.all fun j => decide (InBand band3 j)) = true := by decide +kernel
private theorem inBand4 : (band4Levels.all fun j => decide (InBand band4 j)) = true := by decide +kernel

theorem certified_terminal_in_band (j : Nat) (hj : j ∈ levels) :
    ∃ (b : Band) (d : Nat) (cells : List Cell), b ∈ [band0,band1,band2,band3,band4] ∧
      InBand b j ∧ bandCheck b = true ∧ rowCheck primes b j d cells = true := by
  have h : j ∈ band0Levels ∨ j ∈ band1Levels ∨ j ∈ band2Levels ∨ j ∈ band3Levels ∨ j ∈ band4Levels :=
    of_decide_eq_true (List.all_eq_true.mp allLevelsRouted j hj)
  rcases h with h | h | h | h | h
  · obtain ⟨d,cs,hc⟩ := band0Exists j h
    exact ⟨band0,d,cs,by simp,of_decide_eq_true (List.all_eq_true.mp inBand0 j h),band0_checked,hc⟩
  · obtain ⟨d,cs,hc⟩ := band1Exists j h
    exact ⟨band1,d,cs,by simp,of_decide_eq_true (List.all_eq_true.mp inBand1 j h),band1_checked,hc⟩
  · obtain ⟨d,cs,hc⟩ := band2Exists j h
    exact ⟨band2,d,cs,by simp,of_decide_eq_true (List.all_eq_true.mp inBand2 j h),band2_checked,hc⟩
  · obtain ⟨d,cs,hc⟩ := band3Exists j h
    exact ⟨band3,d,cs,by simp,of_decide_eq_true (List.all_eq_true.mp inBand3 j h),band3_checked,hc⟩
  · obtain ⟨d,cs,hc⟩ := band4Exists j h
    exact ⟨band4,d,cs,by simp,of_decide_eq_true (List.all_eq_true.mp inBand4 j h),band4_checked,hc⟩

def bandLower (b : Band) : Rat := 1 / (b.rootDen : Rat)

theorem band_gate_semantic (b : Band) (j : Nat) (h : InBand b j) :
    (1:Rat)/32 ≤ bandLower b ∧ bandLower b ≤ scaled j ∧
    (scaled j < 2 * bandLower b ∨ bandLower b = (1:Rat)/2 ∧ scaled j = 1) := by
  have hp : (0:Rat) < (b.rootDen : Rat) := Rat.natCast_pos.mpr h.1
  have h512 : (0:Rat)<512 := by decide
  unfold bandLower scaled
  refine ⟨?_,?_,?_⟩
  · rw [frac_le_iff (by decide : (0:Rat)<32) hp, Rat.one_mul, Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr h.2.1
  · rw [frac_le_iff hp h512, Rat.one_mul, Rat.mul_comm (j:Rat) (b.rootDen:Rat),
      ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr h.2.2.1
  · rcases h.2.2.2 with hlt | ⟨ht,hj⟩
    · left
      have h2 : (2:Rat) * (1 / (b.rootDen:Rat)) = (2:Rat)/(b.rootDen:Rat) := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]
      rw [h2, Rat.lt_div_iff hp]
      have hm : (j:Rat) / 512 * (b.rootDen:Rat) = (((b.rootDen*j : Nat) : Rat)) / 512 := by
        calc
          _ = (j:Rat) * (512:Rat)⁻¹ * (b.rootDen:Rat) := by rw [Rat.div_def]
          _ = (j:Rat) * ((512:Rat)⁻¹ * (b.rootDen:Rat)) := Rat.mul_assoc _ _ _
          _ = (j:Rat) * ((b.rootDen:Rat) * (512:Rat)⁻¹) := by rw [Rat.mul_comm ((512:Rat)⁻¹) (b.rootDen:Rat)]
          _ = ((j:Rat)*(b.rootDen:Rat)) * (512:Rat)⁻¹ := (Rat.mul_assoc _ _ _).symm
          _ = ((b.rootDen:Rat)*(j:Rat)) * (512:Rat)⁻¹ := by rw [Rat.mul_comm (j:Rat) (b.rootDen:Rat)]
          _ = _ := by rw [Rat.natCast_mul, Rat.div_def]
      rw [hm, Rat.div_lt_iff h512]
      have hh : (((b.rootDen*j : Nat) : Rat)) < (1024:Rat) := Rat.natCast_lt_natCast.mpr hlt
      have he : (2:Rat) * (512:Rat) = 1024 := by decide +kernel
      simpa only [he] using hh
    · right
      simp only [ht,hj]
      decide +kernel

/-- The output packet is in the actual half-open band of the terminal (with the top endpoint 1 included). -/
theorem finite_carrier_in_actual_band (t : DyadicLabel) (ls : List DyadicLabel)
    (ht : t.valid) (hcut : (1:Rat)/32 ≤ t.value)
    (hd : ∀ d∈ls, d.valid) (hmin : ∀ d∈ls, t.value ≤ d.value)
    (hprev : (ls.map DyadicLabel.value).sum ≤ 1)
    (hcross : 1 < (ls.map DyadicLabel.value).sum+t.value) :
    ∃ (b : Band) (d : Nat) (cells : List Cell) (x : Cell),
      b ∈ [band0,band1,band2,band3,band4] ∧ bandCheck b = true ∧
      (1:Rat)/32 ≤ bandLower b ∧ bandLower b ≤ t.value ∧
      (t.value < 2*bandLower b ∨ bandLower b = (1:Rat)/2 ∧ t.value=1) ∧
      x ∈ cells ∧ x.w = (ls.map DyadicLabel.coin).sum ∧
      ls.length+1 ≤ heightAt d x.w ∧ cellCheck primes b t.coin d x = true := by
  obtain ⟨hj,hcoins,hmass,hx⟩ := finite_carrier_coordinates t ls ht hcut hd hmin hprev hcross
  obtain ⟨b,d,cells,hb,hgeo,hband,hrow⟩ := certified_terminal_in_band t.coin hj
  have geo := band_gate_semantic b t.coin hgeo
  rw [← (finite_coin t ht hcut).2] at geo
  obtain ⟨x,hx1,hx2,hrank,hcert⟩ := row_sound hrow (ls.map DyadicLabel.coin) hcoins hmass hx
  exact ⟨b,d,cells,x,hb,hband,geo.1,geo.2.1,geo.2.2,hx1,hx2,by simpa using hrank,hcert⟩

#print axioms finite_carrier_in_actual_band
#print axioms certified_terminal_in_band
#print axioms band_gate_semantic

end H6Finite

namespace H6Finite
def Q.value (q : Q) : Rat := (q.n : Rat) / (q.d : Rat)

private theorem checked_window_caps :
    ([band0,band1,band2,band3,band4].all fun b =>
      decide (0 < binDen b ∧ b.K.value * (binDen b : Rat) ≤ (nBins b : Rat))) = true :=
  by decide +kernel

/-- A real-valued proof does not need to choose a rounding convention for the
last truncated bin: after dyadic rounding even arbitrary rational u<K
has an exact floor index lying strictly inside the checked discrete range. -/
theorem actual_outside_bin (b : Band) (hb : b ∈ [band0,band1,band2,band3,band4])
    (u : Rat) (hu : 0 ≤ u) (hK : u < b.K.value) :
    ∃ k : Nat, k < nBins b ∧
      (k : Rat) / (binDen b : Rat) ≤ u ∧ u < ((k+1 : Nat) : Rat) / (binDen b : Rat) := by
  obtain ⟨hB,hcap⟩ := of_decide_eq_true (List.all_eq_true.mp checked_window_caps b hb)
  have hBr : (0:Rat)<(binDen b:Rat) := Rat.natCast_pos.mpr hB
  let z := u * (binDen b : Rat)
  have hnon : 0 ≤ z := Rat.mul_nonneg hu (Rat.le_of_lt hBr)
  have hfloor : 0 ≤ z.floor := Rat.le_floor_iff.mpr (by simpa using hnon)
  let k := z.floor.toNat
  have hkf : (k : Int) = z.floor := Int.toNat_of_nonneg hfloor
  have hz : z < (nBins b : Rat) := by
    apply Rat.not_le.mp
    intro h
    exact (Rat.not_lt.mpr (Rat.le_trans hcap h)) ((Rat.mul_lt_mul_right hBr).mpr hK)
  have hz' : z.floor < (nBins b : Int) :=
    Rat.floor_lt_iff.mpr (by simpa only [Rat.intCast_natCast] using hz)
  have hd : k < nBins b := by omega
  have hlow : (k:Rat) ≤ z := by
    simpa only [← Rat.intCast_natCast, hkf] using Rat.floor_le z
  have hh : (((k+1:Nat):Rat)) = ((z.floor+1:Int):Rat) := by
    rw [← Rat.intCast_natCast, Int.natCast_add, hkf]
    rfl
  have hhigh : z < ((k+1:Nat):Rat) := by rw [hh]; exact Rat.lt_floor_add_one z
  exact ⟨k,hd,(div_le_iff_pos hBr).mpr hlow,(Rat.lt_div_iff hBr).mpr hhigh⟩

#print axioms actual_outside_bin

end H6Finite
