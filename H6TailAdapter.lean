module

public import H6RationalMoment
public import H6RationalMassBound
public import H6WeightedExpansion

@[expose] public section


/-! Compose the three verified H6 tail source primitives on literal,
already-normalized rational prime-power rows. The original real-to-dyadic
carrier construction is outside this module. -/

namespace Erdos708.H6TailAdapter

open H6WeightedExpansion

def atoms (r : PrimePowerRow) : List Choice :=
  r.increments.map (fun ea => ⟨r.base^ea.1, ea.2⟩)

def outsideAt (n : Nat) (r : PrimePowerRow) : Rat := qsum (eval n) (atoms r)

def scaleRow (s : Rat) (r : PrimePowerRow) : PrimePowerRow :=
  ⟨r.base, r.increments.map (fun ea => (ea.1, s*ea.2))⟩

def scaleAtom (s : Rat) (c : Choice) : Choice := ⟨c.modulus,s*c.weight⟩

private theorem atoms_scale (s : Rat) (r : PrimePowerRow) :
    atoms (scaleRow s r) = (atoms r).map (scaleAtom s) := by
  simp only [atoms, scaleRow, scaleAtom, List.map_map, Function.comp_def]

private theorem eval_scale (n : Nat) (s : Rat) (c : Choice) :
    eval n (scaleAtom s c) = s*eval n c := by
  by_cases h : c.modulus ∣ n
  · simp [eval,scaleAtom,h]
  · simp [eval,scaleAtom,h,Rat.mul_zero]

private theorem density_scale (s : Rat) (c : Choice) :
    density (scaleAtom s c) = s*density c := by
  simp only [density,scaleAtom,Rat.div_def]
  grind

private theorem qsum_scalemap (f : Choice → Rat) (s : Rat) (xs : List Choice)
    (hf : ∀ x, f (scaleAtom s x) = s*f x) :
    qsum f (xs.map (scaleAtom s)) = s*qsum f xs := by
  induction xs with
  | nil => simp [qsum,Rat.mul_zero]
  | cons x xs ih =>
    simp only [qsum,List.map_cons,hf,ih]
    grind

theorem outsideAt_scale (n : Nat) (s : Rat) (r : PrimePowerRow) :
    outsideAt n (scaleRow s r) = s*outsideAt n r := by
  unfold outsideAt
  rw [atoms_scale,qsum_scalemap _ _ _ (eval_scale n s)]

theorem footprint_scale (s : Rat) (r : PrimePowerRow) :
    rowFootprint (scaleRow s r) = s*rowFootprint r := by
  change qsum density (atoms (scaleRow s r)) = s*qsum density (atoms r)
  rw [atoms_scale,qsum_scalemap _ _ _ (density_scale s)]

theorem row_factor (n : Nat) (r : PrimePowerRow) :
    qsum (eval n) (rowChoices r) = 1+outsideAt n r := by
  change eval n oneChoice + outsideAt n r = 1+outsideAt n r
  have ho : eval n oneChoice = 1 := by simp [eval,oneChoice]
  rw [ho]

theorem scaled_moment_product (n : Nat) (q : Rat) (rs : List PrimePowerRow) :
    H6RationalMoment.momentProduct q (rs.map (outsideAt n)) =
      rowProduct n ((rs.map (scaleRow (q-1))).map rowChoices) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,H6RationalMoment.momentProduct,rowProduct,
      row_factor,outsideAt_scale,ih]

def footprintMass (rs : List PrimePowerRow) : Rat :=
  H6RationalMassBound.mass (rs.map rowFootprint)

theorem footprintMass_scale (s : Rat) (rs : List PrimePowerRow) :
    footprintMass (rs.map (scaleRow s)) = s*footprintMass rs := by
  induction rs with
  | nil => simp [footprintMass,H6RationalMassBound.mass,Rat.mul_zero]
  | cons r rs ih =>
    change rowFootprint (scaleRow s r)+footprintMass (rs.map (scaleRow s)) =
      s*(rowFootprint r+footprintMass rs)
    rw [footprint_scale,ih]
    grind

private theorem density_product_as_plus (rs : List PrimePowerRow) :
    primePowerDensityProduct rs = H6RationalMassBound.scaledPlus 1 (rs.map rowFootprint) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [primePowerDensityProduct,H6RationalMassBound.scaledPlus,List.map_cons,ih]
    grind

private theorem qsum_nonnegative (f : Choice → Rat) (xs : List Choice)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ qsum f xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have hu := hf x (by simp)
    have ht := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    change 0 ≤ f x+qsum f xs
    grind

private theorem atoms_good (r : PrimePowerRow) (hr : validPowerRow r) :
    ∀ x ∈ atoms r, 0 < x.modulus ∧ 0 ≤ x.weight := by
  intro x hx
  obtain ⟨ea,hea,rfl⟩ := List.mem_map.mp hx
  exact ⟨Nat.pow_pos hr.1, hr.2 ea hea⟩

theorem outside_nonneg (n : Nat) (r : PrimePowerRow) (hr : validPowerRow r) :
    0 ≤ outsideAt n r := by
  apply qsum_nonnegative
  intro x hx
  have h := (atoms_good r hr x hx).2
  unfold eval
  split
  · exact h
  · exact Rat.le_refl

theorem footprint_nonneg (r : PrimePowerRow) (hr : validPowerRow r) :
    0 ≤ rowFootprint r := by
  apply qsum_nonnegative
  intro x hx
  have h := atoms_good r hr x hx
  have hp : 0 < (x.modulus : Rat) := Rat.natCast_lt_natCast.2 h.1
  rw [density,Rat.div_def]
  exact Rat.mul_nonneg h.2 (Rat.le_of_lt (Rat.inv_pos.2 hp))

private theorem valid_scale (s : Rat) (hs : 0 ≤ s) (r : PrimePowerRow) (hr : validPowerRow r) :
    validPowerRow (scaleRow s r) := by
  refine ⟨hr.1,?_⟩
  intro ea hea
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hea
  exact Rat.mul_nonneg hs (hr.2 x hx)

private theorem psum_mul (f : Nat → Rat) (c : Rat) (N : Nat) :
    psum (fun n => c*f n) N = c*psum f N := by
  induction N with
  | zero => simp [psum,Rat.mul_zero]
  | succ N ih => simp only [psum,ih]; grind

private theorem psum_mono (f g : Nat → Rat) (hc : ∀ n, f n ≤ g n) (N : Nat) :
    psum f N ≤ psum g N := by
  induction N with
  | zero => exact Rat.le_refl
  | succ N ih =>
    have h := hc (N+1)
    change psum f N+f (N+1) ≤ psum g N+g (N+1)
    grind

private theorem momentProduct_nonneg {q : Rat} (hq : 1 ≤ q) (xs : List Rat)
    (hxs : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ H6RationalMoment.momentProduct q xs := by
  induction xs with
  | nil => change (0:Rat) ≤ 1; decide +kernel
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have hs : 0 ≤ q-1 := by grind
    have hh := Rat.mul_nonneg hs hx
    have ha : 0 ≤ 1+(q-1)*x := by grind
    exact Rat.mul_nonneg ha (ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)))

/-- Formal local H6 tail source estimate on the literal positive prefix.
The input rows are the already-capped/truncated normalized rational
increments; the upper reciprocal mass and per-coordinate cap are explicit. -/
theorem filtered_tail_source_bound (N k t : Nat) (q a : Rat) (rows : List PrimePowerRow)
    (hQ : 2 ≤ q) (hk : (k:Rat) ≤ a) (hc : rows.Pairwise basesCoprime)
    (hg : ∀ r ∈ rows, validPowerRow r)
    (hcap : ∀ r ∈ rows, ∀ n, outsideAt n r ≤ 1)
    (hMass : (q-1)*footprintMass rows ≤ (5125/2048:Rat)*((t+1:Nat):Rat))
    (keep : Nat → Bool) :
    q^(k+1)*psum (fun n => if keep n then
        H6RationalMoment.positivePart (H6RationalMoment.mass (rows.map (outsideAt n))-a)
        else 0) N ≤ (N:Rat)*(49/4:Rat)^(t+1) := by
  let rs := rows.map (scaleRow (q-1))
  have hQ0 : 0 ≤ q := by grind
  have hQ1 : 1 ≤ q := by grind
  have hQm : 0 ≤ q-1 := by grind
  have hC : rs.Pairwise basesCoprime := List.pairwise_map.mpr hc
  have hG : ∀ r ∈ rs, validPowerRow r := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact valid_scale _ hQm x (hg x hx)
  have hs : ∀ n, ∀ x ∈ rows.map (outsideAt n), 0 ≤ x ∧ x ≤ 1 := by
    intro n x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact ⟨outside_nonneg n r (hg r hr), hcap r hr n⟩
  have hp : primePowerDensityProduct rs ≤ (49/4:Rat)^(t+1) := by
    rw [density_product_as_plus]
    have hp0 : ∀ x ∈ rs.map rowFootprint, (0:Rat) ≤ x := by
      intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      exact footprint_nonneg r (hG r hr)
    have hb : footprintMass rs ≤ (5125/2048:Rat)*((t+1:Nat):Rat) := by
      change footprintMass (rows.map (scaleRow (q-1))) ≤ _
      rw [footprintMass_scale]
      exact hMass
    exact H6RationalMassBound.h6_ordinary_product_bound _ hp0 t hb
  rw [← psum_mul]
  have hsum : psum (fun n => rowProduct n (rs.map rowChoices)) N ≤
      (N:Rat)*primePowerDensityProduct rs := primePower_prefix_bound N rs hC hG
  refine Rat.le_trans ?_ (Rat.le_trans hsum
    (Rat.mul_le_mul_of_nonneg_left hp (Rat.natCast_le_natCast.2 (Nat.zero_le _))))
  apply psum_mono
  intro n
  rw [← scaled_moment_product n q rows]
  split
  · exact H6RationalMoment.hinge_product hQ k hk _ (hs n)
  · rw [Rat.mul_zero]
    exact momentProduct_nonneg hQ1 _ (fun x hx => (hs n x hx).1)

/-- Literal truncation followed by exact division by the terminal value. -/
def normalizedRetained (L : Nat) (theta : Rat) (rows : List PrimePowerRow) : List PrimePowerRow :=
  (rows.map (truncatePowerRow L)).map (scaleRow (1/theta))

/-- Tail specialization at q=7/2, with exact theta normalization and
retained reciprocal budget. The input cap and retained mass are still
hypotheses to establish for the actual carrier constructor. -/
theorem filtered_tail_source_theta (N L k t : Nat) (a theta : Rat)
    (rows : List PrimePowerRow)
    (hTheta : 0 < theta) (ht : 1/theta ≤ ((t+1:Nat):Rat))
    (hk : (k:Rat) ≤ a) (hc : rows.Pairwise basesCoprime)
    (hg : ∀ r ∈ rows, validPowerRow r)
    (hcap : ∀ r ∈ rows, ∀ n, outsideAt n (truncatePowerRow L r) ≤ theta)
    (hMass : footprintMass (rows.map (truncatePowerRow L)) ≤ 1025/1024)
    (keep : Nat → Bool) :
    (7/2:Rat)^(k+1)*psum (fun n => if keep n then
      H6RationalMoment.positivePart
        (H6RationalMoment.mass ((normalizedRetained L theta rows).map (outsideAt n))-a)
      else 0) N ≤ (N:Rat)*(49/4:Rat)^(t+1) := by
  let rr := rows.map (truncatePowerRow L)
  let rs := normalizedRetained L theta rows
  have hθ0 : theta ≠ 0 := Rat.ne_of_gt hTheta
  have hn : 0 ≤ (1:Rat)/theta := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.2 hTheta)
  have hcR : rr.Pairwise basesCoprime := List.pairwise_map.mpr hc
  have hcS : rs.Pairwise basesCoprime := List.pairwise_map.mpr hcR
  have hGr : ∀ x ∈ rr, validPowerRow x := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact truncation_preserves_good L r (hg r hr)
  have hGs : ∀ x ∈ rs, validPowerRow x := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact valid_scale _ hn r (hGr r hr)
  have hCaps : ∀ x ∈ rs, ∀ n, outsideAt n x ≤ 1 := by
    intro x hx n
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    rw [outsideAt_scale]
    have hu := Rat.mul_le_mul_of_nonneg_left (hcap r hr n) hn
    rwa [Rat.div_mul_cancel hθ0] at hu
  have hB : ((7/2:Rat)-1)*footprintMass rs ≤ (5125/2048:Rat)*((t+1:Nat):Rat) := by
    change ((7/2:Rat)-1)*footprintMass (rr.map (scaleRow (1/theta))) ≤ _
    rw [footprintMass_scale]
    have hq : (0:Rat) ≤ 7/2-1 := by decide +kernel
    have hc : (0:Rat) ≤ ((7/2:Rat)-1)*(1025/1024) := by decide +kernel
    have hcoef : (((7/2:Rat)-1)*(1025/1024)) = 5125/2048 := by decide +kernel
    calc
      _ = (((7/2:Rat)-1)*(1/theta))*footprintMass rr := by grind
      _ ≤ (((7/2:Rat)-1)*(1/theta))*(1025/1024) :=
        Rat.mul_le_mul_of_nonneg_left hMass (Rat.mul_nonneg hq hn)
      _ = (((7/2:Rat)-1)*(1025/1024))*(1/theta) := by grind
      _ ≤ (((7/2:Rat)-1)*(1025/1024))*((t+1:Nat):Rat) :=
        Rat.mul_le_mul_of_nonneg_left ht hc
      _ = _ := by rw [hcoef]
  exact filtered_tail_source_bound N k t (7/2) a rs (by decide +kernel)
    hk hcS hGs hCaps hB keep

end Erdos708.H6TailAdapter

#print axioms Erdos708.H6TailAdapter.outsideAt_scale
#print axioms Erdos708.H6TailAdapter.footprint_scale
#print axioms Erdos708.H6TailAdapter.scaled_moment_product
#print axioms Erdos708.H6TailAdapter.footprintMass_scale
#print axioms Erdos708.H6TailAdapter.filtered_tail_source_bound
#print axioms Erdos708.H6TailAdapter.filtered_tail_source_theta
