module

public import Lean

@[expose] public section


namespace Erdos708.H6RationalProduct

def mass : List Rat → Rat
  | [] => 0
  | x :: xs => x + mass xs

def miss (a : Rat) : List Rat → Rat
  | [] => 1
  | x :: xs => (1-a*x)*miss a xs

theorem compact {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    ∃ m : Nat, ∃ f : Rat, 0 ≤ f ∧ f < 1 ∧
      mass xs = (m : Rat)+f ∧ (1-a)^m*(1-a*f) ≤ miss a xs := by
  induction xs with
  | nil =>
    refine ⟨0, 0, by decide, by decide, ?_, ?_⟩
    · simp [mass, Rat.add_zero]
    · simp only [miss, Rat.pow_zero, Rat.mul_zero, Rat.one_mul]
      decide +kernel
  | cons x xs ih =>
    have h := hx x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 :=
      fun y hy => hx y (List.mem_cons_of_mem x hy)
    obtain ⟨m,f,hf0,hf1,hs,hp⟩ := ih ht
    have hbase : 0 ≤ 1-a := by grind
    have hxterm : 0 ≤ 1-a*x := by
      have := Rat.mul_le_mul_of_nonneg_left h.2 ha0
      grind
    have hpow : 0 ≤ (1-a)^m := Rat.pow_nonneg hbase
    by_cases hxf : x+f < 1
    · have hpair : 1-a*(x+f) ≤ (1-a*x)*(1-a*f) := by
        have := Rat.mul_nonneg (Rat.mul_nonneg ha0 ha0) (Rat.mul_nonneg h.1 hf0)
        grind
      refine ⟨m,x+f,by grind,hxf,?_,?_⟩
      · grind [mass]
      · change (1-a)^m*(1-a*(x+f)) ≤ (1-a*x)*miss a xs
        calc
          (1-a)^m*(1-a*(x+f)) ≤ (1-a)^m*((1-a*x)*(1-a*f)) :=
            Rat.mul_le_mul_of_nonneg_left hpair hpow
          _ = (1-a*x)*((1-a)^m*(1-a*f)) := by grind
          _ ≤ (1-a*x)*miss a xs := Rat.mul_le_mul_of_nonneg_left hp hxterm
    · have hpair : (1-a)*(1-a*(x+f-1)) ≤ (1-a*x)*(1-a*f) := by
        have hx1 : 0 ≤ 1-x := by grind
        have hf' : 0 ≤ 1-f := by grind
        have := Rat.mul_nonneg (Rat.mul_nonneg ha0 ha0) (Rat.mul_nonneg hx1 hf')
        grind
      refine ⟨m+1,x+f-1,by grind,by grind,?_,?_⟩
      · simp only [mass, hs, Rat.natCast_add]
        grind
      · change (1-a)^(m+1)*(1-a*(x+f-1)) ≤ (1-a*x)*miss a xs
        rw [Rat.pow_succ]
        calc
          ((1-a)^m*(1-a))*(1-a*(x+f-1)) = (1-a)^m*((1-a)*(1-a*(x+f-1))) := by grind
          _ ≤ (1-a)^m*((1-a*x)*(1-a*f)) := Rat.mul_le_mul_of_nonneg_left hpair hpow
          _ = (1-a*x)*((1-a)^m*(1-a*f)) := by grind
          _ ≤ (1-a*x)*miss a xs := Rat.mul_le_mul_of_nonneg_left hp hxterm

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

theorem lower_of_mass {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    (m : Nat) {f : Rat} (hf0 : 0 ≤ f) (hf1 : f < 1)
    (hsum : mass xs ≤ (m : Rat)+f) :
    (1-a)^m*(1-a*f) ≤ miss a xs := by
  obtain ⟨k,g,hg0,hg1,he,hp⟩ := compact ha0 ha1 xs hx
  rw [he] at hsum
  have hbase : 0 ≤ 1-a := by grind
  have hbase' : 1-a ≤ 1 := by grind
  have hle : k ≤ m := by
    by_cases h : k ≤ m
    · exact h
    · have hc := Rat.natCast_le_natCast.mpr (show m+1 ≤ k by omega)
      simp only [Rat.natCast_add] at hc
      grind
  apply Rat.le_trans _ hp
  by_cases h : k = m
  · subst k
    have hgf : g ≤ f := by grind
    have hlin := Rat.mul_le_mul_of_nonneg_left hgf ha0
    have hp : 1-a*f ≤ 1-a*g := by grind
    exact Rat.mul_le_mul_of_nonneg_left hp (Rat.pow_nonneg hbase)
  · have hz : 1-a*f ≤ 1 := by
      have := Rat.mul_nonneg ha0 hf0
      grind
    have hv : 1-a ≤ 1-a*g := by
      have h' : g ≤ 1 := Rat.le_of_lt hg1
      have := Rat.mul_le_mul_of_nonneg_left h' ha0
      grind
    calc
      (1-a)^m*(1-a*f) ≤ (1-a)^m*1 :=
        Rat.mul_le_mul_of_nonneg_left hz (Rat.pow_nonneg hbase)
      _ = (1-a)^m := Rat.mul_one _
      _ ≤ (1-a)^(k+1) := powDrop hbase hbase' _ _ (by omega)
      _ = (1-a)^k*(1-a) := Rat.pow_succ _ _
      _ ≤ (1-a)^k*(1-a*g) :=
        Rat.mul_le_mul_of_nonneg_left hv (Rat.pow_nonneg hbase)

private theorem powAdd (q : Rat) (u v : Nat) : q^(u+v) = q^u*q^v := by
  induction v with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ v ih =>
    rw [Nat.add_succ, Rat.pow_succ q (u+v), Rat.pow_succ q v, ih, Rat.mul_assoc]

private theorem powMul (q : Rat) (d m : Nat) : (q^d)^m = q^(d*m) := by
  induction m with
  | zero => simp [Rat.pow_zero]
  | succ m ih =>
    rw [Nat.mul_succ, Rat.pow_succ, ih, powAdd]

private theorem powMono {q Q : Rat} (hq : 0 ≤ q) (h : q ≤ Q) (n : Nat) :
    q^n ≤ Q^n := by
  have hQ : 0 ≤ Q := Rat.le_trans hq h
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    calc
      q^n*q ≤ Q^n*q := Rat.mul_le_mul_of_nonneg_right ih hq
      _ ≤ Q^n*Q := Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg hQ)

private theorem le_cancel_right {x y d : Rat} (hd : 0 < d)
    (h : x*d ≤ y*d) : x ≤ y := by
  by_cases e : x ≤ y
  · exact e
  · have hxy : y < x := by grind
    have he := (Rat.mul_lt_mul_right hd).2 hxy
    grind

/-- Integer grid product lower bound for arbitrary finite rational lists.
In H6 the outside weights of this interface are rational after dyadic rounding. -/
theorem grid_bound {a R : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hR : 0 ≤ R)
    (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    (d n : Nat) (hd : 0 < d)
    (hroot : R^d ≤ 1-a)
    (hend : ∀ j : Nat, j < d → R^j ≤ 1-a*((j : Rat)/(d : Rat)))
    (hns : mass xs ≤ (n : Rat)/(d : Rat)) :
    R^n ≤ miss a xs := by
  let m := n/d
  let j := n%d
  have hj : j < d := Nat.mod_lt _ hd
  have he : j+d*m = n := Nat.mod_add_div n d
  have hcr := congrArg (fun v : Nat => (v : Rat)) he
  simp only [Rat.natCast_add, Rat.natCast_mul] at hcr
  have hdpos : 0 < (d : Rat) := Rat.natCast_lt_natCast.2 hd
  have hdn : (d : Rat) ≠ 0 := Rat.ne_of_gt hdpos
  have hD1 : ((n : Rat)/(d : Rat))*(d : Rat) = (n : Rat) := Rat.div_mul_cancel hdn
  have hD2 : ((j : Rat)/(d : Rat))*(d : Rat) = (j : Rat) := Rat.div_mul_cancel hdn
  have hcalc : ((n : Rat)/(d : Rat))*(d : Rat) =
      ((m : Rat)+(j : Rat)/(d : Rat))*(d : Rat) := by grind
  have hdEq : (n : Rat)/(d : Rat) = (m : Rat)+(j : Rat)/(d : Rat) := by
    apply Rat.le_antisymm
    · apply le_cancel_right hdpos
      rw [hcalc]
      exact Rat.le_refl
    · apply le_cancel_right hdpos
      rw [hcalc]
      exact Rat.le_refl
  have hf0 : 0 ≤ (j : Rat)/(d : Rat) := by
    apply le_cancel_right hdpos
    rw [Rat.zero_mul,hD2]
    exact Rat.natCast_le_natCast.2 (Nat.zero_le _)
  have hf1 : (j : Rat)/(d : Rat) < 1 := by
    apply (Rat.div_lt_iff hdpos).2
    rw [Rat.one_mul]
    exact Rat.natCast_lt_natCast.2 hj
  rw [hdEq] at hns
  have hbase : 0 ≤ 1-a := by grind
  calc
    R^n = (R^d)^m * R^j := by
      rw [powMul, ← powAdd, ← he, Nat.add_comm]
    _ ≤ (1-a)^m * R^j :=
      Rat.mul_le_mul_of_nonneg_right (powMono (Rat.pow_nonneg hR) hroot m) (Rat.pow_nonneg hR)
    _ ≤ (1-a)^m * (1-a*((j : Rat)/(d : Rat))) :=
      Rat.mul_le_mul_of_nonneg_left (hend j hj) (Rat.pow_nonneg hbase)
    _ ≤ miss a xs := lower_of_mass ha0 ha1 xs hx m hf0 hf1 hns

/-- Literal 16-bin specialization. The endpoint at j=16 also supplies the
root comparison; the 17 per-band endpoint tests are in the constants core. -/
theorem grid16_bound {a R : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hR : 0 ≤ R)
    (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (n : Nat)
    (hend : ∀ j : Nat, j < 17 → R^j ≤ 1-a*((j : Rat)/16))
    (hns : mass xs ≤ (n : Rat)/16) :
    R^n ≤ miss a xs := by
  have hr := hend 16 (by decide)
  have hone : (((16 : Nat) : Rat)/16) = 1 := by decide +kernel
  rw [hone,Rat.mul_one] at hr
  exact grid_bound ha0 ha1 hR xs hx 16 n (by decide) hr
    (fun j hj => hend j (Nat.lt_trans hj (by decide))) hns

end Erdos708.H6RationalProduct
#print axioms Erdos708.H6RationalProduct.compact
#print axioms Erdos708.H6RationalProduct.lower_of_mass
#print axioms Erdos708.H6RationalProduct.grid_bound
#print axioms Erdos708.H6RationalProduct.grid16_bound
