module

public import Init

@[expose] public section


/-! A reusable exact disjointness interface for H6 cutoff events.
No cardinality bound, no prime-specific assumptions, and no probability law. -/

namespace Erdos708.H6Antitone

def Matches {I K : Type} (eligible : Nat → I → Prop)
    (selected : I → Prop) (carrier : K → I → Prop) (cutoff : K → Nat)
    (C : K) : Prop :=
  ∀ i, carrier C i ↔ (selected i ∧ eligible (cutoff C) i)

theorem matches_membership_unique {I K : Type}
    (eligible : Nat → I → Prop) (selected : I → Prop)
    (carrier : K → I → Prop) (cutoff : K → Nat)
    (hmono : ∀ {l m : Nat}, l ≤ m → ∀ i, eligible l i → eligible m i)
    (hanti : ∀ {C D : K}, (∀ i, carrier C i → carrier D i) → cutoff D ≤ cutoff C)
    {C D : K} (hC : Matches eligible selected carrier cutoff C)
    (hD : Matches eligible selected carrier cutoff D) :
    ∀ i, carrier C i ↔ carrier D i := by
  have ordered (C' D' : K) (hC' : Matches eligible selected carrier cutoff C')
      (hD' : Matches eligible selected carrier cutoff D') (hCD : cutoff C' ≤ cutoff D') :
      ∀ i, carrier C' i ↔ carrier D' i := by
    have hinc : ∀ i, carrier C' i → carrier D' i := by
      intro i hi
      have hm := (hC' i).mp hi
      exact (hD' i).mpr ⟨hm.1, hmono hCD i hm.2⟩
    have heq : cutoff C' = cutoff D' := Nat.le_antisymm hCD (hanti hinc)
    intro i
    have hright := hC' i
    rw [heq] at hright
    exact hright.trans (hD' i).symm
  cases Nat.le_total (cutoff C) (cutoff D) with
  | inl h => exact ordered C D hC hD h
  | inr h =>
    intro i
    exact (ordered D C hD hC h i).symm

theorem matches_unique {I K : Type}
    (eligible : Nat → I → Prop) (selected : I → Prop)
    (carrier : K → I → Prop) (cutoff : K → Nat)
    (hmono : ∀ {l m : Nat}, l ≤ m → ∀ i, eligible l i → eligible m i)
    (hanti : ∀ {C D : K}, (∀ i, carrier C i → carrier D i) → cutoff D ≤ cutoff C)
    (hext : ∀ {C D : K}, (∀ i, carrier C i ↔ carrier D i) → C = D)
    {C D : K} (hC : Matches eligible selected carrier cutoff C)
    (hD : Matches eligible selected carrier cutoff D) : C = D :=
  hext (matches_membership_unique eligible selected carrier cutoff hmono hanti hC hD)

theorem two_pow_ge_succ (v : Nat) : v+1 ≤ 2^v := by
  induction v with
  | zero => exact Nat.le_refl 1
  | succ v ih =>
    have hpos : 1 ≤ 2^v := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le v)) ih
    have hsum : (v+1)+1 ≤ 2^v + 2^v := Nat.add_le_add ih hpos
    calc
      v.succ+1 = (v+1)+1 := rfl
      _ ≤ 2^v + 2^v := hsum
      _ = 2^(v+1) := by rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_one]

/-- A positive monotone denominator gives the required decreasing cutoff,
before any particular prime-factor or complement-product construction. -/
theorem cutoff_antitone_from_products {K : Type} (M : Nat) (P J : K → Nat)
    (hpos : ∀ C, 0 < P C * J C) {C D : K}
    (hP : P C ≤ P D) (hJ : J C ≤ J D) :
    M / (P D * J D) ≤ M / (P C * J C) :=
  Nat.div_le_div_left (Nat.mul_le_mul hP hJ) (hpos C)

/-- Index comparison for an increasing enumeration of a subset.
This is the complementary-prime argument stated without requiring a prime API. -/
theorem enum_subset_position (A B : Nat → Nat)
    (hA : ∀ {i j}, i ≤ j → A i ≤ A j)
    (hB : ∀ i, B i < B (i+1))
    (hsub : ∀ i, ∃ j, A j = B i) (i j : Nat) (heq : A j = B i) :
    i ≤ j := by
  induction i generalizing j with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    obtain ⟨u, hu⟩ := hsub i
    have hlt : A u < A j := by
      rw [hu, heq]
      exact hB i
    have huj : u < j := Nat.lt_of_not_ge (fun hh => Nat.not_le_of_lt hlt (hA hh))
    exact Nat.lt_of_le_of_lt (ih u hu) huj

theorem enum_subset_pointwise (A B : Nat → Nat)
    (hA : ∀ {i j}, i ≤ j → A i ≤ A j)
    (hB : ∀ i, B i < B (i+1))
    (hsub : ∀ i, ∃ j, A j = B i) (i : Nat) :
    A i ≤ B i := by
  obtain ⟨j, hj⟩ := hsub i
  exact hj ▸ hA (enum_subset_position A B @hA hB hsub i j hj)

def prefixProduct (A : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => prefixProduct A n * A n

theorem prefixProduct_le_pointwise (A B : Nat → Nat)
    (h : ∀ i, A i ≤ B i) (n : Nat) :
    prefixProduct A n ≤ prefixProduct B n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.mul_le_mul ih (h n)

theorem prefixProduct_le_length (A : Nat → Nat) (h : ∀ i, 1 ≤ A i)
    (j n : Nat) (hjn : j ≤ n) : prefixProduct A j ≤ prefixProduct A n := by
  induction n generalizing j with
  | zero =>
    cases Nat.eq_zero_of_le_zero hjn
    exact Nat.le_refl 1
  | succ n ih =>
    cases Nat.eq_or_lt_of_le hjn with
    | inl eq =>
      rw [eq]
      exact Nat.le_refl _
    | inr lt =>
      have hstep : prefixProduct A n ≤ prefixProduct A (n+1) := by
        have hprod := Nat.mul_le_mul_left (prefixProduct A n) (h n)
        rw [Nat.mul_one] at hprod
        exact hprod
      exact Nat.le_trans (ih j (Nat.le_of_lt_succ lt)) hstep

theorem complement_prefix_mono (A B : Nat → Nat)
    (hA : ∀ {i j}, i ≤ j → A i ≤ A j) (hB : ∀ i, B i < B (i+1))
    (hsub : ∀ i, ∃ j, A j = B i) (hOne : ∀ i, 1 ≤ B i)
    (j n : Nat) (hjn : j ≤ n) : prefixProduct A j ≤ prefixProduct B n :=
  Nat.le_trans (prefixProduct_le_pointwise A B
    (enum_subset_pointwise A B @hA hB hsub) j) (prefixProduct_le_length B hOne j n hjn)

theorem monotone_eligible_factors {I : Type} (factor : I → Nat)
    {a b : Nat} (hab : a ≤ b) (i : I) (ha : factor i ≤ a) : factor i ≤ b :=
  Nat.le_trans ha hab


/-- Arithmetic part of hot-source eligibility. P is the selected factor
product, J a lower bound on the complementary factors, Q the available
outside factor, and q the candidate level (selected or outside).
No premise asserts the decomposition from a real source automatically. -/
theorem eligible_of_factor_divides {P J q Q k M : Nat} (hden : 0 < P*J)
    (hq : q ≤ Q) (hdiv : (P*J)*Q ∣ k) (hk0 : 0 < k) (hkM : k ≤ M) :
    q ≤ M/(P*J) := by
  apply (Nat.le_div_iff_mul_le hden).mpr
  calc
    q*(P*J) ≤ Q*(P*J) := Nat.mul_le_mul_right _ hq
    _ = (P*J)*Q := Nat.mul_comm _ _
    _ ≤ k := Nat.le_of_dvd hk0 hdiv
    _ ≤ M := hkM
end Erdos708.H6Antitone

#print axioms Erdos708.H6Antitone.matches_membership_unique
#print axioms Erdos708.H6Antitone.matches_unique
#print axioms Erdos708.H6Antitone.two_pow_ge_succ
#print axioms Erdos708.H6Antitone.cutoff_antitone_from_products
#print axioms Erdos708.H6Antitone.complement_prefix_mono
#print axioms Erdos708.H6Antitone.eligible_of_factor_divides
