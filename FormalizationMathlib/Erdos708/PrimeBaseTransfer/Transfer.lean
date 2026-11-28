module

public import FormalizationMathlib.Erdos708.PrimeBaseTransfer.PhysicalUnion

@[expose] public section


/-!
# Prime-base transfer on actual signed integer sites

This file verifies the combinatorial bridge from an existing core cover.
It does not assume or prove Chen's hinge inequality, an LP bound, or an
LP rounding theorem. The existing core cover is an explicit input.

Each rough source retains its identity and its complete chosen prime-power
multiplicity. Matching may share sites only between coprime prime powers.
-/

namespace Erdos708.PrimeBaseTransfer

/-- Distinct positive source labels supply every chosen prime-power demand
in every translated interval of the original length. Equal-prime requests
use distinct physical sites; different-prime requests may share sites. -/
theorem rough_atom_cover
    {R : Type} [Fintype R]
    (label : R → Int) (distinct : Function.Injective label)
    (prime exponent : R → Nat) (start M : Int)
    (prime_is_prime : ∀ r, Nat.Prime (prime r))
    (label_pos : ∀ r, 0 < label r)
    (label_le : ∀ r, label r ≤ M)
    (divides : ∀ r, (prime r : Int) ^ exponent r ∣ label r) :
    ∃ U : Finset Int,
      (∀ t ∈ U, start ≤ t ∧ t < start + M) ∧
      U.card ≤ Fintype.card R ∧
      ((∏ r, prime r ^ exponent r : Nat) : Int) ∣ ∏ t ∈ U, t := by
  classical
  have per_prime : ∀ p : Nat,
      ∃ g : {r : R // prime r = p} → Int, Function.Injective g ∧
        ∀ r, start ≤ g r ∧ g r < start + M ∧ (p : Int) ^ exponent r.val ∣ g r := by
    intro p
    by_cases hp : 0 < p
    · apply SingletonMatching.full_power_matching
        (fun r : {r : R // prime r = p} => label r.val)
        (distinct.comp Subtype.val_injective) (p : Int) M start
        (by exact_mod_cast hp) (fun r => exponent r.val)
        (fun r => label_pos r.val) (fun r => label_le r.val)
      intro r
      simpa only [r.property] using divides r.val
    · have empty : IsEmpty {r : R // prime r = p} := ⟨by
        intro r
        have pos := (prime_is_prime r.val).pos
        exact hp (r.property ▸ pos)⟩
      letI := empty
      exact ⟨fun r => isEmptyElim r, fun r => isEmptyElim r, fun r => isEmptyElim r⟩
  choose g injective spec using per_prime
  let f (r : R) := g (prime r) ⟨r, rfl⟩
  have f_spec : ∀ r, start ≤ f r ∧ f r < start + M ∧
      (prime r : Int) ^ exponent r ∣ f r := by
    intro r
    exact spec (prime r) ⟨r, rfl⟩
  have g_congr : ∀ (p q : Nat) (h : p = q) (r : R) (hr : prime r = p),
      g p ⟨r, hr⟩ = g q ⟨r, hr.trans h⟩ := by
    intro p q h r hr
    cases h
    rfl
  have same_prime : ∀ r s, prime r = prime s → f r = f s → r = s := by
    intro r s hp hf
    have hs : f s = g (prime r) ⟨s, hp.symm⟩ := by
      exact g_congr (prime s) (prime r) hp.symm s rfl
    have hr : f r = g (prime r) ⟨r, rfl⟩ := rfl
    rw [hr, hs] at hf
    exact congrArg Subtype.val (injective (prime r) hf)
  refine ⟨Finset.univ.image f, ?_, Finset.card_image_le, ?_⟩
  · intro t ht
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(f_spec r).1, (f_spec r).2.1⟩
  · apply PlacedProduct.product_dvd_image (fun r => prime r ^ exponent r) f
    · intro r
      simpa only [Nat.cast_pow] using (f_spec r).2.2
    · intro r s ne equal
      apply Nat.coprime_pow_primes _ _ (prime_is_prime r) (prime_is_prime s)
      intro hp
      exact ne (same_prime r s hp equal)

/-- The required rough prime-power product is coprime to a small-prime-base
core target. This statement does not constrain valuations of physical sites. -/
theorem core_coprime_rough
    {R : Type} [Fintype R]
    (P L : Nat) (prime exponent : R → Nat)
    (core_small : ∀ p, Nat.Prime p → p ∣ P → p ≤ L)
    (prime_is_prime : ∀ r, Nat.Prime (prime r))
    (rough_large : ∀ r, L < prime r) :
    Nat.Coprime P (∏ r, prime r ^ exponent r) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro r _
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply (prime_is_prime r).coprime_iff_not_dvd.mpr
  intro hd
  have small := core_small (prime r) (prime_is_prime r) hd
  have large := rough_large r
  omega

/-- Main verified bridge. Given any actual small-prime core cover C, the
rough source labels can be restored at a cost of at most two sites per
source. All source exponents, the original interval length, and signed
phase are unrestricted. No disjointness assumption on C and the rough-atom
cover is imposed. -/
theorem prime_base_transfer
    {R : Type} [Fintype R]
    (P L H : Nat) (C : Finset Int)
    (prime exponent factor : R → Nat) (start M : Int)
    (core_bounds : ∀ t ∈ C, start ≤ t ∧ t < start + M)
    (core_cover : (P : Int) ∣ ∏ t ∈ C, t)
    (core_small : ∀ p, Nat.Prime p → p ∣ P → p ≤ L)
    (prime_is_prime : ∀ r, Nat.Prime (prime r))
    (exponent_pos : ∀ r, 0 < exponent r)
    (rough_large : ∀ r, L < prime r)
    (factor_pos : ∀ r, 0 < factor r)
    (source_distinct : Function.Injective (fun r => prime r ^ exponent r * factor r))
    (source_le : ∀ r, ((prime r ^ exponent r * factor r : Nat) : Int) ≤ M)
    (threshold : H ≤ L)
    (budget : C.card + 2 * Fintype.card R ≤ H) :
    ∃ B : Finset Int,
      (∀ t ∈ B, start ≤ t ∧ t < start + M) ∧
      B.card ≤ H ∧
      ((P * ∏ r, (prime r ^ exponent r * factor r) : Nat) : Int) ∣
        ∏ t ∈ B, t := by
  classical
  let label (r : R) : Int := (prime r ^ exponent r * factor r : Nat)
  have distinct : Function.Injective label := by
    intro r s hs
    apply source_distinct
    dsimp [label] at hs
    exact_mod_cast hs
  have positive : ∀ r, 0 < label r := by
    intro r
    have hp := Nat.mul_pos (pow_pos (prime_is_prime r).pos (exponent r)) (factor_pos r)
    dsimp [label]
    exact_mod_cast hp
  have atom_divides : ∀ r, (prime r : Int) ^ exponent r ∣ label r := by
    intro r
    dsimp [label]
    exact dvd_mul_right _ _
  obtain ⟨U, hu_bounds, hu_card, hu_cover⟩ := rough_atom_cover label distinct
    prime exponent start M prime_is_prime positive source_le atom_divides
  have capacity : ∀ r, (H : Int) * (factor r : Int) ≤ M := by
    intro r
    have hp : H ≤ prime r := threshold.trans (Nat.le_of_lt (rough_large r))
    have hpow : prime r ≤ prime r ^ exponent r := Nat.le_pow (exponent_pos r)
    have hmul := Nat.mul_le_mul_right (factor r) (hp.trans hpow)
    have hcast : (H : Int) * (factor r : Int) ≤
        ((prime r ^ exponent r * factor r : Nat) : Int) := by
      exact_mod_cast hmul
    exact hcast.trans (source_le r)
  have actual_budget : C.card + U.card + Fintype.card R ≤ H := by omega
  obtain ⟨B, hb_bounds, hb_card, hb_cover⟩ := physical_transfer P
    (∏ r, prime r ^ exponent r) C U factor start M H core_bounds hu_bounds
    core_cover hu_cover (core_coprime_rough P L prime exponent core_small
      prime_is_prime rough_large) factor_pos capacity actual_budget
  refine ⟨B, hb_bounds, hb_card, ?_⟩
  simpa only [Finset.prod_mul_distrib, Nat.mul_assoc] using hb_cover

#print axioms rough_atom_cover
#print axioms core_coprime_rough
#print axioms prime_base_transfer

end Erdos708.PrimeBaseTransfer
