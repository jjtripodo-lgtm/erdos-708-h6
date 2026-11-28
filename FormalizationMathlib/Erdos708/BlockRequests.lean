module

public import FormalizationMathlib.Erdos708.FullPrimePowerAtom
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section


/-!
# Actual requests from owner-preserving full-prime-power blocks

A request is a block position, not a factor value. Thus equal-valued requests
from different labels retain different identities. Every definition uses the
same full-prime-power metadata preserved by the polymorphic atom partition.
-/

namespace Erdos708.BlockRequests

open FullPrimePowerAtom

variable {O : Type} (blocks : O → List (List FullPrimePowerAtom))

abbrev Request := (o : O) × Fin (blocks o).length

def owner (r : Request blocks) : O := r.1

def atoms (r : Request blocks) : List FullPrimePowerAtom := (blocks r.1).get r.2

def factor (r : Request blocks) : Nat := ((atoms blocks r).map value).prod

def support (r : Request blocks) : Finset Nat := ((atoms blocks r).map base).toFinset

def originalSupport (o : O) : Finset Nat := (((blocks o).flatten).map base).toFinset

def prime (r : Request blocks) : Nat := ((atoms blocks r).map base).headD 0

def exponent (r : Request blocks) : Nat := ((atoms blocks r).map FullPrimePowerAtom.exponent).headD 0

/-- No request loses its owner's prime support. -/
theorem support_inherited (r : Request blocks) :
    support blocks r ⊆ originalSupport blocks (owner blocks r) := by
  intro p hp
  obtain ⟨a, ha, ap⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨a, ?_, ap⟩
  exact List.mem_flatten.mpr ⟨atoms blocks r, List.get_mem _ _, ha⟩

/-- Each block factor divides the product of all atoms of its original label. -/
theorem factor_divides_owner (r : Request blocks) :
    factor blocks r ∣ (((blocks (owner blocks r)).flatten).map value).prod := by
  rw [List.map_flatten, List.prod_flatten]
  apply List.dvd_prod
  apply List.mem_map.mpr
  refine ⟨(atoms blocks r).map value, ?_, rfl⟩
  exact List.mem_map.mpr ⟨atoms blocks r, List.get_mem _ _, rfl⟩

/-- Empty blocks have factor one; all nonempty full-atom blocks are positive. -/
theorem factor_positive (r : Request blocks) : 0 < factor blocks r := by
  apply List.prod_pos_iff_forall_pos_nat.mpr
  intro v hv
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
  exact Nat.lt_of_lt_of_le (by decide : 0 < 2) a.value_ge_two

/-- The support size never exceeds the number of full atoms. -/
theorem support_card_le (r : Request blocks) :
    (support blocks r).card ≤ (atoms blocks r).length := by
  simpa [support] using List.toFinset_card_le ((atoms blocks r).map base)

/-- Distinct full-atom bases within one owner give at most one request for
each owner/prime pair, including requests with equal numerical factors. -/
theorem unique_per_owner
    (bases_nodup : ∀ o, (((blocks o).flatten).map base).Nodup)
    (r s : Request blocks) (p : Nat)
    (hr : p ∈ support blocks r) (hs : p ∈ support blocks s)
    (same_owner : owner blocks r = owner blocks s) : r = s := by
  rcases r with ⟨o, i⟩
  rcases s with ⟨o', j⟩
  change o = o' at same_owner
  subst o'
  have hflat : (((blocks o).map (List.map base)).flatten).Nodup := by
    simpa only [List.map_flatten] using bases_nodup o
  have hpair : (blocks o).Pairwise (fun b c => (b.map base).Disjoint (c.map base)) :=
    List.pairwise_map.mp (List.nodup_flatten.mp hflat).2
  have hir : p ∈ ((blocks o).get i).map base := List.mem_toFinset.mp hr
  have hjs : p ∈ ((blocks o).get j).map base := List.mem_toFinset.mp hs
  rcases lt_trichotomy i j with before | same | after
  · exact False.elim (List.disjoint_left.mp (hpair.rel_get_of_lt before) hir hjs)
  · subst j
    rfl
  · exact False.elim (List.disjoint_left.mp (hpair.rel_get_of_lt after) hjs hir)

/-- A singleton block has exactly its atom's prime support and full power. -/
theorem singleton_metadata (r : Request blocks) (single : (atoms blocks r).length = 1) :
    0 < prime blocks r ∧
    factor blocks r = prime blocks r ^ exponent blocks r ∧
    support blocks r = {prime blocks r} := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp single
  simp only [factor, prime, exponent, support, ha, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Nat.mul_one, List.headD_cons]
  exact ⟨a.prime.pos, rfl, by simp⟩

/-- Original support contains only actual prime divisors of the full atom product. -/
theorem original_prime_divides (o : O) (p : Nat) (hp : p ∈ originalSupport blocks o) :
    Nat.Prime p ∧ p ∣ (((blocks o).flatten).map value).prod := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact ⟨a.prime, a.base_dvd_value.trans (List.dvd_prod (List.mem_map.mpr ⟨a, ha, rfl⟩))⟩

/-- Disjoint prime supports imply coprimality of the actual request factors. -/
theorem disjoint_support_coprime (r s : Request blocks)
    (disjoint : Disjoint (support blocks r) (support blocks s)) :
    Nat.Coprime (factor blocks r) (factor blocks s) := by
  apply Nat.coprime_list_prod_left_iff.mpr
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  apply Nat.coprime_list_prod_right_iff.mpr
  intro y hy
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  apply a.values_coprime b
  intro same
  apply Finset.disjoint_left.mp disjoint
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, same.symm⟩)

/-- Request cardinality is exactly the sum of all per-label block counts. -/
theorem request_card [Fintype O] :
    Fintype.card (Request blocks) = ∑ o, (blocks o).length := by
  simp [Request, Fintype.card_sigma]

/-- Taking products over the sigma request domain retains every original
factor with multiplicity, regardless of equal numerical request values. -/
theorem request_product [Fintype O] :
    (∏ r : Request blocks, factor blocks r) =
      ∏ o, (((blocks o).flatten).map value).prod := by
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro o _
  rw [← Fin.prod_ofFn]
  change (List.ofFn (fun i : Fin (blocks o).length =>
    (((blocks o).get i).map value).prod)).prod = _
  rw [show (List.ofFn (fun i : Fin (blocks o).length =>
    (((blocks o).get i).map value).prod)) =
      (blocks o).map (fun b => (b.map value).prod) by
        simpa only [List.ofFn_get, Function.comp_def] using
          (List.map_ofFn (f := (blocks o).get)
            (g := fun b : List FullPrimePowerAtom => (b.map value).prod)).symm]
  simp only [List.map_flatten, List.prod_flatten, List.map_map, Function.comp_def]

#print axioms request_product
#print axioms disjoint_support_coprime
#print axioms unique_per_owner
#print axioms singleton_metadata

end Erdos708.BlockRequests
