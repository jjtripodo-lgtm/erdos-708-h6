module

public import H6Finite.Primes
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section


namespace Erdos708.H6PrimorialMinimum
noncomputable def d (p : ℕ) : ℝ := 1 - 1/(p:ℝ)
noncomputable def r (p : ℕ) : ℝ := (p:ℝ)^2/((p:ℝ)-1)

theorem d_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ d p := by
  have hp : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  unfold d
  exact sub_nonneg.mpr ((div_le_iff₀ hpos).2 (by linarith))

theorem d_mono {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    d p ≤ d q := by
  have hp : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  have hcast : (p:ℝ) ≤ (q:ℝ) := by exact_mod_cast hpq
  unfold d
  simpa only [one_div] using sub_le_sub_left (inv_anti₀ hpos hcast) (1:ℝ)

theorem r_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ r p := by
  have hp : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  exact div_nonneg (sq_nonneg _) (by linarith)

theorem r_mono {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) : r p ≤ r q := by
  have hp : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hpq : (p:ℝ) ≤ (q:ℝ) := by exact_mod_cast hpq
  have hq := hp.trans hpq
  have hp' : (1:ℝ) ≤ (p:ℝ)-1 := by linarith
  have hq' : (1:ℝ) ≤ (q:ℝ)-1 := by linarith
  unfold r
  apply (div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) (by linarith : 0 < (q:ℝ)-1)).2
  have hm := mul_le_mul hp' hq' (by norm_num : 0 ≤ (1:ℝ)) (by linarith : 0 ≤ (p:ℝ)-1)
  have hc : 0 ≤ (p:ℝ)*(q:ℝ)-(p:ℝ)-(q:ℝ) := by nlinarith only [hm]
  have hf := mul_nonneg (sub_nonneg.mpr hpq) hc
  nlinarith only [hf]

theorem factor {p : ℕ} (hp : 2 ≤ p) : d p * r p = (p:ℝ) := by
  have hp : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hn : (p:ℝ) ≠ 0 := by linarith
  have hd : (p:ℝ)-1 ≠ 0 := by linarith
  unfold d r
  field_simp

def coordLE : List ℕ → List ℕ → Prop
  | [], [] => True
  | p::ps, q::qs => p ≤ q ∧ coordLE ps qs
  | _, _ => False

def product (f : ℕ → ℝ) (xs : List ℕ) : ℝ := (xs.map f).prod

theorem prod_nonneg (f : ℕ → ℝ) (xs : List ℕ)
    (hf : ∀ p ∈ xs, 0 ≤ f p) : 0 ≤ product f xs := by
  induction xs with
  | nil => simp [product]
  | cons p ps ih => exact mul_nonneg (hf p (by simp)) (ih (fun q hq => hf q (by simp [hq])))

theorem prod_coordLE (f : ℕ → ℝ) (xs ys : List ℕ)
    (hm : ∀ p q, 2 ≤ p → p ≤ q → f p ≤ f q) (h0 : ∀ p, 2 ≤ p → 0 ≤ f p)
    (hx : ∀ p ∈ xs, 2 ≤ p) (hc : coordLE xs ys) :
    product f xs ≤ product f ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons q qs => contradiction
  | cons p ps ih =>
    cases ys with
    | nil => contradiction
    | cons q qs =>
      rcases hc with ⟨hpq,hrest⟩
      have hp := hx p (by simp)
      have ht : ∀ t ∈ ps, 2 ≤ t := fun t ht => hx t (by simp [ht])
      exact mul_le_mul (hm p q hp hpq) (ih qs ht hrest)
        (prod_nonneg f ps (fun t h => h0 t (ht t h))) (h0 q (hp.trans hpq))

theorem diagonal (xs : List ℕ) (hh : ∀ p ∈ xs, 2 ≤ p) :
    product d xs * product r xs = product (fun p => (p:ℝ)) xs := by
  induction xs with
  | nil => simp [product]
  | cons p ps ih =>
    have h := factor (hh p (by simp))
    have htail := ih (fun q hq => hh q (by simp [hq]))
    simp only [product, List.map_cons, List.prod_cons] at *
    rw [← h, ← htail]
    ring

theorem zones (cs os : List ℕ) (hh : ∀ p ∈ os, 2 ≤ p) :
    product d (cs ++ os) * product r os = product d cs * product (fun p => (p:ℝ)) os := by
  have hz : product d (cs++os) = product d cs*product d os := by simp [product,List.prod_append]
  rw [hz,mul_assoc,diagonal os hh]

/-- No exchange iteration: compare the union density and the outside
ratio separately, then multiply. -/
theorem joint_minimum (cs os js hs us : List ℕ)
    (hu : us.Perm (cs++os)) (hjh : ∀ p ∈ js++hs, 2 ≤ p) (hos : ∀ p ∈ os, 2 ≤ p)
    (hcoord : coordLE (js++hs) us) (houtside : coordLE js os) :
    product (fun p => (p:ℝ)) js * product d hs ≤ product d cs * product (fun p => (p:ℝ)) os := by
  have hj : ∀ p ∈ js, 2 ≤ p := fun p hp => hjh p (by simp [hp])
  have hd := prod_coordLE d (js++hs) us (fun _ _ => d_mono) (fun _ => d_nonneg) hjh hcoord
  have hr := prod_coordLE r js os (fun _ _ => r_mono) (fun _ => r_nonneg) hj houtside
  have hn := (prod_nonneg d (js++hs) (fun p hp => d_nonneg (hjh p hp))).trans hd
  have h := mul_le_mul hd hr (prod_nonneg r js (fun p hp => r_nonneg (hj p hp))) hn
  have hup : product d us = product d (cs++os) := (hu.map d).prod_eq
  rw [hup,zones cs os hos] at h
  have hl : product d (js++hs) * product r js = product (fun p => (p:ℝ)) js * product d hs := by
    rw [mul_comm (product (fun p => (p:ℝ)) js) (product d hs), ←zones hs js hj]
    simp [product,List.prod_append,mul_comm]
  exact hl ▸ h
theorem coord_of_initial (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hc : ∀ q ∈ ys, q ∈ xs ∨ ∀ p ∈ xs, p ≤ q) : coordLE xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [coordLE]
  | cons p ps ih =>
    cases ys with
    | nil => simp at hlen
    | cons q qs =>
      have hpq : p ≤ q := by
        rcases hc q (by simp) with hm | hall
        · rcases List.mem_cons.mp hm with h | h
          · omega
          · exact (List.pairwise_cons.mp hx).1 q h |>.le
        · exact hall p (by simp)
      refine ⟨hpq, ih qs (by simpa using hlen) (List.pairwise_cons.mp hx).2
        (List.pairwise_cons.mp hy).2 ?_⟩
      intro y hym
      rcases hc y (by simp [hym]) with hm | hall
      · rcases List.mem_cons.mp hm with he | hm
        · have hqy := (List.pairwise_cons.mp hy).1 y hym
          omega
        · exact Or.inl hm
      · exact Or.inr (fun x hxm => hall x (by simp [hxm]))

theorem tiny_prime_iff (p : ℕ) : H6Finite.tinyPrime p = true ↔ Nat.Prime p := by
  simp only [H6Finite.tinyPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_lt']
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro m hm hm' hd
    have hsub : m - 2 < p - 2 := by omega
    have hv := h (m-2) hsub
    have he : m-2+2=m := by omega
    rw [he, Nat.mod_eq_zero_of_dvd hd] at hv
    omega
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro k hk
    apply Nat.pos_of_ne_zero
    intro he
    exact h (k+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero he)

theorem checked_primes_sorted : H6Finite.primes.Pairwise (· < ·) := by
  rw [H6Finite.primesChecked]
  exact List.pairwise_lt_range.filter _

theorem mem_checked_primes (p : ℕ) :
    p ∈ H6Finite.primes ↔ p < 1000 ∧ Nat.Prime p := by
  rw [H6Finite.primesChecked]
  simp [tiny_prime_iff]

theorem earliest_checked (ys : List ℕ) (hs : ys.Pairwise (· < ·))
    (hp : ∀ p ∈ ys, Nat.Prime p) (hlen : ys.length ≤ H6Finite.primes.length) :
    coordLE (H6Finite.primes.take ys.length) ys := by
  apply coord_of_initial _ _ (by simp [Nat.min_eq_left hlen]) checked_primes_sorted.take hs
  intro q hq
  by_cases hqsmall : q < 1000
  · have hqm := (mem_checked_primes q).2 ⟨hqsmall,hp q hq⟩
    rw [← List.take_append_drop ys.length H6Finite.primes, List.mem_append] at hqm
    rcases hqm with hqm | hqm
    · exact Or.inl hqm
    · have hsorted : (H6Finite.primes.take ys.length ++ H6Finite.primes.drop ys.length).Pairwise (· < ·) := by
        simpa using checked_primes_sorted
      exact Or.inr (fun p hm => ((List.pairwise_append.mp hsorted).2.2 p hm q hqm).le)
  · exact Or.inr (fun p hm => by
      have hp0 := (mem_checked_primes p).1 (List.mem_of_mem_take hm)
      omega)

def sortNat (xs : List ℕ) : List ℕ := xs.mergeSort (fun a b => decide (a ≤ b))

theorem sorted_nat_nodup (xs : List ℕ) (hx : xs.Nodup) :
    (sortNat xs).Pairwise (· < ·) := by
  have hle : (sortNat xs).Pairwise (· ≤ ·) := by
    unfold sortNat
    have h := List.pairwise_mergeSort
      (le:=fun a b : ℕ => decide (a ≤ b))
      (fun a b c h₁ h₂ => by simpa using (of_decide_eq_true h₁).trans (of_decide_eq_true h₂))
      (fun a b => by
        rcases le_total a b with h | h
        · simp [h]
        · simp [h])
      xs
    simpa using h
  have hn : (sortNat xs).Nodup := (List.mergeSort_perm _ _).symm.nodup hx
  exact (hle.and (List.nodup_iff_pairwise_ne.mp hn)).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem literal_joint_primorial_minimum (cs os : List ℕ)
    (hnd : (cs++os).Nodup) (hprime : ∀ p ∈ cs++os, Nat.Prime p)
    (hlen : os.length+cs.length ≤ H6Finite.primes.length) :
    product (fun p => (p:ℝ)) (H6Finite.primes.take os.length) *
      product d ((H6Finite.primes.drop os.length).take cs.length)
    ≤ product d cs * product (fun p => (p:ℝ)) os := by
  let u := sortNat (cs++os)
  let o := sortNat os
  have hu : u.Perm (cs++os) := List.mergeSort_perm _ _
  have ho : o.Perm os := List.mergeSort_perm _ _
  have hon : os.Nodup := (List.nodup_append.mp hnd).2.1
  have hU : ∀ p ∈ u, Nat.Prime p := fun p hp => hprime p (hu.mem_iff.mp hp)
  have hO : ∀ p ∈ o, Nat.Prime p := fun p hp => hprime p (by simp [ho.mem_iff.mp hp])
  have huLen : u.length = os.length+cs.length := by simpa [Nat.add_comm] using hu.length_eq
  have hiU := earliest_checked u (sorted_nat_nodup _ hnd) hU (by rwa [huLen])
  rw [huLen, List.take_add] at hiU
  have hiO := earliest_checked o (sorted_nat_nodup _ hon) hO
    ((ho.length_eq.trans_le (by omega)))
  rw [ho.length_eq] at hiO
  have hf : ∀ p ∈ H6Finite.primes.take os.length ++
      (H6Finite.primes.drop os.length).take cs.length, 2≤p := by
    rw [← List.take_add]
    exact fun p hp => ((mem_checked_primes p).1 (List.mem_of_mem_take hp)).2.two_le
  have hjoin : u.Perm (cs++o) := hu.trans (ho.symm.append_left _)
  have hres := joint_minimum cs o _ _ u hjoin hf
    (fun p hp => (hO p hp).two_le) hiU hiO
  have he : product (fun p => (p:ℝ)) o = product (fun p => (p:ℝ)) os :=
    (ho.map (fun p : ℕ => (p:ℝ))).prod_eq
  rwa [he] at hres

end Erdos708.H6PrimorialMinimum

#print axioms Erdos708.H6PrimorialMinimum.r_mono
#print axioms Erdos708.H6PrimorialMinimum.prod_coordLE
#print axioms Erdos708.H6PrimorialMinimum.zones
#print axioms Erdos708.H6PrimorialMinimum.joint_minimum

#print axioms Erdos708.H6PrimorialMinimum.tiny_prime_iff
#print axioms Erdos708.H6PrimorialMinimum.earliest_checked
#print axioms Erdos708.H6PrimorialMinimum.literal_joint_primorial_minimum
