module

public import H6CommonBandBernoulli
public import H6AntitoneCore
public import H6GlobalPayment

@[expose] public section


/-! Actual integration of H6's common finite draws, antitone cutoff
disjointness, and literal carrier probability products. -/

open scoped BigOperators

namespace Erdos708.H6CommonPayment

variable {I : Type} [Fintype I] [DecidableEq I]
variable {K : Type}


/-- All active carrier events at this site and band refer to the same
sample. Extensionality is only required for active labels at the site. -/
theorem band_carrier_probability_budget
    (S : Finset K) (C : K → Finset I) (cut : K → Nat) (eligible : Nat → Finset I)
    (hmono : ∀ {l m : Nat}, l ≤ m → eligible l ⊆ eligible m)
    (hanti : ∀ {c d : K}, c ∈ S → d ∈ S → C c ⊆ C d → cut d ≤ cut c)
    (hext : ∀ {c d : K}, c ∈ S → d ∈ S → C c = C d → c = d)
    {α b : ℝ} (ha : 0 ≤ α) (ha1 : α ≤ 1) (hb : 0 < b)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ c ∈ S, H6Bernoulli.probability (H6Bernoulli.bandProb α b w)
      (H6Bernoulli.carrierEvent (C c) (eligible (cut c)))) ≤ 1 := by
  classical
  change (∑ c ∈ S, H6GlobalPayment.probability Finset.univ (H6Bernoulli.law (H6Bernoulli.bandProb α b w))
    (H6Bernoulli.carrierEvent (C c) (eligible (cut c)))) ≤ 1
  refine H6GlobalPayment.disjoint_event_budget _ _ _ _
    (fun ω _ => H6Bernoulli.bandLaw_nonnegative ha ha1 hb w hw ω)
    (le_of_eq (H6Bernoulli.law_normalized _)) ?_
  intro ω hω c hc d hd hC hD
  let C' : {j // j ∈ S} → I → Prop := fun j i => i ∈ C j.1
  let cut' : {j // j ∈ S} → Nat := fun j => cut j.1
  let elig' : Nat → I → Prop := fun z i => i ∈ eligible z
  let selected : I → Prop := fun i => ω i = true
  have hm : ∀ {l m : Nat}, l ≤ m → ∀ i, elig' l i → elig' m i :=
    fun hlm i hi => hmono hlm hi
  have ht : ∀ {a d : {j // j ∈ S}}, (∀ i, C' a i → C' d i) → cut' d ≤ cut' a :=
    fun {a d} hs => hanti a.2 d.2 (fun {i} hi => hs i hi)
  have hmc : H6Antitone.Matches elig' selected C' cut' ⟨c,hc⟩ := hC
  have hmd : H6Antitone.Matches elig' selected C' cut' ⟨d,hd⟩ := hD
  apply hext hc hd
  ext i
  exact H6Antitone.matches_membership_unique elig' selected C' cut' @hm @ht hmc hmd i

/-- Probability budget without event terms: the inclusion factors and
all literal eligible outside miss factors are the exact aggregate. -/
theorem band_literal_product_budget
    (S : Finset K) (C : K → Finset I) (cut : K → Nat) (eligible : Nat → Finset I)
    (hmono : ∀ {l m : Nat}, l ≤ m → eligible l ⊆ eligible m)
    (hanti : ∀ {c d : K}, c ∈ S → d ∈ S → C c ⊆ C d → cut d ≤ cut c)
    (hext : ∀ {c d : K}, c ∈ S → d ∈ S → C c = C d → c = d)
    (hCE : ∀ c ∈ S, C c ⊆ eligible (cut c))
    {α b : ℝ} (ha : 0 ≤ α) (ha1 : α ≤ 1) (hb : 0 < b)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hCb : ∀ c ∈ S, ∀ i ∈ C c, b ≤ w i) :
    (∑ c ∈ S, α^(C c).card *
      ∏ i ∈ eligible (cut c) \ C c, (1-α * min (w i / b) 1)) ≤ 1 := by
  calc
    _ = ∑ c ∈ S, H6Bernoulli.probability (H6Bernoulli.bandProb α b w)
      (H6Bernoulli.carrierEvent (C c) (eligible (cut c))) := by
        apply Finset.sum_congr rfl
        intro c hc
        exact (H6Bernoulli.bandCarrierEvent_probability hb w (C c) (eligible (cut c))
          (hCE c hc) (hCb c hc)).symm
    _ ≤ _ := band_carrier_probability_budget S C cut eligible @hmono @hanti @hext ha ha1 hb w hw

/-- Literal H6 filter: only the supported primes whose full factors fit
the carrier's quotient cutoff are eligible. No other coordinate is forced. -/
def eligibleAt (fullFactor : I → Nat) (m : Nat) : Finset I :=
  Finset.univ.filter (fun i => fullFactor i ≤ m)

theorem band_actual_factor_budget
    (S : Finset K) (C : K → Finset I) (M : Nat)
    (P J : K → Nat) (fullFactor : I → Nat)
    (hpos : ∀ c ∈ S, 0 < P c * J c)
    (hP : ∀ {c d : K}, c ∈ S → d ∈ S → C c ⊆ C d → P c ≤ P d)
    (hJ : ∀ {c d : K}, c ∈ S → d ∈ S → C c ⊆ C d → J c ≤ J d)
    (hext : ∀ {c d : K}, c ∈ S → d ∈ S → C c = C d → c = d)
    (hCE : ∀ c ∈ S, ∀ i ∈ C c, fullFactor i ≤ M / (P c * J c))
    {α b : ℝ} (ha : 0 ≤ α) (ha1 : α ≤ 1) (hb : 0 < b)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hCb : ∀ c ∈ S, ∀ i ∈ C c, b ≤ w i) :
    (∑ c ∈ S, α^(C c).card *
      ∏ i ∈ eligibleAt fullFactor (M / (P c * J c)) \ C c,
        (1-α * min (w i / b) 1)) ≤ 1 := by
  refine band_literal_product_budget S C (fun c => M / (P c * J c))
    (eligibleAt fullFactor) ?_ ?_ @hext ?_ ha ha1 hb w hw hCb
  · intro l m h i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      (Finset.mem_filter.mp hi).2.trans h⟩
  · intro c d hc hd h
    exact Nat.div_le_div_left (Nat.mul_le_mul (hP hc hd h) (hJ hc hd h)) (hpos c hc)
  · intro c hc i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,hCE c hc i hi⟩

end Erdos708.H6CommonPayment

#print axioms Erdos708.H6CommonPayment.band_carrier_probability_budget
#print axioms Erdos708.H6CommonPayment.band_literal_product_budget
#print axioms Erdos708.H6CommonPayment.band_actual_factor_budget
