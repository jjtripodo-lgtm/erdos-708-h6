module

public import H6SignedAnnulus
public import H6ComplementMinimum
public import PrefixMoment
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section


open Finset
open scoped BigOperators

namespace Erdos708.H6HotPrefix
open Erdos708.H6SignedAnnulus Erdos708.H6RationalAnalytic

noncomputable section

private theorem prefix_count_floor (M d : ℕ) (hd : 0 < d) :
    countMultiples 0 M d = ((M/d : ℕ):ℝ) := by
  have hdz : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have ht := Int.Ioc_filter_dvd_card 0 (M:ℤ) hdz
  have he (x : ℤ) : ⌊(x : ℚ)/((d : ℤ) : ℚ)⌋ = x/(d : ℤ) := by
    simpa only [Int.cast_natCast] using Rat.floor_intCast_div_natCast x d
  rw [he (M : ℤ), he 0, Int.zero_ediv, sub_zero] at ht
  have hm : (M : ℤ)/(d : ℤ) = (M/d : ℕ) := by exact_mod_cast (rfl : M/d = M/d)
  rw [hm, max_eq_left (by positivity : (0:ℤ) ≤ ((M/d:ℕ):ℤ))] at ht
  unfold countMultiples siteWindow
  simp only [zero_add]
  exact_mod_cast ht

private theorem prefix_count_one_sided (M d : ℕ) (hd : 0 < d) :
    (M:ℝ)/(d:ℝ)-1 ≤ countMultiples 0 M d ∧
      countMultiples 0 M d ≤ (M:ℝ)/(d:ℝ) := by
  constructor
  · have h := (abs_lt.mp (signed_count_error 0 M d hd)).1
    linarith only [h]
  · rw [prefix_count_floor M d hd]
    apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<(d:ℝ))).2
    exact_mod_cast Nat.div_mul_le_self M d

private theorem density_cons_split (M d p : ℕ) (ps : List ℕ) :
    (M : ℝ)/(d : ℝ)*density (p::ps) =
      (M : ℝ)/(d : ℝ)*density ps - (M : ℝ)/((d*p : ℕ) : ℝ)*density ps := by
  simp only [density, Nat.cast_mul, div_mul_eq_div_div, one_div]
  rw [div_eq_mul_inv ((M:ℝ)/(d:ℝ))]
  ring

/-- In a positive prefix, empty exclusion has upper error zero; a
nonempty size-h exclusion has upper error only 2^(h-1). This is NOT
asserted for signed, shifted target intervals. -/
theorem prefix_exclusion_sharp (M d : ℕ) (hd : 0 < d) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 0 < p) :
    let E := (2 : ℝ)^(ps.length-1)
    (M:ℝ)/(d:ℝ)*density ps-E ≤ excludeCount 0 M d ps ∧
      excludeCount 0 M d ps ≤ (M:ℝ)/(d:ℝ)*density ps + if ps.isEmpty then 0 else E := by
  induction ps generalizing d with
  | nil =>
    simpa [excludeCount,density] using prefix_count_one_sided M d hd
  | cons p ps ih =>
    have hp' : 0 < p := hp p (by simp)
    have htail : ∀ q ∈ ps, 0 < q := fun q hq => hp q (by simp [hq])
    have ha := ih d hd htail
    have hb := ih (d*p) (Nat.mul_pos hd hp') htail
    dsimp at ha hb ⊢
    rw [excludeCount,density_cons_split]
    cases ps with
    | nil =>
      norm_num at ha hb ⊢
      constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
    | cons q qs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        Nat.add_sub_cancel, pow_succ] at ha hb ⊢
      constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem prefix_anchor_count_upper (M d : ℕ) (hd : 0 < d) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 0 < p) (hpair : ps.Pairwise Nat.Coprime)
    (hc : ∀ p ∈ ps, d.Coprime p) :
    ((anchoredBank 0 M 1 d ps).card : ℝ) ≤
      (M:ℝ)/(d:ℝ)*density ps + (2:ℝ)^(ps.length-1) := by
  rw [anchoredBank_count 0 M 1 d ps hpair hc, one_mul]
  refine (prefix_exclusion_sharp M d hd ps hp).2.trans ?_
  split <;> simp [pow_nonneg]

/-- Product cutoff and the proven prefix sign asymmetry are combined
before summing errors. D is the actual joint primorial-density lower
bound; no independence or translated prefix-minimality is used. -/
theorem prefix_anchor_corrected (M d B : ℕ) (hd : 0 < d) (hB : 0 < B)
    (ps : List ℕ) (hp : ∀ p ∈ ps, 0 < p) (hpair : ps.Pairwise Nat.Coprime)
    (hc : ∀ p ∈ ps, d.Coprime p) (hfit : d*B ≤ M)
    (D : ℝ) (hD : 0 < D) (hprim : D ≤ density ps*(B:ℝ)) :
    ((anchoredBank 0 M 1 d ps).card : ℝ) ≤
       (M:ℝ)/(d:ℝ)*density ps*(1+(2:ℝ)^(ps.length-1)/D) := by
  have hd' : (0:ℝ)<(d:ℝ) := by exact_mod_cast hd
  have hfit' : (d:ℝ)*(B:ℝ) ≤ (M:ℝ) := by exact_mod_cast hfit
  have hf : (B:ℝ) ≤ (M:ℝ)/(d:ℝ) := by
    apply (le_div_iff₀ hd').2
    simpa only [mul_comm] using hfit'
  have hB' : (0:ℝ)<(B:ℝ) := by exact_mod_cast hB
  have hρ : 0 ≤ density ps := by
    apply le_of_lt
    apply pos_of_mul_pos_left _ hB'.le
    exact hD.trans_le hprim
  have hD' : D ≤ (M:ℝ)/(d:ℝ)*density ps := by
    simpa only [mul_comm] using hprim.trans (mul_le_mul_of_nonneg_left hf hρ)
  have hE : 0 ≤ (2:ℝ)^(ps.length-1) := by positivity
  have hcorr : (2:ℝ)^(ps.length-1) ≤ ((M:ℝ)/(d:ℝ)*density ps) * ((2:ℝ)^(ps.length-1)/D) := by
    -- The intervening division is on the right product; move it outside first.
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hD).2 (by
      have ht := mul_le_mul_of_nonneg_right hD' hE
      simpa only [mul_comm] using ht)
  calc
    _ ≤ (M:ℝ)/(d:ℝ)*density ps +(2:ℝ)^(ps.length-1) :=
      prefix_anchor_count_upper M d hd ps hp hpair hc
    _ ≤ _ := by rw [mul_add,mul_one]; exact add_le_add (le_refl _) hcorr

end
end Erdos708.H6HotPrefix

#print axioms Erdos708.H6HotPrefix.prefix_exclusion_sharp
#print axioms Erdos708.H6HotPrefix.prefix_anchor_corrected

namespace Erdos708.H6HotPrefix
open Erdos708.H6SignedAnnulus Erdos708.H6RationalAnalytic

noncomputable section

/-- One actual layer per distinct chosen base, with the literal product
of the selected prime powers and coefficient of the corresponding monomial. -/
structure ChoiceTerm where
  support : List ℕ
  modulus : ℕ
  coeff : ℝ

def termOne : ChoiceTerm := ⟨[],1,1⟩
def termAdd (p j : ℕ) (w : ℝ) (t : ChoiceTerm) : ChoiceTerm :=
  ⟨p::t.support,p^(j+1)*t.modulus,w*t.coeff⟩

def terms (ps : List ℕ) (depth : ℕ) (w : ℕ → ℕ → ℝ) : ℕ → List ChoiceTerm
  | 0 => [termOne]
  | r+1 =>
    match ps with
    | [] => []
    | p::qs => terms qs depth w (r+1) ++
        (range depth).toList.flatMap (fun j => (terms qs depth w r).map (termAdd p j (w p j)))

theorem term_properties (ps : List ℕ) (depth : ℕ) (w : ℕ → ℕ → ℝ)
    (r : ℕ) (hp : ∀ p∈ps, 0<p) (hw : ∀ p∈ps, ∀ j∈range depth, 0≤w p j)
    (hnd : ps.Nodup) (t : ChoiceTerm) (ht : t∈terms ps depth w r) :
    t.support.Nodup ∧ t.support.length=r ∧
    (∀ p∈t.support, p∈ps ∧ p ∣ t.modulus) ∧
    0<t.modulus ∧ 0≤t.coeff ∧
    (∀ c : ℕ, (∀ p∈t.support, c.Coprime p) → c.Coprime t.modulus) := by
  induction ps generalizing r t with
  | nil =>
    cases r with
    | zero =>
      have h : t=termOne := by simpa [terms] using ht
      subst t
      simp [termOne]
    | succ r => simp [terms] at ht
  | cons p ps ih =>
    cases r with
    | zero =>
      have h : t=termOne := by simpa [terms] using ht
      subst t
      simp [termOne]
    | succ r =>
      have hp' : 0<p := hp p (by simp)
      have hpS : ∀ p∈ps, 0<p := fun q hq => hp q (by simp [hq])
      have hwS : ∀ p∈ps, ∀ j∈range depth, 0≤w p j :=
        fun q hq => hw q (by simp [hq])
      have hnS := List.nodup_cons.mp hnd
      rcases List.mem_append.mp ht with h | h
      · obtain ⟨nd,len,mem,hmod,hcoef,hc⟩ := ih (r+1) hpS hwS hnS.2 t h
        refine ⟨nd,len,?_,hmod,hcoef,?_⟩
        · intro q hq
          have hy := mem q hq
          exact ⟨by simp [hy.1],hy.2⟩
        · exact hc
      · obtain ⟨j,hj,h'⟩ := List.mem_flatMap.mp h
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h'
        obtain ⟨nd,len,mem,hmod,hcoef,hc⟩ := ih r hpS hwS hnS.2 u hu
        have hj' := Finset.mem_toList.mp hj
        refine ⟨List.nodup_cons.mpr ⟨fun hh => hnS.1 (mem p hh).1,nd⟩,
          by simp [termAdd,len], ?_,mul_pos (pow_pos hp' _) hmod,
          mul_nonneg (hw p (by simp) j hj') hcoef,?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with h | h
          · subst q
            exact ⟨by simp, dvd_trans (dvd_pow_self p (Nat.succ_ne_zero _)) (dvd_mul_right _ _)⟩
          · have hy := mem q h
            exact ⟨by simp [hy.1],dvd_trans hy.2 (dvd_mul_left _ _)⟩
        · intro c h
          exact ((h p (by simp [termAdd])).pow_right _).mul_right
            (hc c (fun q hq => h q (by simp [termAdd,hq])))

def monoEval (K : ℕ → ℝ) (t : ChoiceTerm) : ℝ := t.coeff*K t.modulus

private theorem sum_flatMap_eval {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.map_append,List.sum_append,ih]

theorem expand_grouped_eval (ps : List ℕ) (depth : ℕ) (w : ℕ→ℕ→ℝ) (r : ℕ)
    (hp : ∀ p∈ps, 0<p) (hw : ∀ p∈ps, ∀ j∈range depth, 0≤w p j)
    (hnd : ps.Nodup) (hpair : ps.Pairwise Nat.Coprime)
    (K : ℕ→ℝ) (K1 : K 1=1)
    (Km : ∀ q d, 0<q → 0<d → q.Coprime d → K (q*d)=K q*K d) :
    ((terms ps depth w r).map (monoEval K)).sum =
      elemSym (ps.map (fun p => ∑ j∈range depth, w p j*K (p^(j+1)))) r := by
  induction ps generalizing r with
  | nil => cases r <;> simp [terms,monoEval,termOne,K1,elemSym]
  | cons p ps ih =>
    cases r with
    | zero => simp [terms,monoEval,termOne,K1,elemSym]
    | succ r =>
      have hp' : 0<p := hp p (by simp)
      have hpS : ∀ p∈ps, 0<p := fun q hq => hp q (by simp [hq])
      have hwS : ∀ p∈ps, ∀ j∈range depth, 0≤w p j :=
        fun q hq => hw q (by simp [hq])
      have hnS := (List.nodup_cons.mp hnd).2
      have hpairS := List.pairwise_cons.mp hpair
      simp only [terms,List.map_append,List.sum_append,List.map_cons,elemSym]
      rw [ih (r+1) hpS hwS hnS hpairS.2,sum_flatMap_eval,Finset.sum_map_toList,sum_mul]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [← ih r hpS hwS hnS hpairS.2]
      simp only [List.map_map]
      have eq : (terms ps depth w r).map (fun z => monoEval K (termAdd p j (w p j) z)) =
          (terms ps depth w r).map (fun z => (w p j*K (p^(j+1)))*monoEval K z) := by
        apply List.map_congr_left
        intro t ht
        obtain ⟨_,_,hm,hd,_,hc⟩ := term_properties ps depth w r hpS hwS hnS t ht
        have hc' := (hc p (fun q hq => hpairS.1 q (hm q hq).1)).pow_left (j+1)
        simp only [monoEval,termAdd,Km _ _ (pow_pos hp' _) hd hc']
        ring
      change ((terms ps depth w r).map (fun z => monoEval K (termAdd p j (w p j) z))).sum = _
      rw [eq,List.sum_map_mul_left]

end
end Erdos708.H6HotPrefix

namespace Erdos708.H6HotPrefix
open Erdos708.H6SignedAnnulus Erdos708.H6RationalAnalytic Erdos708.H6ComplementMinimum

noncomputable section

/-- The r paid bases consume their true prime-power modulus; the other
m-r bases are outside the charged support and therefore pay a coprime
complement product on this very same cofactor. -/
theorem hot_term_cutoff (C : Finset ℕ) (ps : List ℕ) (depth : ℕ) (w : ℕ→ℕ→ℝ)
    (r m n M : ℕ) (hn : 0<n) (hnM : n≤M)
    (hp : ∀ p∈ps, p.Prime ∧ p∉C)
    (hw : ∀ p∈ps, ∀ j∈range depth, 0≤w p j) (hnd : ps.Nodup)
    (hot : m ≤ (ps.toFinset.filter (fun p => p∣n)).card)
    (t : ChoiceTerm) (ht : t∈terms ps depth w r) (hdn : t.modulus ∣ n) :
    t.modulus * complement C (m-r) ≤ M := by
  obtain ⟨hSnd,hSlen,hSmem,_,_,hSC⟩ :=
    term_properties ps depth w r (fun p hp' => (hp p hp').1.pos) hw hnd t ht
  let A := ps.toFinset.filter (fun p => p∣n)
  let S := t.support.toFinset
  let R := A\S
  have hSA : S ⊆ A := by
    intro p hpS
    obtain ⟨hm,hd⟩ := hSmem p (List.mem_toFinset.mp hpS)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr hm,dvd_trans hd hdn⟩
  have hS : S.card = r := (List.toFinset_card_of_nodup hSnd).trans hSlen
  have hcard : m-r ≤ R.card := by
    have hcount := Finset.card_sdiff_add_card_eq_card hSA
    change R.card+S.card=A.card at hcount
    change m ≤ A.card at hot
    omega
  have hR (p : ℕ) (hpR : p∈R) : (p.Prime ∧ p∉C) ∧ p∣n := by
    have hx := mem_filter.mp (mem_sdiff.mp hpR).1
    exact ⟨hp p (List.mem_toFinset.mp hx.1),hx.2⟩
  have hRp : R ⊆ n.primeFactors := by
    intro p hpR
    exact Nat.mem_primeFactors.mpr ⟨(hR p hpR).1.1,(hR p hpR).2,hn.ne'⟩
  have hRdvd : (∏ p ∈ R,p)∣n :=
    dvd_trans (Finset.prod_dvd_prod_of_subset R n.primeFactors id hRp) (Nat.prod_primeFactors_dvd n)
  have hcop : t.modulus.Coprime (∏ p ∈ R,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hpR
    apply Nat.Coprime.symm
    apply hSC
    intro q hq
    have hne : p≠q := fun h => (mem_sdiff.mp hpR).2 (h ▸ List.mem_toFinset.mpr hq)
    exact (Nat.coprime_primes (hR p hpR).1.1 (hp q (hSmem q hq).1).1).2 hne
  have hcomp := complement_le_larger_product C R (m-r) hcard (fun p hpR => (hR p hpR).1)
  exact (Nat.mul_le_mul_left _ hcomp).trans
    ((Nat.le_of_dvd hn (hcop.mul_dvd_of_dvd_of_dvd hdn hRdvd)).trans hnM)

end
end Erdos708.H6HotPrefix

#print axioms Erdos708.H6HotPrefix.expand_grouped_eval
#print axioms Erdos708.H6HotPrefix.hot_term_cutoff

namespace Erdos708.H6HotPrefix
open Erdos708.H6SignedAnnulus Erdos708.H6RationalAnalytic Erdos708.H6ComplementMinimum

noncomputable section

def hit (n d : ℕ) : ℝ := if d ∣ n then 1 else 0

private theorem hit_mul (n q d : ℕ) (hq : q.Coprime d) :
    hit n (q*d) = hit n q * hit n d := by
  have hqd : q*d ∣ n ↔ q∣n ∧ d∣n :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right q d) h,dvd_trans (dvd_mul_left d q) h⟩,
      fun h => hq.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  unfold hit
  by_cases ha : q∣n <;> by_cases hb : d∣n <;> simp [hqd,ha,hb]

private theorem term_hits (ps : List ℕ) (depth : ℕ) (w : ℕ→ℕ→ℝ) (r n : ℕ)
    (hp : ∀ p∈ps, 0<p) (hw : ∀ p∈ps, ∀ j∈range depth, 0≤w p j)
    (hnd : ps.Nodup) (hpair : ps.Pairwise Nat.Coprime) :
    ((terms ps depth w r).map (monoEval (hit n))).sum =
      elemSym (groupedHits ps depth w n) r := by
  rw [expand_grouped_eval ps depth w r hp hw hnd hpair (hit n) (by simp [hit])
    (fun q d _ _ hc => hit_mul n q d hc)]
  simp only [groupedHits]
  congr 1
  apply List.map_congr_left
  intro p _
  apply sum_congr rfl
  intro j _
  simp [hit,mul_ite]

private theorem term_mass (ps : List ℕ) (depth : ℕ) (w : ℕ→ℕ→ℝ) (r : ℕ)
    (hp : ∀ p∈ps, 0<p) (hw : ∀ p∈ps, ∀ j∈range depth, 0≤w p j)
    (hnd : ps.Nodup) (hpair : ps.Pairwise Nat.Coprime) :
    ((terms ps depth w r).map (monoEval (fun d => (d:ℝ)⁻¹))).sum =
      elemSym (groupedMasses ps depth w) r := by
  rw [expand_grouped_eval ps depth w r hp hw hnd hpair (fun d => (d:ℝ)⁻¹)
    (by norm_num) (fun _ _ _ _ _ => by simp [Nat.cast_mul,mul_inv_rev,mul_comm])]
  simp only [groupedMasses,div_eq_mul_inv,Nat.cast_pow]

private theorem interchange {A B : Type} (s : Finset A) (l : List B) (f : A→B→ℝ) :
    (∑ x∈s, (l.map (f x)).sum) = (l.map (fun t => ∑ x∈s, f x t)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [List.sum_cons,sum_add_distrib,ih]

private theorem below_corrected_bank (C : Finset ℕ) (S : Finset ℤ) (ps : List ℕ)
    (depth : ℕ) (w : ℕ→ℕ→ℝ) (r m N : ℕ)
    (hpC : ∀ c∈C, c.Prime) (hp : ∀ p∈ps, p.Prime ∧ p∉C)
    (hw : ∀ p∈ps, ∀ j∈range depth, 0≤w p j) (hnd : ps.Nodup)
    (hS : S⊆siteWindow 0 N)
    (hC : ∀ x∈S, ∀ c∈C, ¬ c ∣ x.natAbs)
    (hh : ∀ x∈S, m≤(ps.toFinset.filter (fun p => p∣x.natAbs)).card)
    (t : ChoiceTerm) (ht : t∈terms ps depth w r)
    (D : ℝ) (hD : 0<D) (hprim : D ≤ density C.toList*(complement C (m-r):ℝ)) :
    (∑ x∈S, monoEval (hit x.natAbs) t) ≤
      ((N:ℝ)*density C.toList*(1+(2:ℝ)^(C.toList.length-1)/D)) *
        monoEval (fun d => (d:ℝ)⁻¹) t := by
  obtain ⟨_,_,hmem,hd,hcoef,hcol⟩ :=
    term_properties ps depth w r (fun p h => (hp p h).1.pos) hw hnd t ht
  let B := complement C (m-r)
  have hB : 0 < B := complement_pos C (m-r)
  have hρ : 0≤density C.toList := by
    have hB' : (0:ℝ)<(B:ℝ) := by exact_mod_cast hB
    exact (pos_of_mul_pos_left (hD.trans_le hprim) hB'.le).le
  have hF : 0 ≤ (N:ℝ)*density C.toList*(1+(2:ℝ)^(C.toList.length-1)/D) := by positivity
  have hd' : (0:ℝ)<(t.modulus:ℝ) := by exact_mod_cast hd
  simp only [monoEval,hit,mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul]
  by_cases hne : (S.filter (fun x => t.modulus∣ x.natAbs)).Nonempty
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨hxS,hxd⟩ := mem_filter.mp hx
    have hxW : 0<x ∧ x≤(N:ℤ) := by
      simpa [siteWindow] using hS hxS
    have hcast : (x.natAbs:ℤ)=x := Int.natAbs_of_nonneg hxW.1.le
    have hxn : 0<x.natAbs := by exact_mod_cast (show (0:ℤ)<(x.natAbs:ℤ) by rw [hcast]; exact hxW.1)
    have hxn' : x.natAbs≤N := by exact_mod_cast (show (x.natAbs:ℤ)≤(N:ℤ) by rw [hcast]; exact hxW.2)
    have hfit := hot_term_cutoff C ps depth w r m x.natAbs N hxn hxn' hp hw hnd (hh x hxS) t ht hxd
    have hcp : ∀ c∈C.toList, 0<c := fun c h => (hpC c (mem_toList.mp h)).pos
    have hcpR : C.toList.Pairwise Nat.Coprime := by
      refine List.Pairwise.imp_of_mem ?_ C.nodup_toList
      intro p q hp' hq' hne'
      exact (Nat.coprime_primes (hpC p (mem_toList.mp hp')) (hpC q (mem_toList.mp hq'))).2 hne'
    have hcross : ∀ c∈C.toList, t.modulus.Coprime c := by
      intro c hc
      apply Nat.Coprime.symm
      apply hcol
      intro p hpt
      have hs := hp p (hmem p hpt).1
      have hne' : c≠p := fun he => hs.2 (he ▸ mem_toList.mp hc)
      exact (Nat.coprime_primes (hpC c (mem_toList.mp hc)) hs.1).2 hne'
    have hsub : (S.filter (fun x => t.modulus ∣ x.natAbs)) ⊆ anchoredBank 0 N 1 t.modulus C.toList := by
      intro y hy
      obtain ⟨hyS,hyd⟩ := mem_filter.mp hy
      simp only [anchoredBank,mem_filter,Int.natCast_one,Int.one_dvd,Int.ediv_one,true_and]
      exact ⟨hS hyS,hyd,fun p hp' => hC y hyS p (mem_toList.mp hp')⟩
    have hcount : ((S.filter (fun x => t.modulus∣x.natAbs)).card : ℝ) ≤
        ((anchoredBank 0 N 1 t.modulus C.toList).card:ℝ) := by exact_mod_cast card_le_card hsub
    have hcorr := prefix_anchor_corrected N t.modulus B hd hB C.toList hcp hcpR hcross hfit D hD hprim
    calc
      _ ≤ ((N:ℝ)/(t.modulus:ℝ)*density C.toList*(1+(2:ℝ)^(C.toList.length-1)/D))*t.coeff :=
        mul_le_mul_of_nonneg_right (hcount.trans hcorr) hcoef
      _ = _ := by rw [div_eq_mul_inv]; ring
  · have h0 : S.filter (fun x => t.modulus∣x.natAbs) = ∅ := not_nonempty_iff_eq_empty.mp hne
    rw [h0,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg hF (mul_nonneg hcoef (inv_nonneg.mpr hd'.le))

/-- The physical hot-prefix degree-r bound, with m outside bases needed
at every admitted cofactor. This bound is uniform in valuations and
arbitrary finite support. The density/primorial lower bound D is supplied
by the checked least-complement comparison. -/
theorem hot_groupedMoment_le (C : Finset ℕ) (S : Finset ℤ) (ps : List ℕ)
    (depth : ℕ) (w : ℕ→ℕ→ℝ) (r m N : ℕ)
    (hpC : ∀ c∈C, c.Prime) (hp : ∀ p∈ps, p.Prime ∧ p∉C)
    (hw : ∀ p∈ps, ∀ j∈range depth, 0≤w p j) (hnd : ps.Nodup)
    (hS : S⊆siteWindow 0 N)
    (hC : ∀ x∈S, ∀ c∈C, ¬ c ∣ x.natAbs)
    (hh : ∀ x∈S, m≤(ps.toFinset.filter (fun p => p∣x.natAbs)).card)
    (D H : ℝ) (hD : 0<D) (hprim : D ≤ density C.toList*(complement C (m-r):ℝ))
    (hH : (groupedMasses ps depth w).sum ≤ H) :
    (∑ x∈S, elemSym (groupedHits ps depth w x.natAbs) r) ≤
      ((N:ℝ)*density C.toList*(1+(2:ℝ)^(C.toList.length-1)/D))*H^r/(r.factorial:ℝ) := by
  have hp' : ∀ p∈ps, 0<p := fun p h => (hp p h).1.pos
  have hpc : ps.Pairwise Nat.Coprime := by
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro p q hp' hq' hne
    exact (Nat.coprime_primes (hp p hp').1 (hp q hq').1).2 hne
  let F := (N:ℝ)*density C.toList*(1+(2:ℝ)^(C.toList.length-1)/D)
  have hρ : 0≤density C.toList := by
    have hB : (0:ℝ)<(complement C (m-r):ℝ) := by exact_mod_cast complement_pos C (m-r)
    exact (pos_of_mul_pos_left (hD.trans_le hprim) hB.le).le
  have hF : 0≤F := by dsimp [F]; positivity
  have hns : ∀ x∈groupedMasses ps depth w, 0≤x := by
    intro x hx
    obtain ⟨p,hh,hx⟩ := List.mem_map.mp hx
    rw [← hx]
    exact sum_nonneg (fun j hj => div_nonneg (hw p hh j hj) (by positivity))
  have hs : 0≤(groupedMasses ps depth w).sum := List.sum_nonneg hns
  have hr : (0:ℝ)<(r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  calc
    _ = ∑ x∈S, ((terms ps depth w r).map (monoEval (hit x.natAbs))).sum := by
      apply sum_congr rfl
      intro x _
      exact (term_hits ps depth w r x.natAbs hp' hw hnd hpc).symm
    _ = ((terms ps depth w r).map (fun t => ∑ x∈S, monoEval (hit x.natAbs) t)).sum :=
      interchange S _ _
    _ ≤ ((terms ps depth w r).map (fun t => F*monoEval (fun d => (d:ℝ)⁻¹) t)).sum := by
      exact List.sum_le_sum (fun t ht => below_corrected_bank C S ps depth w r m N hpC hp hw hnd
        hS hC hh t ht D hD hprim)
    _ = F*elemSym (groupedMasses ps depth w) r := by
      rw [List.sum_map_mul_left,term_mass ps depth w r hp' hw hnd hpc]
    _ ≤ F*(H^r/(r.factorial:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hF
      apply (le_div_iff₀ hr).2
      rw [mul_comm]
      exact (factorial_mul_elemSym_le_sum_pow _ hns r).trans (pow_le_pow_left₀ hs hH r)
    _ = _ := by rw [mul_div_assoc]

end
end Erdos708.H6HotPrefix

#print axioms Erdos708.H6HotPrefix.hot_groupedMoment_le

namespace Erdos708.H6HotPrefix
open Erdos708.H6SignedAnnulus Erdos708.H6RationalAnalytic Erdos708.H6ComplementMinimum

noncomputable section

private theorem list_sum_eq_toFinset {A : Type} [DecidableEq A] (l : List A)
    (hl : l.Nodup) (f : A→ℝ) : (l.map f).sum = ∑ x∈l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,
      sum_insert (show b∉l.toFinset by simpa using hb),ih hl]

private theorem groupedHits_unit (ps : List ℕ) (depth : ℕ) (w : ℕ→ℕ→ℝ)
    (hw : ∀ p∈ps, ∀ j∈range depth, 0≤w p j)
    (hcap : ∀ p∈ps, (∑ j∈range depth,w p j)≤1)
    (n : ℕ) : ∀ u∈groupedHits ps depth w n, 0≤u ∧ u≤1 := by
  intro u hu
  obtain ⟨p,hp,hpu⟩ := List.mem_map.mp hu
  rw [← hpu]
  constructor
  · apply sum_nonneg
    intro j hj
    split
    · exact hw p hp j hj
    · rfl
  · apply le_trans _ (hcap p hp)
    apply sum_le_sum
    intro j hj
    split
    · rfl
    · exact hw p hp j hj

private theorem hit_rank_of_hot (ps : List ℕ) (depth : ℕ) (w : ℕ→ℕ→ℝ) (a : ℝ)
    (ha : 0≤a) (n : ℕ) (hw : ∀ p∈ps, ∀ j∈range depth, 0≤w p j)
    (hnd : ps.Nodup)
    (hcap : ∀ p∈ps, (∑ j∈range depth,w p j)≤1)
    (hhot : a < (groupedHits ps depth w n).sum) :
    Nat.floor a + 1 ≤ (ps.toFinset.filter (fun p=>p∣n)).card := by
  have hb : (groupedHits ps depth w n).sum ≤ ((ps.toFinset.filter (fun p=>p∣n)).card:ℝ) := by
    unfold groupedHits
    rw [list_sum_eq_toFinset ps hnd]
    calc
      _ ≤ ∑ p∈ps.toFinset, (if p∣n then 1 else 0 : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hp' := List.mem_toFinset.mp hp
        by_cases hd : p∣n
        · rw [ite_eq_left hd]
          apply le_trans _ (hcap p hp')
          apply sum_le_sum
          intro j hj
          split
          · rfl
          · exact hw p hp' j hj
        · rw [ite_eq_right hd]
          have hz (j : ℕ) : ¬p^(j+1)∣n := fun h =>
            hd (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) h)
          simp [hz]
      _ = _ := by simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.succ_le_of_lt ((Nat.floor_lt ha).2 (hhot.trans_le hb))

/-- This is epsilon_r from the analytic certificate, expressed via the
exact vertex choose ratio rather than separate factorial ratios. -/
def epsilon (θ a H D : ℝ) (h r v : ℕ) : ℝ :=
  θ*chooseRatio a r v*H^r/(r.factorial:ℝ)*(1+(2:ℝ)^(h-1)/D)

/-- Exact finite-source coefficient on literal physical hot cofactors
feeding an original carrier. H is the reciprocal mass after normalization
(e.g. Hstar/θ). The supplied scalar D is the least joint density/primorial
bound at (h, m-r); no probabilistic doubling of rows or source sites. -/
theorem hot_source_coefficient (C : Finset ℕ) (S : Finset ℤ) (ps : List ℕ)
    (depth : ℕ) (w : ℕ→ℕ→ℝ) (r v N : ℕ)
    (hpC : ∀ c∈C, c.Prime) (hp : ∀ p∈ps, p.Prime ∧ p∉C)
    (hw : ∀ p∈ps, ∀ j∈range depth, 0≤w p j) (hnd : ps.Nodup)
    (hcap : ∀ p∈ps, (∑ j∈range depth,w p j)≤1)
    (hS : S⊆siteWindow 0 N) (hC : ∀ x∈S, ∀ c∈C, ¬ c ∣ x.natAbs)
    (θ a D H : ℝ) (hθ : 0≤θ) (hD : 0<D)
    (hprim : D ≤ density C.toList*(complement C (Nat.floor a+1-r):ℝ))
    (hH : (groupedMasses ps depth w).sum ≤ H)
    (hr : 2≤r) (ha : (r:ℝ)-1≤a) (hrv : r≤v) (hav : a≤(v:ℝ))
    (hl : ((r:ℝ)-1)*(v:ℝ)≤(r:ℝ)*a)
    (hu : (r:ℝ)*a≤((r:ℝ)-1)*((v:ℝ)+1))
    (hh : ∀ x∈S, a < (groupedHits ps depth w x.natAbs).sum)
    (charge : ℤ→ℝ)
    (hc : ∀ x∈S, charge x ≤ θ*((groupedHits ps depth w x.natAbs).sum-a)) :
    (∑ x∈S, charge x) ≤ (N:ℝ)*density C.toList*epsilon θ a H D C.card r v := by
  have ha0 : 0≤a := by
    have hr' : (2:ℝ)≤(r:ℝ) := by exact_mod_cast hr
    linarith only [ha,hr']
  have hrank : ∀ x∈S, Nat.floor a+1 ≤ (ps.toFinset.filter (fun p => p∣x.natAbs)).card :=
    fun x hx => hit_rank_of_hot ps depth w a ha0 x.natAbs hw hnd hcap (hh x hx)
  have hmoment := hot_groupedMoment_le C S ps depth w r (Nat.floor a+1) N
    hpC hp hw hnd hS hC hrank D H hD hprim hH
  have hcont : 0 ≤ chooseRatio a r v := by
    unfold chooseRatio
    apply div_nonneg (sub_nonneg.mpr hav)
    positivity
  calc
    _ ≤ ∑ x∈S, (θ*chooseRatio a r v)*elemSym (groupedHits ps depth w x.natAbs) r := by
      apply sum_le_sum
      intro x hx
      have hb := all_order_cube a r v hr ha hrv hav hl hu _
        (groupedHits_unit ps depth w hw hcap x.natAbs)
      rw [max_eq_left (sub_nonneg.mpr (hh x hx).le)] at hb
      exact (hc x hx).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hθ)
    _ = (θ*chooseRatio a r v)*(∑ x∈S,elemSym (groupedHits ps depth w x.natAbs) r) := by rw [mul_sum]
    _ ≤ (θ*chooseRatio a r v)*(((N:ℝ)*density C.toList*(1+(2:ℝ)^(C.toList.length-1)/D))*H^r/(r.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left hmoment (mul_nonneg hθ hcont)
    _ = _ := by simp only [epsilon,Finset.length_toList]; ring

end
end Erdos708.H6HotPrefix

#print axioms Erdos708.H6HotPrefix.hot_source_coefficient

namespace Erdos708.H6HotPrefix

/-- Literal identity with the historical certificate's factorial form. -/
theorem epsilon_eq_factorial (θ a H D : ℝ) (h r v : ℕ) (hv : r≤v) :
    epsilon θ a H D h r v =
      θ*((v:ℝ)-a)*H^r*((v-r).factorial:ℝ)/(v.factorial:ℝ)*(1+(2:ℝ)^(h-1)/D) := by
  have hprod : (v.choose r:ℝ)*(r.factorial:ℝ)*((v-r).factorial:ℝ) = (v.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hv
  have hch : 0<(v.choose r:ℝ) := by exact_mod_cast Nat.choose_pos hv
  have hr : 0<(r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hv' : 0<((v-r).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (v-r)
  unfold epsilon Erdos708.H6RationalAnalytic.chooseRatio
  rw [← hprod]
  congr 1
  field_simp

end Erdos708.H6HotPrefix

#print axioms Erdos708.H6HotPrefix.epsilon_eq_factorial
