module

public import GridBridge
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section


/-! The actual D product and exact maximum-rank semantics of the H6 gate. -/
namespace H6Finite

private theorem qmul_value (x y : Q) :
    (qmul x y).value = x.value*y.value := by
  simp [qmul,Q.value,mul_div_mul_comm]

private theorem foldl_value {xs : List Q} {x : Q} (hx : 0<x.d)
    (hs : ∀ y∈xs, 0<y.d) :
    (xs.foldl qmul x).value = x.value*(xs.map Q.value).prod := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have hy : 0<y.d := hs y (by simp)
    have hys : ∀ a∈ys, 0<a.d := fun a ha => hs a (by simp [ha])
    simp only [List.foldl_cons,List.map_cons,List.prod_cons]
    rw [ih (x:=qmul x y) (Nat.mul_pos hx hy) hys, qmul_value, mul_assoc]

private theorem qprod_den {xs : List Q} (hs : ∀ y∈xs, 0<y.d) :
    0<(qprod xs).d := by
  have hAux : ∀ (x : Q), 0<x.d → 0<(xs.foldl qmul x).d := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      intro x hx
      exact ih (fun a ha => hs a (by simp [ha])) (qmul x y)
        (Nat.mul_pos hx (hs y (by simp)))
  exact hAux (natQ 1) (by decide)

private theorem qprod_value {xs : List Q} (hs : ∀ y∈xs, 0<y.d) :
    (qprod xs).value = (xs.map Q.value).prod := by
  unfold qprod
  rw [foldl_value (show 0<(natQ 1).d by decide) hs]
  norm_num [natQ,Q.value]

def pRatio (p : Nat) : ℚ := ((p-1 : Nat):ℚ)/(p:ℚ)

private theorem pRatio_pos {p : Nat} (h : 2≤p) : 0<pRatio p := by
  have hp1 : 0<p-1 := by omega
  have hp0 : 0<p := by omega
  unfold pRatio
  positivity

private theorem pRatio_le_one {p : Nat} (h : 2≤p) : pRatio p ≤1 := by
  have hp0 : 0<p := by omega
  unfold pRatio
  apply (div_le_iff₀ (by exact_mod_cast hp0)).2
  rw [one_mul]
  exact_mod_cast Nat.sub_le p 1

private theorem prod_take_pos (xs : List ℚ) (h : Nat)
    (hp : ∀ a∈xs, 0<a) : 0<(xs.take h).prod := by
  induction xs generalizing h with
  | nil => simp
  | cons a xs ih =>
    cases h with
    | zero => simp
    | succ h =>
      simp only [List.take_succ_cons,List.prod_cons]
      exact mul_pos (hp a (by simp)) (ih h (fun x hx => hp x (by simp [hx])))

private theorem prod_take_le_one (xs : List ℚ) (h : Nat)
    (hp : ∀ a∈xs, 0<a ∧ a≤1) : (xs.take h).prod ≤1 := by
  induction xs generalizing h with
  | nil => simp
  | cons a xs ih =>
    cases h with
    | zero => simp
    | succ h =>
      have ha := hp a (by simp)
      simp only [List.take_succ_cons,List.prod_cons]
      calc
        a*(xs.take h).prod ≤ a*1 := mul_le_mul_of_nonneg_left
          (ih h (fun x hx => hp x (by simp [hx]))) ha.1.le
        _ = a := mul_one _
        _ ≤ 1 := ha.2

private theorem prod_take_antitone (xs : List ℚ) (h H : Nat)
    (hl : h ≤ H) (hp : ∀ a∈xs, 0<a ∧ a≤1) :
    (xs.take H).prod ≤ (xs.take h).prod := by
  induction xs generalizing h H with
  | nil => simp
  | cons a xs ih =>
    cases h with
    | zero =>
      simpa using prod_take_le_one (a::xs) H hp
    | succ h =>
      cases H with
      | zero => omega
      | succ H =>
        simp only [List.take_succ_cons,List.prod_cons]
        exact mul_le_mul_of_nonneg_left
          (ih h H (Nat.le_of_succ_le_succ hl) (fun x hx => hp x (by simp [hx])))
          (hp a (by simp)).1.le

private theorem foldl_mul_pos (xs : List Nat) (x : Nat) (hx : 0<x)
    (hp : ∀ y∈xs, 0<y) : 0<xs.foldl Nat.mul x := by
  induction xs generalizing x with
  | nil => exact hx
  | cons a xs ih =>
    exact ih _ (Nat.mul_pos hx (hp a (by simp))) (fun y hy => hp y (by simp [hy]))

private theorem sublist_prime {ps : List Nat} (hp : ∀ p∈ps, 2≤p)
    {j h p : Nat} (hh : p∈(ps.drop j).take h) : 2≤p :=
  hp p (List.mem_of_mem_drop (List.mem_of_mem_take hh))

/-- Mathematical value of the exact product used in the checked finite rows.
No abstract surrogate primes are introduced; the actual checker list is
passed unchanged in the specialization below. -/
theorem D_value_eq (ps : List Nat) (hp : ∀ p∈ps, 2≤p) (h j : Nat) :
    (D ps h j).value = (((ps.take j).foldl Nat.mul 1 : Nat):ℚ) *
      ((ps.drop j).map pRatio |>.take h).prod := by
  let ratios : List Q := ((ps.drop j).take h).map (fun p : Nat => ⟨p-1,p⟩)
  have hden : ∀ q∈ratios, 0<q.d := by
    intro q hq
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hq
    have hh := sublist_prime hp hp'
    change 0<p
    omega
  unfold D
  change (qmul (natQ ((ps.take j).foldl Nat.mul 1)) (qprod ratios)).value = _
  rw [qmul_value, qprod_value hden]
  simp only [natQ, ratios, Q.value, Nat.cast_one, div_one, List.map_map,
    Function.comp_def, List.map_take, List.map_drop]
  rfl

theorem D_positive (ps : List Nat) (hp : ∀ p∈ps, 2≤p) (h j : Nat) :
    0<(D ps h j).value := by
  rw [D_value_eq ps hp]
  apply mul_pos
  · exact_mod_cast foldl_mul_pos (ps.take j) 1 (by decide)
      (fun p hm => lt_of_lt_of_le (by decide : 0<2) (hp p (List.mem_of_mem_take hm)))
  · apply prod_take_pos
    intro x hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
    exact pRatio_pos (hp p (List.mem_of_mem_drop hp'))

theorem D_antitone (ps : List Nat) (hp : ∀ p∈ps, 2≤p) {h H j : Nat}
    (hr : h≤H) : (D ps H j).value ≤ (D ps h j).value := by
  rw [D_value_eq ps hp, D_value_eq ps hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply prod_take_antitone _ _ _ hr
  intro x hx
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
  have hh := hp p (List.mem_of_mem_drop hp')
  exact ⟨pRatio_pos hh,pRatio_le_one hh⟩

private theorem actual_primes_gate :
    (primes.all (fun p => decide (2≤p)))=true := by decide +kernel

theorem actual_prime_at_least_two {p : Nat} (h : p∈primes) : 2≤p :=
  of_decide_eq_true (List.all_eq_true.mp actual_primes_gate p h)

theorem actual_D_positive (h j : Nat) : 0<(D primes h j).value :=
  D_positive primes (fun _ h => actual_prime_at_least_two h) h j

theorem actual_D_antitone {h H j : Nat} (hr : h≤H) :
    (D primes H j).value ≤ (D primes h j).value :=
  D_antitone primes (fun _ h => actual_prime_at_least_two h) hr

#print axioms D_value_eq
#print axioms actual_D_positive
#print axioms actual_D_antitone

end H6Finite

namespace H6Finite

/-- Shared complement-factor correction, with e supplied separately so it
applies both to e=h and e=h−1 in the original formula. -/
def dCorrection (h j e : Nat) : ℚ := (2:ℚ)^e/(D primes h j).value

theorem dCorrection_nonneg (h j e : Nat) : 0≤dCorrection h j e :=
  div_nonneg (by positivity) (actual_D_positive h j).le

theorem dCorrection_monotone {h H j e E : Nat} (hh : h≤H) (he : e≤E) :
    dCorrection h j e≤dCorrection H j E := by
  unfold dCorrection
  apply (div_le_div_iff₀ (actual_D_positive h j) (actual_D_positive H j)).2
  have hn : (2:ℚ)^e≤(2:ℚ)^E := pow_le_pow_right₀ (by norm_num) he
  exact (mul_le_mul_of_nonneg_right hn (actual_D_positive H j).le).trans
    (mul_le_mul_of_nonneg_left (actual_D_antitone hh) (by positivity))

def momentAtRank (C : ℚ) (j h : Nat) : ℚ :=
  C*(1+dCorrection h j (h-1))

def paymentAtRank (κ τ : ℚ) (m0 h : Nat) : ℚ :=
  κ*(1-dCorrection h m0 h-(1+dCorrection h (m0-1) h)*τ)

theorem momentAtRank_nonneg {C : ℚ} (hC : 0≤C) (j h : Nat) :
    0≤momentAtRank C j h := by
  unfold momentAtRank
  exact mul_nonneg hC (by have := dCorrection_nonneg h j (h-1); linarith)

theorem momentAtRank_monotone {C : ℚ} (hC : 0≤C) {j h H : Nat} (hr : h≤H) :
    momentAtRank C j h ≤ momentAtRank C j H := by
  have hc : dCorrection h j (h-1)≤dCorrection H j (H-1) :=
    dCorrection_monotone hr (Nat.sub_le_sub_right hr 1)
  exact mul_le_mul_of_nonneg_left (by linarith) hC

theorem paymentAtRank_antitone {κ τ : ℚ} (hk : 0≤κ) (ht : 0≤τ) {m0 h H : Nat}
    (hr : h≤H) : paymentAtRank κ τ m0 H≤paymentAtRank κ τ m0 h := by
  have h0 : dCorrection h m0 h≤dCorrection H m0 H := dCorrection_monotone hr hr
  have h1 : dCorrection h (m0-1) h≤dCorrection H (m0-1) H := dCorrection_monotone hr hr
  have hprod : (1+dCorrection h (m0-1) h)*τ ≤ (1+dCorrection H (m0-1) H)*τ :=
    mul_le_mul_of_nonneg_right (by linarith) ht
  unfold paymentAtRank
  exact mul_le_mul_of_nonneg_left (by linarith) hk

/-- The exact rank comparison used by H6. A checked positive payment at
the largest reachable rank suffices at every genuine lower rank, and
the source error / signed payment / selection-probability budget can
only get worse as the rank rises. The nonnegative rank-independent
moment factor C and τ=Hstar/K do not change with h. -/
theorem max_rank_prefactor {C κ τ α : ℚ} (hC : 0≤C) (hk : 0≤κ) (ht : 0≤τ)
    (ha : 0<α) (ha1 : α≤1)
    {j m0 h H : Nat} (hr : h≤H) (hp : 0<paymentAtRank κ τ m0 H) :
    0<paymentAtRank κ τ m0 h ∧
    momentAtRank C j h/(paymentAtRank κ τ m0 h*α^h) ≤
      momentAtRank C j H/(paymentAtRank κ τ m0 H*α^H) := by
  have hp' := paymentAtRank_antitone hk ht (m0:=m0) hr
  have hph : 0<paymentAtRank κ τ m0 h := hp.trans_le hp'
  refine ⟨hph, ?_⟩
  have hal : α^H≤α^h := pow_le_pow_of_le_one ha.le ha1 hr
  have hm := momentAtRank_monotone hC (j:=j) hr
  have hd : paymentAtRank κ τ m0 H*α^H ≤ paymentAtRank κ τ m0 h*α^h :=
    (mul_le_mul_of_nonneg_right hp' (pow_nonneg ha.le _)).trans
      (mul_le_mul_of_nonneg_left hal hph.le)
  have hdH := mul_pos hp (pow_pos ha H)
  have hdh := mul_pos hph (pow_pos ha h)
  apply (div_le_div_iff₀ hdh hdH).2
  exact (mul_le_mul_of_nonneg_right hm hdH.le).trans
    (mul_le_mul_of_nonneg_left hd (momentAtRank_nonneg hC j H))

#print axioms dCorrection_monotone
#print axioms momentAtRank_monotone
#print axioms paymentAtRank_antitone
#print axioms max_rank_prefactor

end H6Finite

namespace H6Finite

private theorem natQ_value (n : Nat) : (natQ n).value = n := by simp [natQ,Q.value]
private theorem one_value : one.value = 1 := natQ_value 1

private theorem qdiv_value (x y : Q) :
    (qdiv x y).value = x.value/y.value := by
  simp [qdiv,Q.value,Rat.div_def,mul_assoc,mul_left_comm,mul_comm]

private theorem qpow_value (x : Q) (n : Nat) :
    (qpow x n).value = x.value^n := by simp [qpow,Q.value,div_pow]

private theorem qadd_value {x y : Q} (hx : 0<x.d) (hy : 0<y.d) :
    (qadd x y).value = x.value+y.value := by
  have a : (x.d:ℚ)≠0 := by positivity
  have b : (y.d:ℚ)≠0 := by positivity
  unfold qadd Q.value
  push_cast
  rw [div_add_div _ _ a b]
  congr 1
  ring

private theorem qlt_value {x y : Q} (hx : 0<x.d) (hy : 0<y.d) :
    qlt x y = true ↔ x.value<y.value := by
  have a : (0:ℚ)<(x.d:ℚ) := by positivity
  have b : (0:ℚ)<(y.d:ℚ) := by positivity
  simp only [qlt, decide_eq_true_eq,Q.value,div_lt_div_iff₀ a b,
    ← Nat.cast_mul, Nat.cast_lt]

private theorem qle_value {x y : Q} (hx : 0<x.d) (hy : 0<y.d) :
    qle x y = true ↔ x.value≤y.value := by
  have a : (0:ℚ)<(x.d:ℚ) := by positivity
  have b : (0:ℚ)<(y.d:ℚ) := by positivity
  simp only [qle, decide_eq_true_eq,Q.value,div_le_div_iff₀ a b,
    ← Nat.cast_mul, Nat.cast_le]

private theorem qsub_value {x y : Q} (hx : 0<x.d) (hy : 0<y.d) :
    (qsub x y).value = max 0 (x.value-y.value) := by
  have a : (0:ℚ)<(x.d:ℚ) := by positivity
  have b : (0:ℚ)<(y.d:ℚ) := by positivity
  by_cases h : y.n*x.d≤x.n*y.d
  · have hxy : y.value≤x.value := (qle_value hy hx).1 (by simp [qle,h])
    rw [max_eq_right (sub_nonneg.mpr hxy)]
    unfold qsub Q.value
    rw [Nat.cast_sub h]
    push_cast
    rw [div_sub_div _ _ (ne_of_gt a) (ne_of_gt b)]
    congr 1
    ring
  · have hxy : x.value<y.value := (qlt_value hx hy).1 (by simp [qlt,lt_of_not_ge h])
    rw [max_eq_left (sub_nonpos.mpr hxy.le)]
    have hz : x.n*y.d-y.n*x.d=0 := Nat.sub_eq_zero_of_le (lt_of_not_ge h).le
    simp [qsub,Q.value,hz]

private theorem factor_list_den (h j : Nat) :
    ∀ x∈((primes.drop j).take h).map (fun p : Nat => (⟨p-1,p⟩:Q)), 0<x.d := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have h2 : 2≤p := actual_prime_at_least_two (List.mem_of_mem_drop (List.mem_of_mem_take hp))
  change 0<p
  omega

private theorem actual_D_den_pos (h j : Nat) : 0<(D primes h j).d := by
  unfold D
  exact Nat.mul_pos (show 0<1 by decide) (qprod_den (factor_list_den h j))

private theorem actual_D_num_pos (h j : Nat) : 0<(D primes h j).n := by
  have hd : (0:ℚ)<((D primes h j).d:ℚ) := by exact_mod_cast actual_D_den_pos h j
  have hv := actual_D_positive h j
  unfold Q.value at hv
  exact_mod_cast ((div_pos_iff_of_pos_right hd).1 hv)

def qCorrection (h j e : Nat) : Q := qdiv (natQ (2^e)) (D primes h j)

private theorem qCorrection_den (h j e : Nat) : 0<(qCorrection h j e).d :=
  Nat.mul_pos (by decide : 0<1) (actual_D_num_pos h j)

private theorem qCorrection_value (h j e : Nat) : (qCorrection h j e).value = dCorrection h j e := by
  unfold qCorrection dCorrection
  rw [qdiv_value,natQ_value]
  push_cast
  rfl

private theorem fact_pos (n : Nat) : 0<fact n := by
  unfold fact
  have aux (ls : List Nat) (k : Nat) (hk : 0<k) :
      0<ls.foldl (fun w j => w*(j+1)) k := by
    induction ls generalizing k with
    | nil => exact hk
    | cons j ls ih =>
      exact ih _ (Nat.mul_pos hk (Nat.succ_pos _))
  exact aux _ _ (by decide)

def momentBaseValue (θ a : Q) (r v : Nat) : ℚ :=
  θ.value * ((v:ℚ)-a.value) * (Hstar.value/θ.value)^r *
    ((fact (v-r):ℚ)/(fact v:ℚ))

theorem moment_value_eq (θ a : Q) (h m r v : Nat) (ha : 0<a.d)
    (hav : a.value≤v) :
    (moment primes θ a h m r v).value = momentAtRank (momentBaseValue θ a r v) (m-r) h := by
  change (qmul (qmul (qmul θ (qsub (natQ v) a))
          (qpow (qdiv Hstar θ) r))
        (qmul ⟨fact (v-r),fact v⟩ (qadd one (qCorrection h (m-r) (h-1))))).value = _
  simp only [qmul_value, qpow_value, qdiv_value,
    qsub_value (show 0<(natQ v).d by simp [natQ]) ha,
    qadd_value (show 0<one.d by decide) (qCorrection_den h (m-r) (h-1)),
    natQ_value, one_value, qCorrection_value, max_eq_right (sub_nonneg.mpr hav)]
  unfold momentAtRank momentBaseValue Q.value
  ring

private theorem natural_Q_nonneg (q : Q) : 0≤q.value := by unfold Q.value; positivity

private theorem positive_declips_payment {κ τ a b : ℚ}
    (hk : 0<κ) (ht : 0≤τ) (hb : 0≤b)
    (hpay : 0<κ*max 0 (max 0 (1-a)-(1+b)*τ)) :
    κ*max 0 (max 0 (1-a)-(1+b)*τ) = κ*(1-a-(1+b)*τ) := by
  have hT : 0≤(1+b)*τ := mul_nonneg (by linarith) ht
  have H := (mul_pos_iff_of_pos_left hk).1 hpay
  have hpos : 0<max 0 (1-a)-(1+b)*τ := by
    by_contra hn
    have hx : max 0 (1-a)-(1+b)*τ≤0 := le_of_not_gt hn
    rw [max_eq_left hx] at H
    exact lt_irrefl _ H
  have hA : 0≤1-a := by
    by_contra hn
    have hn' : 1-a≤0 := (lt_of_not_ge hn).le
    rw [max_eq_left hn'] at hpos
    linarith
  rw [max_eq_right hpos.le,max_eq_right hA]

private theorem payment_den_pos (b : Band) (h m0 : Nat) (hKn : 0<b.K.n) :
    0<(payment primes b h m0).d := by
  unfold payment
  change 0<κ.d * ((one.d*(qCorrection h m0 h).d) *
    ((one.d*(qCorrection h (m0-1) h).d)*(Hstar.d*b.K.n)))
  exact Nat.mul_pos (by decide) (Nat.mul_pos
    (Nat.mul_pos (by decide) (qCorrection_den h m0 h))
    (Nat.mul_pos (Nat.mul_pos (by decide) (qCorrection_den h (m0-1) h))
      (Nat.mul_pos (by decide) hKn)))

private theorem payment_clipped_eq (b : Band) (h m0 : Nat) (hKn : 0<b.K.n) :
    (payment primes b h m0).value =
      κ.value * max 0 (max 0 (1-dCorrection h m0 h)-
        (1+dCorrection h (m0-1) h)*(Hstar.value/b.K.value)) := by
  let c0 := qCorrection h m0 h
  let c1 := qCorrection h (m0-1) h
  let t := qdiv Hstar b.K
  have hp0 : 0<(qsub one c0).d := Nat.mul_pos (by decide) (qCorrection_den ..)
  have hp1 : 0<(qmul (qadd one c1) t).d := Nat.mul_pos
    (Nat.mul_pos (by decide) (qCorrection_den ..))
    (Nat.mul_pos (by decide) hKn)
  change (qmul κ (qsub (qsub one c0) (qmul (qadd one c1) t))).value = _
  rw [qmul_value,qsub_value hp0 hp1,qsub_value (by decide) (qCorrection_den ..),
    qmul_value,qadd_value (by decide) (qCorrection_den ..),one_value]
  simp only [t,qCorrection_value,qdiv_value]

/-- A positive original checked Q row cannot be using a clipped negative
intermediate signed payment; the literal rational value is the signed one. -/
theorem payment_value_eq_of_pos (b : Band) (h m0 : Nat) (hKn : 0<b.K.n)
    (hp : 0<(payment primes b h m0).value) :
    (payment primes b h m0).value = paymentAtRank κ.value (Hstar.value/b.K.value) m0 h := by
  rw [payment_clipped_eq b h m0 hKn] at hp ⊢
  have hk : 0<κ.value := by norm_num [κ,Q.value]
  have ht := div_nonneg (natural_Q_nonneg Hstar) (natural_Q_nonneg b.K)
  exact positive_declips_payment hk ht (dCorrection_nonneg h (m0-1) h) hp

#print axioms moment_value_eq
#print axioms payment_value_eq_of_pos

end H6Finite

namespace H6Finite

private theorem moment_den_pos (θ a : Q) (h m r v : Nat)
    (hθn : 0<θ.n) (hθd : 0<θ.d) (ha : 0<a.d) :
    0<(moment primes θ a h m r v).d := by
  change 0< (θ.d * (1*a.d) * (Hstar.d*θ.n)^r) *
    (fact v * (1*(qCorrection h (m-r) (h-1)).d))
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hθd (Nat.mul_pos (by decide) ha))
     (Nat.pow_pos (Nat.mul_pos (by decide) hθn)))
    (Nat.mul_pos (fact_pos _) (Nat.mul_pos (by decide) (qCorrection_den ..)))

private theorem levels_positive :
    (levels.all fun j => decide (0<j)) = true := by decide +kernel

private theorem denom_aScore_pos (θ s : Q) (hθn : 0<θ.n)
    (hθd : 0<θ.d) (hs : 0<s.d) :
    0<(aScore θ s).d := by
  change 0<(((T.d*one.d)*θ.d)*s.d)*θ.n
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) hθd) hs) hθn

private theorem momentBaseValue_nonneg {θ a : Q} {r v : Nat} (hav : a.value≤v) :
    0≤momentBaseValue θ a r v := by
  unfold momentBaseValue
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (natural_Q_nonneg θ) (sub_nonneg.mpr hav))
      (pow_nonneg (div_nonneg (natural_Q_nonneg Hstar) (natural_Q_nonneg θ)) _))
    (by positivity)

/-- Consume the actual passed finite cell, not a separately supplied
monotonicity premise. Its maximum rank has positive true signed payment;
every lower actual rank has positive payment and meets the same band
ceiling for the true moment factor times the actual stored outside price.
The moment order is the row's witnessed order, unchanged across the ranks. -/
theorem checked_max_rank_budget {b : Band} {j d : Nat} {c : Cell}
    (hj : j∈levels) (hb : bandCheck b = true)
    (hc : cellCheck primes b j d c = true)
    {h : Nat} (hr : h ≤ heightAt d c.w) :
    let θ : Q := ⟨j,tcScale⟩
    let s : Q := ⟨c.w+j,tcScale⟩
    let a := aScore θ s
    let m := qfloor a+1
    let m0 := basicHot θ
    let v := qfloor (qdiv (qmul (natQ c.r) a) (natQ (c.r-1)))
    let C := momentBaseValue θ a c.r v
    let τ := Hstar.value/b.K.value
    0<paymentAtRank κ.value τ m0 h ∧
    (momentAtRank C (m-c.r) h/(paymentAtRank κ.value τ m0 h*b.α.value^h)) *
      ((c.outsideCeil:ℚ)/(fixedScale:ℚ)) ≤ (b.billionths:ℚ)/10^9 := by
  let θ : Q := ⟨j,tcScale⟩
  let s : Q := ⟨c.w+j,tcScale⟩
  let a := aScore θ s
  let m := qfloor a+1
  let m0 := basicHot θ
  let v := qfloor (qdiv (qmul (natQ c.r) a) (natQ (c.r-1)))
  let C := momentBaseValue θ a c.r v
  let τ := Hstar.value/b.K.value
  let O : Q := ⟨c.outsideCeil,fixedScale⟩
  let U : Q := ⟨b.billionths,10^9⟩
  let α := b.α.value
  let P := payment primes b c.h m0
  let M := moment primes θ a c.h m c.r v
  have hθn : 0<θ.n := of_decide_eq_true (List.all_eq_true.mp levels_positive j hj)
  have hθd : 0<θ.d := by change 0<tcScale; decide
  have hsd : 0<s.d := hθd
  have had := denom_aScore_pos θ s hθn hθd hsd
  simp only [bandCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at hb
  obtain ⟨hDen,hKn,hKd,hαn,hαnd,hR,hRS⟩ := hb.1.1.1.1
  have hαd : 0<b.α.d := hαn.trans hαnd
  have hα : 0<α := by unfold α Q.value; positivity
  have hα1 : α≤1 := by
    unfold α Q.value
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]
    exact_mod_cast hαnd.le
  simp only [cellCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  have hav : a.value < (v:ℚ) := by
    simpa only [natQ_value] using (qlt_value had (show 0<(natQ v).d by simp [natQ])).1 hc.1.1.1.2
  have hPd : 0<P.d := payment_den_pos b c.h m0 hKn
  have hP : 0<P.value := by
    have hzero : (⟨0,1⟩:Q).value=0 := by norm_num [Q.value]
    simpa only [hzero] using (qlt_value (show 0<(⟨0,1⟩:Q).d by decide) hPd).1 hc.1.1.2
  have hPeq : P.value = paymentAtRank κ.value τ m0 c.h :=
    payment_value_eq_of_pos b c.h m0 hKn hP
  have hpmax : 0<paymentAtRank κ.value τ m0 c.h := hPeq ▸ hP
  have hM : M.value = momentAtRank C (m-c.r) c.h :=
    moment_value_eq θ a c.h m c.r v had hav.le
  have hMd : 0<M.d := moment_den_pos θ a c.h m c.r v hθn hθd had
  have hO : 0<O.d := by change 0<fixedScale; decide
  have hU : 0<U.d := by change 0<(10^9 : Nat); decide
  have hrawL : 0<(qmul M O).d := Nat.mul_pos hMd hO
  have hrawR : 0<(qmul (qmul P (qpow b.α c.h)) U).d :=
    Nat.mul_pos (Nat.mul_pos hPd (Nat.pow_pos hαd)) hU
  have hraw : (qmul M O).value ≤ (qmul (qmul P (qpow b.α c.h)) U).value :=
    (qle_value hrawL hrawR).1 hc.2
  simp only [qmul_value,qpow_value,hM,hPeq] at hraw
  have hκ : 0<κ.value := by norm_num [κ,Q.value]
  have hτ : 0≤τ := div_nonneg (natural_Q_nonneg Hstar) (natural_Q_nonneg b.K)
  have hr' : h≤c.h := hr.trans_eq hc.1.1.1.1.1.2.2.1.symm
  have hC : 0≤C := momentBaseValue_nonneg (θ:=θ) (r:=c.r) hav.le
  have hm := max_rank_prefactor (j:=m-c.r) hC hκ.le hτ hα hα1 hr' hpmax
  change 0<paymentAtRank κ.value τ m0 h ∧
    momentAtRank C (m-c.r) h/(paymentAtRank κ.value τ m0 h*α^h)*O.value ≤ U.value
  refine ⟨hm.1,?_⟩
  apply (mul_le_mul_of_nonneg_right hm.2 (natural_Q_nonneg O)).trans
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos hpmax (pow_pos hα _))).2
  simpa only [mul_comm U.value] using hraw

#print axioms checked_max_rank_budget

end H6Finite

namespace H6Finite

/-- Integer division in the positive-denominator certificate is the real
mathematical floor of the exact nonnegative rational, not a truncation
towards zero on a potentially negative expression. -/
theorem qfloor_value_eq (x : Q) (hx : 0<x.d) : (qfloor x:Int) = x.value.floor := by
  have hd : (0:ℚ)<(x.d:ℚ) := by exact_mod_cast hx
  have hlo : (qfloor x:ℚ) ≤ x.value := by
    unfold Q.value
    apply (le_div_iff₀ hd).2
    exact_mod_cast Nat.div_mul_le_self x.n x.d
  have hhi : x.value < ((qfloor x+1 : Nat):ℚ) := by
    unfold Q.value
    apply (div_lt_iff₀ hd).2
    have hn : x.n < (qfloor x+1)*x.d := by
      simpa only [qfloor,Nat.mul_comm] using Nat.lt_mul_div_succ x.n hx
    exact_mod_cast hn
  have lo : (qfloor x:Int) ≤ x.value.floor := by
    apply Rat.le_floor_iff.mpr
    simpa only [Rat.intCast_natCast] using hlo
  have hi : x.value.floor < ((qfloor x+1:Nat):Int) := by
    apply Rat.floor_lt_iff.mpr
    simpa only [Rat.intCast_natCast] using hhi
  omega

private theorem T_value : T.value = (96:ℚ)/17 := by norm_num [T,Q.value]

/-- Shortest-prefix condition forbids any Nat clipping in aScore. -/
theorem aScore_value_eq (θ s : Q) (hθ : 0<θ.d) (hs : 0<s.d)
    (hle : s.value≤1+θ.value) :
    (aScore θ s).value = (T.value-1+θ.value-s.value)/θ.value := by
  have hT : 0≤T.value-1 := by rw [T_value]; norm_num
  have hsub : (qsub T one).value = T.value-1 := by
    rw [qsub_value (by decide) (by decide),one_value,max_eq_right hT]
  have hm : 0≤T.value-1+θ.value-s.value := by
    rw [T_value]
    linarith
  have hx : 0<(qadd (qsub T one) θ).d :=
    Nat.mul_pos (show 0<(qsub T one).d by decide) hθ
  unfold aScore
  rw [qdiv_value,qsub_value hx hs,qadd_value (by decide) hθ,hsub,max_eq_right hm]

theorem basicHot_value_eq (θ : Q) (hθ : 0<θ.n) :
    (basicHot θ : Int) = ((T.value-2)/θ.value).floor+1 := by
  have hden : 0<(qdiv (qsub T (natQ 2)) θ).d :=
    Nat.mul_pos (show 0<(qsub T (natQ 2)).d by decide) hθ
  have hT : 0≤T.value-2 := by rw [T_value]; norm_num
  unfold basicHot
  rw [Nat.cast_add, qfloor_value_eq _ hden,qdiv_value,qsub_value (by decide) (by decide),
    natQ_value]
  change (max 0 (T.value-(2:ℚ))/θ.value).floor+1=((T.value-2)/θ.value).floor+1
  rw [max_eq_right hT]

theorem chosen_v_value_eq (a : Q) (r : Nat) (ha : 0<a.d) (hr : 2≤r) :
    (qfloor (qdiv (qmul (natQ r) a) (natQ (r-1))) : Int) =
      ((r:ℚ)*a.value/((r-1:Nat):ℚ)).floor := by
  have h1 : 0<r-1 := by omega
  have hden : 0<(qdiv (qmul (natQ r) a) (natQ (r-1))).d :=
    Nat.mul_pos (Nat.mul_pos (show 0<(natQ r).d by simp [natQ]) ha) h1
  rw [qfloor_value_eq _ hden,qdiv_value,qmul_value,natQ_value,natQ_value]

#print axioms qfloor_value_eq
#print axioms aScore_value_eq
#print axioms basicHot_value_eq
#print axioms chosen_v_value_eq

end H6Finite
