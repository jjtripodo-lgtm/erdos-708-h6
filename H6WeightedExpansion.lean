module

public import Lean

@[expose] public section


/-! Exact distinct-base finite choice expansion on genuine integer divisibility. -/
namespace Erdos708.H6WeightedExpansion

structure Choice where
  modulus : Nat
  weight : Rat

def oneChoice : Choice := ⟨1,1⟩

def combine (x y : Choice) : Choice :=
  ⟨x.modulus*y.modulus,x.weight*y.weight⟩

def eval (n : Nat) (x : Choice) : Rat :=
  if x.modulus ∣ n then x.weight else 0

def qsum (f : Choice → Rat) : List Choice → Rat
  | [] => 0
  | x::xs => f x + qsum f xs

def cross (xs ys : List Choice) : List Choice :=
  xs.flatMap (fun x => ys.map (combine x))

def productChoices : List (List Choice) → List Choice
  | [] => [oneChoice]
  | xs::xss => cross xs (productChoices xss)

def rowProduct (n : Nat) : List (List Choice) → Rat
  | [] => 1
  | xs::xss => qsum (eval n) xs * rowProduct n xss

def rowsCoprime (xs ys : List Choice) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, x.modulus.Coprime y.modulus

theorem eval_combine (n : Nat) (x y : Choice) (hc : x.modulus.Coprime y.modulus) :
    eval n (combine x y) = eval n x * eval n y := by
  by_cases hx : x.modulus ∣ n
  · by_cases hy : y.modulus ∣ n
    · have hd := hc.mul_dvd_of_dvd_of_dvd hx hy
      simp [eval, combine, hx, hy, hd]
    · have hd : ¬ x.modulus*y.modulus ∣ n := fun h =>
        hy (Nat.dvd_trans (Nat.dvd_mul_left _ _) h)
      simp [eval, combine, hx, hy, hd, Rat.mul_zero]
  · have hd : ¬ x.modulus*y.modulus ∣ n := fun h =>
      hx (Nat.dvd_trans (Nat.dvd_mul_right _ _) h)
    simp [eval, combine, hx, hd, Rat.zero_mul]

private theorem qsum_append (f : Choice → Rat) (xs ys : List Choice) :
    qsum f (xs++ys) = qsum f xs + qsum f ys := by
  induction xs with
  | nil => simp [qsum, Rat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, qsum, ih]
    grind

private theorem qsum_map_combine (n : Nat) (x : Choice) (ys : List Choice)
    (hc : ∀ y ∈ ys, x.modulus.Coprime y.modulus) :
    qsum (eval n) (ys.map (combine x)) = eval n x * qsum (eval n) ys := by
  induction ys with
  | nil => simp [qsum, Rat.mul_zero]
  | cons y ys ih =>
    have hxy := hc y (by simp)
    have ht : ∀ z ∈ ys, x.modulus.Coprime z.modulus :=
      fun z hz => hc z (List.mem_cons_of_mem y hz)
    simp only [List.map_cons, qsum, eval_combine _ _ _ hxy, ih ht]
    grind

theorem qsum_eval_cross (n : Nat) (xs ys : List Choice) (hc : rowsCoprime xs ys) :
    qsum (eval n) (cross xs ys) = qsum (eval n) xs * qsum (eval n) ys := by
  induction xs with
  | nil => simp [qsum, cross, Rat.zero_mul]
  | cons x xs ih =>
    have hxy : ∀ y ∈ ys, x.modulus.Coprime y.modulus := hc x (by simp)
    have htail : rowsCoprime xs ys := fun a ha => hc a (List.mem_cons_of_mem x ha)
    change qsum (eval n) (ys.map (combine x) ++ cross xs ys) =
      (eval n x + qsum (eval n) xs)*qsum (eval n) ys
    rw [qsum_append,qsum_map_combine n x ys hxy,ih htail]
    grind

theorem coprime_productChoices (p : Nat) (xss : List (List Choice))
    (hp : ∀ xs ∈ xss, ∀ a ∈ xs, p.Coprime a.modulus) :
    ∀ c ∈ productChoices xss, p.Coprime c.modulus := by
  induction xss with
  | nil =>
    intro c hc
    have he : c = oneChoice := by simpa [productChoices] using hc
    subst c
    exact Nat.coprime_one_right p
  | cons xs xss ih =>
    have hhead : ∀ x ∈ xs, p.Coprime x.modulus := hp xs (by simp)
    have htail : ∀ ys ∈ xss, ∀ y ∈ ys, p.Coprime y.modulus :=
      fun ys hy => hp ys (List.mem_cons_of_mem xs hy)
    intro c hc
    change c ∈ cross xs (productChoices xss) at hc
    obtain ⟨x,hx,hxy⟩ := List.mem_flatMap.mp hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hxy
    exact Nat.Coprime.mul_right (hhead x hx) (ih htail y hy)

/-- The product of row evaluations is exactly the expansion over one genuine
choice per row. The moduli must only be coprime BETWEEN rows. -/
theorem exact_expansion (n : Nat) (xss : List (List Choice)) (hp : xss.Pairwise rowsCoprime) :
    rowProduct n xss = qsum (eval n) (productChoices xss) := by
  induction xss with
  | nil => simp [rowProduct, productChoices, qsum, eval, oneChoice, Rat.add_zero]
  | cons xs xss ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hp
    have hc : rowsCoprime xs (productChoices xss) := by
      intro x hx
      apply coprime_productChoices
      intro ys hy y hy'
      exact hhead ys hy x hx y hy'
    change qsum (eval n) xs * rowProduct n xss =
      qsum (eval n) (cross xs (productChoices xss))
    rw [qsum_eval_cross n xs _ hc,ih htail]

structure PrimePowerRow where
  base : Nat
  increments : List (Nat × Rat)

def rowChoices (r : PrimePowerRow) : List Choice :=
  oneChoice :: r.increments.map (fun ew => ⟨r.base^ew.1,ew.2⟩)

def basesCoprime (r s : PrimePowerRow) : Prop := r.base.Coprime s.base

theorem rowChoices_coprime (r s : PrimePowerRow) (hp : basesCoprime r s) :
    rowsCoprime (rowChoices r) (rowChoices s) := by
  intro x hx y hy
  rcases List.mem_cons.mp hx with he | hx'
  · subst x
    exact (Nat.coprime_one_right y.modulus).symm
  · rcases List.mem_cons.mp hy with he | hy'
    · subst y
      exact Nat.coprime_one_right x.modulus
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx'
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy'
      exact Nat.Coprime.pow a.1 b.1 hp

theorem rowChoices_pairwise (rows : List PrimePowerRow) (h : rows.Pairwise basesCoprime) :
    (rows.map rowChoices).Pairwise rowsCoprime := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons r rows ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih htail⟩
    intro xs hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact rowChoices_coprime r s (hhead s hs)

/-- Exact weighted expansion for the literal power rows, with a distinguished
none-choice. Distinct prime bases satisfy the pairwise coprime hypothesis. -/
theorem primePower_exact_expansion (n : Nat) (rows : List PrimePowerRow)
    (h : rows.Pairwise basesCoprime) :
    rowProduct n (rows.map rowChoices) =
      qsum (eval n) (productChoices (rows.map rowChoices)) :=
  exact_expansion n _ (rowChoices_pairwise rows h)

/-- Sum over the literal positive prefix 1, ..., N. -/
def psum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | N+1 => psum f N + f (N+1)

theorem prefix_eval_count (N : Nat) (x : Choice) :
    psum (fun n => eval n x) N = x.weight*((N/x.modulus : Nat):Rat) := by
  induction N with
  | zero => simp [psum, Nat.zero_div, Rat.mul_zero]
  | succ N ih =>
    simp only [psum, ih]
    rw [Nat.succ_div]
    by_cases h : x.modulus ∣ N+1
    · simp only [eval, ite_eq_left h, Rat.natCast_add]
      grind
    · simp only [eval, ite_eq_right h, Nat.add_zero, Rat.add_zero]

private theorem psum_add (f g : Nat → Rat) (N : Nat) :
    psum (fun n => f n+g n) N = psum f N+psum g N := by
  induction N with
  | zero => simp [psum, Rat.add_zero]
  | succ N ih => simp only [psum, ih]; grind

private theorem psum_zero (N : Nat) : psum (fun _ => 0) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [psum, ih, Rat.add_zero]

private theorem psum_congr (N : Nat) (f g : Nat → Rat) (h : ∀ n, f n = g n) :
    psum f N = psum g N := congrArg (fun q => psum q N) (funext h)

private theorem prefix_qsum_commute (N : Nat) (xs : List Choice) :
    psum (fun n => qsum (eval n) xs) N =
      qsum (fun x => psum (fun n => eval n x) N) xs := by
  induction xs with
  | nil => simp [qsum, psum_zero]
  | cons x xs ih =>
    change psum (fun n => eval n x + qsum (eval n) xs) N =
      psum (fun n => eval n x) N + qsum (fun y => psum (fun n => eval n y) N) xs
    rw [psum_add,ih]

private theorem qsum_mono (xs : List Choice) (f g : Choice → Rat)
    (h : ∀ c ∈ xs, f c ≤ g c) : qsum f xs ≤ qsum g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    change f x + qsum f xs ≤ g x + qsum g xs
    grind

private theorem qsum_scale (xs : List Choice) (f : Choice → Rat) (a : Rat) :
    qsum (fun x => a*f x) xs = a*qsum f xs := by
  induction xs with
  | nil => simp [qsum, Rat.mul_zero]
  | cons x xs ih =>
    simp only [qsum, ih]
    grind

def density (x : Choice) : Rat :=
  x.weight/(x.modulus:Rat)

theorem density_combine (x y : Choice) :
    density (combine x y) = density x*density y := by
  simp only [density, combine, Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]
  grind

private theorem qsum_map_mult (f : Choice → Rat)
    (hm : ∀ x y, f (combine x y) = f x*f y) (x : Choice) (ys : List Choice) :
    qsum f (ys.map (combine x)) = f x*qsum f ys := by
  induction ys with
  | nil => simp [qsum, Rat.mul_zero]
  | cons y ys ih =>
    simp only [List.map_cons,qsum,hm,ih]
    grind

private theorem qsum_cross_mult (f : Choice → Rat)
    (hm : ∀ x y, f (combine x y) = f x*f y) (xs ys : List Choice) :
    qsum f (cross xs ys) = qsum f xs*qsum f ys := by
  induction xs with
  | nil => simp [qsum, cross, Rat.zero_mul]
  | cons x xs ih =>
    change qsum f (ys.map (combine x) ++ cross xs ys) =
      (f x+qsum f xs)*qsum f ys
    rw [qsum_append, qsum_map_mult f hm, ih]
    grind

def densityProduct : List (List Choice) → Rat
  | [] => 1
  | xs::xss => qsum density xs * densityProduct xss

theorem density_from_expansion (xss : List (List Choice)) :
    qsum density (productChoices xss) = densityProduct xss := by
  induction xss with
  | nil =>
    change (1:Rat)/(1:Rat)+0 = 1
    decide +kernel
  | cons xs xss ih =>
    change qsum density (cross xs (productChoices xss)) =
      qsum density xs*densityProduct xss
    rw [qsum_cross_mult density density_combine,ih]

def goodChoice (x : Choice) : Prop :=
  0 < x.modulus ∧ 0 ≤ x.weight

private theorem good_products (xss : List (List Choice))
    (hg : ∀ xs ∈ xss, ∀ x ∈ xs, goodChoice x) :
    ∀ c ∈ productChoices xss, goodChoice c := by
  induction xss with
  | nil =>
    intro c hc
    have he : c = oneChoice := by simpa [productChoices] using hc
    subst c
    change (0 < (1:Nat)) ∧ (0 ≤ (1:Rat))
    decide +kernel
  | cons xs xss ih =>
    intro c hc
    change c ∈ cross xs (productChoices xss) at hc
    obtain ⟨a,ha,hab⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hab
    have h1 := hg xs (by simp) a ha
    have h2 := ih (fun ys hy => hg ys (List.mem_cons_of_mem xs hy)) b hb
    exact ⟨Nat.mul_pos h1.1 h2.1, Rat.mul_nonneg h1.2 h2.2⟩

private theorem cancel_multiplication_le {a b d : Rat} (hd : 0 < d)
    (h : a*d ≤ b*d) : a ≤ b := by
  by_cases hh : a ≤ b
  · exact hh
  · have hab : b < a := by grind
    have hmul := (Rat.mul_lt_mul_right hd).2 hab
    grind

theorem eval_prefix_le_density (N : Nat) (x : Choice) (hx : goodChoice x) :
    psum (fun n => eval n x) N ≤ (N:Rat)*density x := by
  have hp : (0:Rat) < (x.modulus:Rat) := Rat.natCast_lt_natCast.2 hx.1
  have hp0 := Rat.ne_of_gt hp
  have hn := Rat.natCast_le_natCast.2 (Nat.div_mul_le_self N x.modulus)
  simp only [Rat.natCast_mul] at hn
  have hd : ((N/x.modulus : Nat):Rat) ≤ (N:Rat)/(x.modulus:Rat) := by
    apply cancel_multiplication_le hp
    rw [Rat.div_mul_cancel hp0]
    exact hn
  rw [prefix_eval_count]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hd hx.2)
    (by simp only [density, Rat.div_def]; grind)

/-- True positive-prefix comparison for literal coprime modulus rows.
The coefficient on the right is the product of row reciprocal masses. -/
theorem prefix_sum_le_density_product (N : Nat) (xss : List (List Choice))
    (hc : xss.Pairwise rowsCoprime) (hg : ∀ xs ∈ xss, ∀ x ∈ xs, goodChoice x) :
    psum (fun n => rowProduct n xss) N ≤ (N:Rat)*densityProduct xss := by
  rw [psum_congr N _ _ (fun n => exact_expansion n xss hc), prefix_qsum_commute]
  calc
    _ ≤ qsum (fun x => (N:Rat)*density x) (productChoices xss) :=
      qsum_mono _ _ _ (fun x hx => eval_prefix_le_density N x (good_products xss hg x hx))
    _ = _ := by rw [qsum_scale, density_from_expansion]

theorem primePower_prefix_moment (N : Nat) (rows : List PrimePowerRow)
    (hc : rows.Pairwise basesCoprime)
    (hg : ∀ r ∈ rows, 0 < r.base ∧ ∀ ea ∈ r.increments, 0 ≤ ea.2) :
    psum (fun n => rowProduct n (rows.map rowChoices)) N ≤
      (N:Rat)*densityProduct (rows.map rowChoices) := by
  apply prefix_sum_le_density_product N _ (rowChoices_pairwise rows hc)
  intro xs hxs x hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hxs
  have hv := hg r hr
  rcases List.mem_cons.mp hx with he | hx'
  · subst x
    change (0 < (1:Nat)) ∧ (0 ≤ (1:Rat))
    decide +kernel
  · obtain ⟨ea,hea,rfl⟩ := List.mem_map.mp hx'
    exact ⟨Nat.pow_pos hv.1, hv.2 ea hea⟩

def rowFootprint (r : PrimePowerRow) : Rat :=
  qsum density (r.increments.map (fun ew => ⟨r.base^ew.1,ew.2⟩))

def primePowerDensityProduct : List PrimePowerRow → Rat
  | [] => 1
  | r::rows => (1+rowFootprint r)*primePowerDensityProduct rows

theorem rowChoices_density (r : PrimePowerRow) :
    qsum density (rowChoices r) = 1+rowFootprint r := by
  change density oneChoice+rowFootprint r = 1+rowFootprint r
  have h : density oneChoice = 1 := by
    change ((1:Rat)/1)=1
    decide +kernel
  rw [h]

theorem density_product_primePower (rows : List PrimePowerRow) :
    densityProduct (rows.map rowChoices) = primePowerDensityProduct rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp [densityProduct,primePowerDensityProduct,rowChoices_density,ih]

/-- Actual prime-power rows give a positive-prefix moment controlled by the
literal product of one plus each row's reciprocal increment mass. -/
theorem primePower_prefix_bound (N : Nat) (rows : List PrimePowerRow)
    (hc : rows.Pairwise basesCoprime)
    (hg : ∀ r ∈ rows, 0 < r.base ∧ ∀ ea ∈ r.increments, 0 ≤ ea.2) :
    psum (fun n => rowProduct n (rows.map rowChoices)) N ≤
      (N:Rat)*primePowerDensityProduct rows := by
  have h := primePower_prefix_moment N rows hc hg
  rwa [density_product_primePower] at h

/-- Keep exactly the activation powers at most L, with unchanged weights and
unchanged prime/coprime base. This is a literal cutoff, not a row surrogate. -/
def truncatePowerRow (L : Nat) (r : PrimePowerRow) : PrimePowerRow :=
  ⟨r.base,r.increments.filter (fun ea => decide (r.base^ea.1 ≤ L))⟩

def validPowerRow (r : PrimePowerRow) : Prop :=
  0 < r.base ∧ ∀ ea ∈ r.increments, 0 ≤ ea.2

theorem truncation_preserves_good (L : Nat) (r : PrimePowerRow) (hr : validPowerRow r) :
    validPowerRow (truncatePowerRow L r) := by
  refine ⟨hr.1,?_⟩
  intro ea hea
  exact hr.2 ea (List.mem_filter.mp hea).1

private theorem power_choices_good (rs : List PrimePowerRow)
    (hg : ∀ r ∈ rs, validPowerRow r) :
    ∀ xs ∈ rs.map rowChoices, ∀ x ∈ xs, goodChoice x := by
  intro xs hxs x hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hxs
  have hv := hg r hr
  rcases List.mem_cons.mp hx with he | hx'
  · subst x
    change (0 < (1:Nat)) ∧ (0 ≤ (1:Rat))
    decide +kernel
  · obtain ⟨ea,hea,rfl⟩ := List.mem_map.mp hx'
    exact ⟨Nat.pow_pos hv.1, hv.2 ea hea⟩

private theorem qsum_nonneg (xs : List Choice) (f : Choice → Rat)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ qsum f xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have h₁ := hf x (by simp)
    have h₂ := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    change 0 ≤ f x+qsum f xs
    grind

private theorem rowProduct_nonneg (n : Nat) (xss : List (List Choice))
    (hg : ∀ xs ∈ xss, ∀ x ∈ xs, goodChoice x) : 0 ≤ rowProduct n xss := by
  induction xss with
  | nil =>
    change (0:Rat) ≤ 1
    decide +kernel
  | cons xs xss ih =>
    have hsum : 0 ≤ qsum (eval n) xs := by
      apply qsum_nonneg
      intro x hx
      have h := hg xs (by simp) x hx
      unfold eval
      split <;> grind [goodChoice]
    exact Rat.mul_nonneg hsum (ih (fun ys hy => hg ys (List.mem_cons_of_mem xs hy)))

private theorem psum_mono (f g : Nat → Rat) (h : ∀ n, f n ≤ g n) (N : Nat) :
    psum f N ≤ psum g N := by
  induction N with
  | zero => exact Rat.le_refl
  | succ N ih =>
    have hh := h (N+1)
    change psum f N+f (N+1) ≤ psum g N+g (N+1)
    grind

/-- True positive-prefix upper bound with any additional source filter and
the actual retained-power cutoff. Extra hot/coprime conditions can only
decrease the sum because all physical coefficients are nonnegative. -/
theorem truncated_filtered_prefix_bound (N L : Nat) (rows : List PrimePowerRow)
    (hc : rows.Pairwise basesCoprime) (hg : ∀ r ∈ rows, validPowerRow r)
    (keep : Nat → Bool) :
    psum (fun n => if keep n then rowProduct n ((rows.map (truncatePowerRow L)).map rowChoices) else 0) N ≤
      (N:Rat)*primePowerDensityProduct (rows.map (truncatePowerRow L)) := by
  let rs := rows.map (truncatePowerRow L)
  have hcp : rs.Pairwise basesCoprime := List.pairwise_map.mpr hc
  have hgp : ∀ r ∈ rs, validPowerRow r := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact truncation_preserves_good L a (hg a ha)
  have hbound := primePower_prefix_bound N rs hcp hgp
  apply Rat.le_trans _ hbound
  apply psum_mono
  intro n
  have nn := rowProduct_nonneg n _ (power_choices_good rs hgp)
  change (if keep n then rowProduct n (rs.map rowChoices) else 0) ≤ rowProduct n (rs.map rowChoices)
  split
  · exact Rat.le_refl
  · exact nn

end Erdos708.H6WeightedExpansion
#print axioms Erdos708.H6WeightedExpansion.eval_combine
#print axioms Erdos708.H6WeightedExpansion.exact_expansion
#print axioms Erdos708.H6WeightedExpansion.primePower_exact_expansion
#print axioms Erdos708.H6WeightedExpansion.prefix_eval_count
#print axioms Erdos708.H6WeightedExpansion.prefix_sum_le_density_product
#print axioms Erdos708.H6WeightedExpansion.primePower_prefix_moment
#print axioms Erdos708.H6WeightedExpansion.primePower_prefix_bound
#print axioms Erdos708.H6WeightedExpansion.truncated_filtered_prefix_bound
