module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section


namespace Erdos708.H6SourceCrossing

universe u
variable {A : Type u}

def weightSum (w : A → ℝ) (xs : List A) : ℝ := (xs.map w).sum

theorem first_crossing (w : A → ℝ) (xs : List A) (c : ℝ)
    (hc : 0 ≤ c) (hs : c < weightSum w xs) :
    ∃ before a after, xs = before ++ [a] ++ after ∧
      weightSum w before ≤ c ∧ c < weightSum w before + w a := by
  induction xs generalizing c with
  | nil => simp [weightSum] at hs; exact False.elim (not_lt_of_ge hc hs)
  | cons x xs ih =>
    have hh : weightSum w (x::xs) = w x + weightSum w xs := by simp [weightSum]
    by_cases h : c < w x
    · exact ⟨[],x,xs,by simp,by simpa [weightSum] using hc,by simpa [weightSum] using h⟩
    · have hc' : 0 ≤ c - w x := sub_nonneg.mpr (le_of_not_gt h)
      have hs' : c - w x < weightSum w xs := by rw [hh] at hs; linarith only [hs]
      obtain ⟨pre, a, post, hlist, hpre, hpost⟩ := ih (c-w x) hc' hs'
      refine ⟨x::pre,a,post,?_,?_,?_⟩
      · simp [hlist]
      · simp only [weightSum, List.map_cons, List.sum_cons] at *
        linarith only [hpre]
      · simp only [weightSum, List.map_cons, List.sum_cons] at *
        linarith only [hpost]

theorem prefix_order {w : A → ℝ} (pre post : List A) (a : A)
    (h : (pre ++ [a] ++ post).Pairwise (fun x y => w y ≤ w x)) :
    (∀ x ∈ pre, w a ≤ w x) ∧ ∀ y ∈ post, w y ≤ w a := by
  have hh : (pre ++ (a::post)).Pairwise (fun x y => w y ≤ w x) := by
    simpa [List.append_assoc] using h
  have ht := List.pairwise_append.mp hh
  exact ⟨fun x hx => ht.2.2 x hx a (by simp),
    fun y hy => (List.pairwise_cons.mp ht.2.1).1 y hy⟩

theorem weightSum_lower (w : A → ℝ) (l : List A) (θ : ℝ)
    (h : ∀ x ∈ l, θ ≤ w x) : (l.length : ℝ)*θ ≤ weightSum w l := by
  induction l with
  | nil => simp [weightSum]
  | cons a l ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, weightSum,
      List.map_cons, List.sum_cons] at *
    nlinarith only [h₁,h₂]

/-- A genuine decreasing finite list of rounded weights of sum > 1 has
    the admissible paper carrier, with literal prefix charges and terminal.
    The list may consist of arbitrary distinct physical labels, supplied by
    its caller. No relaxation to a multiset of independent host slots. -/
theorem physical_prefix_carrier (w : A → ℝ) (l : List A)
    (horder : l.Pairwise (fun x y => w y ≤ w x))
    (hunit : ∀ x ∈ l, 0 < w x ∧ w x ≤ 1) (hs : 1 < weightSum w l) :
    ∃ pre a post, l = pre ++ [a] ++ post ∧
      0 < w a ∧ w a ≤ 1 ∧ (∀ x ∈ pre, w a ≤ w x) ∧ (∀ y ∈ post, w y ≤ w a) ∧
      weightSum w pre ≤ 1 ∧
      1 < weightSum w pre + w a ∧ weightSum w pre + w a ≤ 1 + w a ∧
      2 ≤ pre.length+1 ∧ (pre.length : ℝ)*(w a) ≤ 1 := by
  obtain ⟨pre,a,post,hl,hpre,hx⟩ := first_crossing w l 1 (by norm_num) hs
  have hp := prefix_order pre post a (hl ▸ horder)
  have ha := hunit a (by rw [hl]; simp)
  have hlw := (weightSum_lower w pre (w a) hp.1).trans hpre
  have hn : 2 ≤ pre.length + 1 := by
    cases pre with
    | nil => simp [weightSum] at hx; exact False.elim (not_lt_of_ge ha.2 hx)
    | cons b bs => simp
  exact ⟨pre,a,post,hl,ha.1,ha.2,hp.1,hp.2,hpre,hx,
    by linarith only [hpre],hn,hlw⟩

theorem clamp_defect {a θ : ℝ} (ha1 : a ≤ 1) (hθ1 : θ ≤ 1) :
    a - min a θ ≤ 1 - θ := by
  rcases le_total a θ with h | h
  · rw [min_eq_left h]
    linarith only [hθ1]
  · rw [min_eq_right h]
    linarith only [ha1]

theorem cap_tail_eq (w : A → ℝ) (l : List A) (θ : ℝ)
    (h : ∀ x ∈ l, w x ≤ θ) :
    weightSum (fun x => min (w x) θ) l = weightSum w l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simpa only [weightSum, List.map_cons, List.sum_cons, min_eq_left ha] using
      congrArg (fun t => w a + t) ht

theorem list_split_sum (w : A → ℝ) (pre post : List A) (a : A) :
    weightSum w (pre ++ [a] ++ post) =
      weightSum w pre + w a + weightSum w post := by
  simp [weightSum, List.sum_append, add_assoc]

/-- The outside cap loses mass only on the set-aside label. This yields
    the literal H6 charge bound for each source after choosing the crossing. -/
theorem extracted_charge (w : A → ℝ) (pre post : List A) (terminal : A)
    (top : ℝ) (htop : top ≤ 1) (hθ0 : 0 < w terminal) (hθ1 : w terminal ≤ 1)
    (hafter : ∀ y ∈ post, w y ≤ w terminal)
    (hpre : weightSum w pre ≤ 1)
    (hHot : (96/17:ℝ) < top + weightSum w (pre ++ [terminal] ++ post)) :
    let θ := w terminal
    let s := weightSum w pre + θ
    let U := min top θ + weightSum (fun x => min (w x) θ) post
    let a := ((96/17:ℝ) - 1 + θ - s)/θ
    (top + weightSum w (pre ++ [terminal] ++ post)) - (96/17:ℝ) ≤
        θ*(U/θ-a) ∧
      ((96/17:ℝ)-2)/θ ≤ a ∧ a < U/θ := by
  dsimp
  rw [list_split_sum, cap_tail_eq w post (w terminal) hafter]
  have hdef := clamp_defect htop hθ1
  have hD : w terminal ≠ 0 := hθ0.ne'
  have hcalc : w terminal *
      ((min top (w terminal) + weightSum w post) / w terminal -
      ((96/17:ℝ) - 1 + w terminal - (weightSum w pre + w terminal)) / w terminal) =
      (min top (w terminal) + weightSum w post) -
      ((96/17:ℝ) - 1 + w terminal - (weightSum w pre + w terminal)) := by
    rw [← sub_div, mul_comm, div_mul_cancel₀ _ hD]
  rw [hcalc]
  refine ⟨by linarith only [hdef], ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith only [hpre]) hθ0.le
  · rw [list_split_sum] at hHot
    exact (div_lt_div_iff_of_pos_right hθ0).2 (by linarith only [hHot,hdef])

theorem hot_carrier_exists (w : A → ℝ) (l : List A) (top : ℝ)
    (htop : top ≤ 1)
    (horder : l.Pairwise (fun x y => w y ≤ w x))
    (hunit : ∀ x ∈ l, 0 < w x ∧ w x ≤ 1)
    (hHot : (96/17:ℝ) < top + weightSum w l) :
    ∃ pre a post, l = pre ++ [a] ++ post ∧
      (0 < w a ∧ w a ≤ 1 ∧ (∀ x ∈ pre, w a ≤ w x)) ∧
      (weightSum w pre ≤ 1 ∧ 1 < weightSum w pre + w a) ∧
      (2 ≤ pre.length+1 ∧ (pre.length : ℝ)*(w a) ≤ 1) ∧
      (let θ := w a
       let s := weightSum w pre + θ
       let U := min top θ + weightSum (fun x => min (w x) θ) post
       let aScore := ((96/17:ℝ) - 1 + θ - s)/θ
       (top + weightSum w l) - (96/17:ℝ) ≤ θ*(U/θ-aScore) ∧
          ((96/17:ℝ)-2)/θ ≤ aScore ∧ aScore < U/θ) := by
  have hs : 1 < weightSum w l := by linarith only [htop,hHot]
  obtain ⟨pre,a,post,hl,hpos,hone,hbefore,hafter,hpre,hcross,_,hlen,hcard⟩ :=
    physical_prefix_carrier w l horder hunit hs
  refine ⟨pre,a,post,hl,⟨hpos,hone,hbefore⟩,⟨hpre,hcross⟩,⟨hlen,hcard⟩,?_⟩
  rw [hl] at hHot ⊢
  exact extracted_charge w pre post a top htop hpos hone hafter hpre hHot

end Erdos708.H6SourceCrossing

#print axioms Erdos708.H6SourceCrossing.first_crossing
#print axioms Erdos708.H6SourceCrossing.prefix_order
#print axioms Erdos708.H6SourceCrossing.weightSum_lower
#print axioms Erdos708.H6SourceCrossing.physical_prefix_carrier

#print axioms Erdos708.H6SourceCrossing.extracted_charge

#print axioms Erdos708.H6SourceCrossing.hot_carrier_exists
