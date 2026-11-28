module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Erdos708.H6PointwiseCombine

/-- Finite H6 pointwise payment: consume both certificate inequalities
    on the same carrier, with the true miss and signed head. -/
theorem combine_finite_signed
    (charge ε pay α miss ceiling γ gap u K T : ℝ) (h : ℕ)
    (hc0 : 0≤charge) (hc : charge≤ε) (hp : 0<pay) (ha : 0<α)
    (hm : 0<miss) (hγ : 0≤γ) (hgap : 0<gap) (hu : 0≤u)
    (hK : 0<K) (hT : gap+u≤T)
    (hHead : u<K →
       ((1-u/K)/(gap+u))/miss ≤ ceiling)
    (hCert : (ε/(pay*α^h))*ceiling ≤ γ) :
    (charge/pay)*(1-u/K) ≤ γ*T*(α^h*miss) := by
  have hH : 0<gap+u := add_pos_of_pos_of_nonneg hgap hu
  have hA : 0<α^h := pow_pos ha _
  have hDen : 0<pay*α^h := mul_pos hp hA
  have hT0 : 0≤T := hH.le.trans hT
  have hb0 : 0≤ε := hc0.trans hc
  by_cases hk : u<K
  · have hhead0 : 0≤1-u/K := sub_nonneg.mpr ((div_le_iff₀ hK).2 (by simpa using hk.le))
    have hO := hHead hk
    have hm' := (mul_le_mul_of_nonneg_right hO hm.le)
    rw [div_mul_cancel₀ _ hm.ne'] at hm'
    have hH' := mul_le_mul_of_nonneg_right hm' hH.le
    rw [div_mul_cancel₀ _ hH.ne'] at hH'
    have ho0 : 0≤ceiling := (div_nonneg (div_nonneg hhead0 hH.le) hm.le).trans hO
    have hpc := div_le_div_of_nonneg_right hc hp.le
    have hp0 := div_nonneg hc0 hp.le
    have htmp : (charge/pay)*(1-u/K) ≤ (ε/pay)*(ceiling*miss*(gap+u)) := by
      exact (mul_le_mul_of_nonneg_left hH' hp0).trans
        (mul_le_mul_of_nonneg_right hpc (mul_nonneg (mul_nonneg ho0 hm.le) hH.le))
    have hcalc : (ε/pay)*(ceiling*miss*(gap+u)) =
        ((ε/(pay*α^h))*ceiling)*(gap+u)*(α^h*miss) := by
      field_simp [hp.ne', hA.ne']
    rw [hcalc] at htmp
    exact htmp.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hCert hH.le).trans (mul_le_mul_of_nonneg_left hT hγ))
      (mul_nonneg hA.le hm.le))
  · have hnon : 1-u/K ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hK).2 (by simpa using le_of_not_gt hk))
    exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc0 hp.le) hnon).trans
      (mul_nonneg (mul_nonneg hγ hT0) (mul_nonneg hA.le hm.le))

end Erdos708.H6PointwiseCombine
#print axioms Erdos708.H6PointwiseCombine.combine_finite_signed
