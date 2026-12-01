import FinitePowerUniformFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

theorem RegularEquation.log_upper_of_negative_flux {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) {A m R : ℝ}
    (hf : ∀ r > 0, f r ≤ 0) (hupper : ∀ r ≥ 0, w r ≤ A)
    (hm : 0 ≤ m) (hR : 1 ≤ R) (hflux : m ≤ -R*dw R)
    {r : ℝ} (hr : 1 ≤ r) :
    w r ≤ A+m*Real.log R-m*Real.log r := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  by_cases hRr : R ≤ r
  · have hh := h.neg.log_lower (fun t ht => neg_nonneg.mpr (hf t ht)) hRpos hRr
    have hlog : 0 ≤ Real.log (r/R) := Real.log_nonneg ((one_le_div hRpos).mpr hRr)
    have hmul := mul_le_mul_of_nonneg_right hflux hlog
    rw [Real.log_div hrpos.ne' hRpos.ne'] at hh hmul
    have hup := hupper R hRpos.le
    nlinarith
  · have hlog : Real.log r ≤ Real.log R := Real.log_le_log hrpos (le_of_not_ge hRr)
    have hh := mul_le_mul_of_nonneg_left hlog hm
    linarith [hupper r hrpos.le]

theorem one_add_power_tail_bound {f : ℝ → ℝ} {D m : ℝ}
    (hD : 0 ≤ D) (hm : 0 ≤ m)
    (hb : ∀ r ≥ 0, f r ≤ D) (ht : ∀ r ≥ 1, f r ≤ D*r^(-m)) :
    ∀ r ≥ 0, f r ≤ (D*(2:ℝ)^m)*(1+r)^(-m) := by
  intro r hr
  have hx : 0 < 1+r := by linarith
  have hxp : 0 < (1+r)^m := Real.rpow_pos_of_pos hx _
  by_cases hr1 : 1 ≤ r
  · have hrp : 0 < r := zero_lt_one.trans_le hr1
    have hpow : (1+r)^m ≤ (2:ℝ)^m*r^m := by
      have hh := Real.rpow_le_rpow hx.le (show 1+r ≤ 2*r by linarith) hm
      simpa only [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr] using hh
    have hratio : r^(-m) ≤ (2:ℝ)^m*(1+r)^(-m) := by
      rw [Real.rpow_neg hr,Real.rpow_neg hx.le,←div_eq_mul_inv]
      apply (le_div_iff₀ hxp).mpr
      have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hrp m)).mpr hpow
      simpa only [div_eq_mul_inv,mul_comm] using hh
    exact (ht r hr1).trans (by
      have hh := mul_le_mul_of_nonneg_left hratio hD
      simpa only [mul_assoc] using hh)
  · have hpow : (1+r)^m ≤ (2:ℝ)^m :=
      Real.rpow_le_rpow hx.le (by linarith) hm
    have hratio : 1 ≤ (2:ℝ)^m*(1+r)^(-m) := by
      rw [Real.rpow_neg hx.le,←div_eq_mul_inv]
      exact (le_div_iff₀ hxp).mpr (by simpa using hpow)
    exact (hb r hr).trans (by
      have hh := mul_le_mul_of_nonneg_left hratio hD
      simpa only [mul_one,mul_assoc] using hh)

end RadialShooting

#print axioms RadialShooting.RegularEquation.log_upper_of_negative_flux
#print axioms RadialShooting.one_add_power_tail_bound
