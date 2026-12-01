import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace PlanarPDE.GreenQuotient

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem ball_logarithmic_potential_lower {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (c x : E) (hx : x ∈ ball c ε)
    (hi : IntegrableOn (fun y : E =>
      (Real.log ((2*R)/‖x-y‖)/(2*Real.pi))*(Real.pi*ε^2)⁻¹) (ball c ε)) :
    Real.log (R/ε)/(2*Real.pi) ≤
      ∫ y in ball c ε, (Real.log ((2*R)/‖x-y‖)/(2*Real.pi))*(Real.pi*ε^2)⁻¹ := by
  have hd : 0 < Real.pi * ε ^ 2 :=
    mul_pos Real.pi_pos (pow_pos hε 2)
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hvol : (volume : Measure E).real (ball c ε) = Real.pi * ε ^ 2 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal,
      hε.le, Real.pi_pos.le, mul_comm]
  have hfinite : (volume : Measure E) (ball c ε) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    finiteness
  have hc : IntegrableOn
      (fun _ : E => (Real.log (R / ε) / (2 * Real.pi)) *
        (Real.pi * ε ^ 2)⁻¹) (ball c ε) :=
    integrableOn_const hfinite
  have hne : ∀ᵐ y ∂(volume : Measure E), y ≠ x := by
    simp [ae_iff]
  have hbound : ∀ᵐ y ∂((volume : Measure E).restrict (ball c ε)),
      (Real.log (R / ε) / (2 * Real.pi)) * (Real.pi * ε ^ 2)⁻¹ ≤
        (Real.log ((2 * R) / ‖x - y‖) / (2 * Real.pi)) *
          (Real.pi * ε ^ 2)⁻¹ := by
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_ball]
      with y hyne hy
    have hxc : ‖x - c‖ < ε := by
      simpa only [mem_ball, dist_eq_norm] using hx
    have hyc : ‖y - c‖ < ε := by
      simpa only [mem_ball, dist_eq_norm] using hy
    have hn : 0 < ‖x - y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hyne.symm)
    have hnlt : ‖x - y‖ < 2 * ε := by
      calc
        ‖x - y‖ ≤ ‖x - c‖ + ‖c - y‖ := by
          simpa only [dist_eq_norm] using dist_triangle x c y
        _ = ‖x - c‖ + ‖y - c‖ := by rw [norm_sub_rev c y]
        _ < 2 * ε := by linarith
    have hquot : R / ε ≤ (2 * R) / ‖x - y‖ := by
      apply (div_le_div_iff₀ hε hn).2
      nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hnlt.le)]
    have hlog : Real.log (R / ε) ≤ Real.log ((2 * R) / ‖x - y‖) :=
      Real.log_le_log (div_pos hR hε) hquot
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hlog hp.le) (inv_nonneg.mpr hd.le)
  have hconst :
      (∫ _y in ball c ε,
        (Real.log (R / ε) / (2 * Real.pi)) * (Real.pi * ε ^ 2)⁻¹) =
        Real.log (R / ε) / (2 * Real.pi) := by
    rw [setIntegral_const, smul_eq_mul, hvol]
    calc
      (Real.pi * ε ^ 2) *
          ((Real.log (R / ε) / (2 * Real.pi)) * (Real.pi * ε ^ 2)⁻¹) =
          (Real.log (R / ε) / (2 * Real.pi)) *
            ((Real.pi * ε ^ 2) * (Real.pi * ε ^ 2)⁻¹) := by ring
      _ = Real.log (R / ε) / (2 * Real.pi) := by
        rw [mul_inv_cancel₀ (ne_of_gt hd), mul_one]
  rw [← hconst]
  exact integral_mono_ae hc hi hbound

end PlanarPDE.GreenQuotient
