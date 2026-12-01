import PdeEnergyLogKernelPower
import DiskPolarIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Metric
namespace PlanarPDE

theorem inverse_radius_integrable {D : ℝ} (hD : 0 ≤ D) :
    IntegrableOn (fun x : Plane => D/‖x‖) (ball 0 D) := by
  apply integrableOn_ball_of_norm_le_rpow (C := D) (α := 1)
    (by simp [Plane]) (by simp [Plane])
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hD (norm_nonneg _)),Real.rpow_neg_one]
      exact le_of_eq (div_eq_mul_inv D ‖x‖)
  · exact (measurable_const.div continuous_norm.measurable).aestronglyMeasurable

theorem inverse_radius_integral {D : ℝ} (hD : 0 ≤ D) :
    (∫ x : Plane in ball 0 D,D/‖x‖) = 2*Real.pi*D^2 := by
  rw [disk_integral_norm_Ioo]
  have hh : (∫ t in Ioo 0 D,t*(D/t)) = D^2 := by
    calc
      _ = ∫ _t in Ioo 0 D,D := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        field_simp [ne_of_gt ht.1]
      _ = D^2 := by
        simp [integral_const,pow_two,hD]
  rw [hh]

/-- The singularity at the center is treated by the actual Lebesgue
integral, and the exponent may be any positive real. -/
theorem logarithmic_disk_moment {D s : ℝ} (hD : 0 < D) (hs : 0 < s) :
    IntegrableOn (fun x : Plane => (Real.log (D/‖x‖))^s) (ball 0 D) ∧
      (∫ x : Plane in ball 0 D,(Real.log (D/‖x‖))^s) ≤
        s^s*(2*Real.pi*D^2) := by
  have hbase := inverse_radius_integrable hD.le
  have hmajor := hbase.const_mul (s^s)
  have hbound : ∀ x ∈ ball (0 : Plane) D,
      ‖(Real.log (D/‖x‖))^s‖ ≤ s^s*(D/‖x‖) := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0,Real.zero_rpow hs.ne']
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnD : ‖x‖ ≤ D := (mem_ball_zero_iff.mp hx).le
    have hlog : 0 ≤ Real.log (D/‖x‖) :=
      Real.log_nonneg ((le_div_iff₀ hn).mpr (by simpa using hnD))
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hlog s)]
    exact log_ratio_rpow_bound hn hnD hs
  have hmeas : AEStronglyMeasurable (fun x : Plane => (Real.log (D/‖x‖))^s)
      (volume.restrict (ball 0 D)) :=
    (((measurable_const.div continuous_norm.measurable).log).pow_const s).aestronglyMeasurable
  have hi := Integrable.mono' hmajor hmeas
    (ae_restrict_of_forall_mem measurableSet_ball hbound)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ x : Plane in ball 0 D,s^s*(D/‖x‖) := by
      apply integral_mono_ae hi hmajor
      filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbound x hx)
    _ = _ := by rw [integral_const_mul,inverse_radius_integral hD.le]

end PlanarPDE
