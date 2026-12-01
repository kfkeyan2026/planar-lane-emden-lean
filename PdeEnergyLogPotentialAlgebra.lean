import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace PlanarPDE.EnergyGrowth

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem logarithmic_potential_identity {Ω : Set E} (hΩ : MeasurableSet Ω)
    {D : ℝ} (hD : 0 < D) {f : E → ℝ} (hf : IntegrableOn f Ω) (x : E)
    (hlog : IntegrableOn (fun y => f y * (-(2*Real.pi)⁻¹ * Real.log ‖x-y‖)) Ω) :
    IntegrableOn (fun y => (Real.log (D/‖x-y‖)/(2*Real.pi))*f y) Ω ∧
    (∫ y in Ω, (Real.log (D/‖x-y‖)/(2*Real.pi))*f y) =
      (∫ y in Ω, f y * (-(2*Real.pi)⁻¹ * Real.log ‖x-y‖)) +
        (Real.log D/(2*Real.pi))*(∫ y in Ω, f y) := by
  classical
  have hne : ∀ᵐ y ∂(volume : Measure E), y ≠ x := by
    simp [ae_iff]
  have hconst :
      IntegrableOn (fun y => (Real.log D / (2 * Real.pi)) * f y) Ω :=
    hf.const_mul (Real.log D / (2 * Real.pi))
  have hsum :
      IntegrableOn
        (fun y =>
          f y * (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖) +
            (Real.log D / (2 * Real.pi)) * f y) Ω :=
    hlog.add hconst
  have heq :
      (fun y => (Real.log (D / ‖x - y‖) / (2 * Real.pi)) * f y)
        =ᵐ[volume.restrict Ω]
      (fun y =>
        f y * (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖) +
          (Real.log D / (2 * Real.pi)) * f y) := by
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem hΩ] with y hy _hyΩ
    have hxy : x ≠ y := Ne.symm hy
    rw [Real.log_div hD.ne'
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]
    simp only [div_eq_mul_inv]
    ring
  have hratio :
      IntegrableOn (fun y => (Real.log (D / ‖x - y‖) / (2 * Real.pi)) * f y) Ω :=
    hsum.congr heq.symm
  refine ⟨hratio, ?_⟩
  calc
    (∫ y in Ω, (Real.log (D / ‖x - y‖) / (2 * Real.pi)) * f y) =
        ∫ y in Ω,
          f y * (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖) +
            (Real.log D / (2 * Real.pi)) * f y :=
      integral_congr_ae heq
    _ = (∫ y in Ω, f y * (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖)) +
        (∫ y in Ω, (Real.log D / (2 * Real.pi)) * f y) :=
      integral_add hlog hconst
    _ = (∫ y in Ω, f y * (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖)) +
        (Real.log D / (2 * Real.pi)) * (∫ y in Ω, f y) := by
      rw [integral_const_mul]

theorem logarithmic_potential_nonneg {Ω : Set E} (hΩ : MeasurableSet Ω)
    {D : ℝ} (_hD : 0 < D) {f : E → ℝ}
    (hf : ∀ y ∈ Ω, 0 ≤ f y) {x : E}
    (hdiam : ∀ y ∈ Ω, ‖x-y‖ ≤ D) :
    0 ≤ ∫ y in Ω, (Real.log (D/‖x-y‖)/(2*Real.pi))*f y := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hΩ] with y hy
  by_cases hxy : y = x
  · subst y
    simp
  · have hnormpos : 0 < ‖x - y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    have hlog_nonneg : 0 ≤ Real.log (D / ‖x - y‖) :=
      Real.log_nonneg ((one_le_div hnormpos).mpr (hdiam y hy))
    have hdenompos : 0 < 2 * Real.pi :=
      mul_pos (by norm_num) Real.pi_pos
    exact mul_nonneg (div_nonneg hlog_nonneg hdenompos.le) (hf y hy)

end PlanarPDE.EnergyGrowth
