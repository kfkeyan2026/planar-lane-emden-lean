import LinearDirectionalFourierKernel
import LinearL2AveragedKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear
local notation "P" => ℝ×ℝ
local notation "μ" => Measure.prod (volume:Measure ℝ) (volume:Measure ℝ)
local instance : Fact (1 ≤ ((2*1 : ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

/-- Fourier transform of the actual angular Bochner average, on all L2
 data, is the genuine directional Riesz symbol. -/
theorem directionalHilbertAverageL2_fourier_multiplier (i : Fin 2) (f : Lp ℝ 2 μ) :
    (planeFourierL2 (planeOfRealL2 (directionalHilbertAverageLp 1 (by omega) i f)):P→ℂ) =ᵐ[μ]
      fun ξ => directionalRieszSymbol i ξ * planeFourierL2 (planeOfRealL2 f) ξ := by
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ :=
    (planeFourierL2.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp planeOfRealL2
  let U : ℝ → Lp ℂ 2 μ := fun θ =>
    ((1/4 : ℝ)*directionalHilbertWeight i θ) • L (rotatedSliceHilbertLp 1 (by omega) θ f)
  have hrot : Continuous (fun θ => rotatedSliceHilbertLp 1 (by omega) θ f) :=
    rotatedSliceHilbertLp_strong_continuous 1 (by omega) f
  have hUC : Continuous U :=
    (continuous_const.mul (directionalHilbertWeight_continuous i)).smul (L.continuous.comp hrot)
  have hle : (0:ℝ) ≤ 2*Real.pi := by positivity
  have hUi : Integrable U (volume.restrict (Ioc (0:ℝ) (2*Real.pi))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hUC.intervalIntegrable _ _)
  have hrep (θ : ℝ) : (U θ:P→ℂ) =ᵐ[μ]
      fun ξ => directionalFourierKernel i θ ξ * planeFourierL2 (planeOfRealL2 f) ξ := by
    filter_upwards [Lp.coeFn_smul ((1/4:ℝ)*directionalHilbertWeight i θ)
      (L (rotatedSliceHilbertLp 1 (by omega) θ f)),
      rotatedSliceHilbertL2_fourier_multiplier θ f] with ξ h₁ h₂
    change (((((1/4:ℝ)*directionalHilbertWeight i θ) •
      L (rotatedSliceHilbertLp 1 (by omega) θ f)):Lp ℂ 2 μ):P→ℂ) ξ = _
    rw [h₁]
    dsimp only [Pi.smul_apply]
    change ((1/4:ℝ)*directionalHilbertWeight i θ) •
      (planeFourierL2 (planeOfRealL2 (rotatedSliceHilbertLp 1 (by omega) θ f)) ξ) = _
    rw [h₂]
    simp only [directionalFourierKernel,Complex.real_smul,Complex.ofReal_mul]
    ring
  have hav := integral_eq_averaged_multiplier (nu := volume.restrict (Ioc (0:ℝ) (2*Real.pi)))
    (mu := μ) (planeFourierL2 (planeOfRealL2 f)) U hUi (directionalFourierKernel i)
    (directionalFourierKernel_measurable i) 1 (by norm_num) (directionalFourierKernel_norm_le i) hrep
  have he : L (directionalHilbertAverageLp 1 (by omega) i f) =
      ∫ θ in (0:ℝ)..2*Real.pi, U θ := by
    rw [directionalHilbertAverageLp_apply,map_smul]
    rw [← L.intervalIntegral_comp_comm (sliceHilbertAngularAverage_integrable 1 (by omega)
      (directionalHilbertWeight i) (directionalHilbertWeight_continuous i) f)]
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [map_smul,smul_smul,U]
  change (L (directionalHilbertAverageLp 1 (by omega) i f):P→ℂ) =ᵐ[μ] _
  rw [he,intervalIntegral.integral_of_le hle]
  filter_upwards [hav] with ξ hξ
  rw [hξ,← intervalIntegral.integral_of_le hle,directionalFourierKernel_integral]

end RadialPower.ProjectedLinear
