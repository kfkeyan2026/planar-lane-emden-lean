import LargeRatioCorrectorSlopeContinuity
import RadialShootingActualVariation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- Parameter continuity of the actual shooting derivatives follows from
the proved uniform quadratic difference-quotient error. -/
theorem actual_parameter_variation_continuous (family : ∀ s : ℝ, Solution s)
    {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun s => parameterP family s r) ∧
      Continuous (fun s => parameterQ family s r) := by
  have hu : Continuous (fun s => (family s).u r) :=
    continuous_iff_continuousAt.mpr (fun s =>
      (solution_family_differentiable (family:=family) (s:=s) hr).1.continuousAt)
  have hv : Continuous (fun s => (family s).v r) :=
    continuous_iff_continuousAt.mpr (fun s =>
      (solution_family_differentiable (family:=family) (s:=s) hr).2.continuousAt)
  have hB : Continuous (fun s => shootingErrorConstant s r) := by
    unfold shootingErrorConstant
    fun_prop
  constructor
  · apply continuous_slope_of_uniform_difference_quotient hu hB
      (fun s => shootingErrorConstant_nonneg s r)
    intro s h hh h1
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      (quotient_parameter_error (family:=family) (s:=s) hh h1 hr)
  · apply continuous_slope_of_uniform_difference_quotient hv.neg hB
      (fun s => shootingErrorConstant_nonneg s r)
    intro s h hh h1
    have he : ((-(family (s+h)).v r)-(-(family s).v r))/h = quotientV family s h r := by
      dsimp [quotientV]
      ring
    change |((-(family (s+h)).v r)-(-(family s).v r))/h-parameterQ family s r| ≤ _
    rw [he]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      (quotient_parameter_error (family:=family) (s:=s) hh h1 hr)

theorem actual_linearized_parameter_continuous (family : ∀ s : ℝ, Solution s)
    {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun s => (actualLinearizedSolution family s).P r) ∧
      Continuous (fun s => (actualLinearizedSolution family s).Q r) := by
  have hp (s : ℝ) : (actualLinearizedSolution family s).P r = parameterP family s r :=
    (parameter_derivative_identification family (actualLinearizedSolution family s) hr).1.deriv.symm
  have hq (s : ℝ) : (actualLinearizedSolution family s).Q r = parameterQ family s r := by
    have hh := (parameter_derivative_identification family (actualLinearizedSolution family s) hr).2.deriv
    dsimp only [parameterQ]
    linarith
  have hc := actual_parameter_variation_continuous family hr
  exact ⟨hc.1.congr (fun s => (hp s).symm),hc.2.congr (fun s => (hq s).symm)⟩

end RadialShooting.LargeRatioCorrector
