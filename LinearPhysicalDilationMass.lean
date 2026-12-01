import LinearDilationMass
import LinearDilationRadialIdentity
import LinearPhysicalOrthogonalDilation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory RadialShooting
open scoped Topology
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The physical coefficient ratios cancel their matching amplitudes. The
two genuine entire signed source densities are integrable with zero mass. -/
theorem physical_dilation_source_masses_zero {κ : ℝ} (hκ : 0 < κ)
    {U V : E → ℝ} {b : ℝ}
    (hdil : ∀ x,
      U x=translationCoefficientU κ*b*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ)).u ‖y‖) x x) ∧
      V x=translationCoefficientV κ*b*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ)).v ‖y‖) x x)) :
    let sol := globalSolution (massRatioParameter globalSolution κ)
    (Integrable (fun x:E=>translationCoefficientU κ/translationCoefficientV κ*
        Real.exp (sol.v ‖x‖)*V x) ∧
      (∫x:E,translationCoefficientU κ/translationCoefficientV κ*Real.exp (sol.v ‖x‖)*V x)=0) ∧
    (Integrable (fun x:E=>translationCoefficientV κ/translationCoefficientU κ*
        Real.exp (sol.u ‖x‖)*U x) ∧
      (∫x:E,translationCoefficientV κ/translationCoefficientU κ*Real.exp (sol.u ‖x‖)*U x)=0) := by
  let sol := globalSolution (massRatioParameter globalSolution κ)
  have hmass := actual_plane_zero_dilation_masses sol (massRatioParameter_spec globalSolution hκ).1
  have hcu : translationCoefficientU κ ≠ 0 := (div_pos (Real.exp_pos _) hκ).ne'
  have hcv : translationCoefficientV κ ≠ 0 := (Real.exp_pos _).ne'
  have heU (x:E) : translationCoefficientU κ/translationCoefficientV κ*
      Real.exp (sol.v ‖x‖)*V x = (translationCoefficientU κ*b)*
        (Real.exp (sol.v ‖x‖)*(2+‖x‖*sol.dv ‖x‖)) := by
    rw [(hdil x).2, radial_euler_value sol.equation_v sol.initial_dv]
    field_simp
  have heV (x:E) : translationCoefficientV κ/translationCoefficientU κ*
      Real.exp (sol.u ‖x‖)*U x = (translationCoefficientV κ*b)*
        (Real.exp (sol.u ‖x‖)*(2+‖x‖*sol.du ‖x‖)) := by
    rw [(hdil x).1, radial_euler_value sol.equation_u sol.initial_du]
    field_simp
  change (Integrable (fun x:E=>translationCoefficientU κ/translationCoefficientV κ*
        Real.exp (sol.v ‖x‖)*V x) ∧
      (∫x:E,translationCoefficientU κ/translationCoefficientV κ*Real.exp (sol.v ‖x‖)*V x)=0) ∧
    (Integrable (fun x:E=>translationCoefficientV κ/translationCoefficientU κ*
        Real.exp (sol.u ‖x‖)*U x) ∧
      (∫x:E,translationCoefficientV κ/translationCoefficientU κ*Real.exp (sol.u ‖x‖)*U x)=0)
  simp_rw [heU, heV]
  refine ⟨⟨hmass.2.1.const_mul _, ?_⟩, ⟨hmass.1.1.const_mul _, ?_⟩⟩
  · rw [integral_const_mul, hmass.2.2, mul_zero]
  · rw [integral_const_mul, hmass.1.2, mul_zero]

end RadialPower.LinearInverse
