import LinearPhysicalDilationMass
import LinearActualDilationLogMoments
import LinearMatchedMassLimits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory RadialShooting
open scoped Topology
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionCell Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual physical coefficient ratios and the same dilation pair give
the two genuine logarithmic source moments, with the correct crossed masses. -/
theorem physical_dilation_source_log_moments {κ : ℝ} (hκ : 0 < κ)
    {U V : E→ℝ} {γ : ℝ}
    (hdil : ∀x,
      U x=translationCoefficientU κ*γ*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ)).u ‖y‖) x x) ∧
      V x=translationCoefficientV κ*γ*(2+fderiv ℝ
        (fun y:E=>(globalSolution (massRatioParameter globalSolution κ)).v ‖y‖) x x)) :
    let sol := globalSolution (massRatioParameter globalSolution κ)
    (Integrable (fun x:E=>Real.log ‖x‖*(translationCoefficientU κ/translationCoefficientV κ*
        Real.exp (sol.v ‖x‖)*V x)) ∧
      (∫x:E,Real.log ‖x‖*(translationCoefficientU κ/translationCoefficientV κ*
        Real.exp (sol.v ‖x‖)*V x))=-(2*Real.pi)*translationCoefficientU κ*γ*radialA κ) ∧
    (Integrable (fun x:E=>Real.log ‖x‖*(translationCoefficientV κ/translationCoefficientU κ*
        Real.exp (sol.u ‖x‖)*U x)) ∧
      (∫x:E,Real.log ‖x‖*(translationCoefficientV κ/translationCoefficientU κ*
        Real.exp (sol.u ‖x‖)*U x))=-(2*Real.pi)*translationCoefficientV κ*γ*radialB κ) := by
  let sol := globalSolution (massRatioParameter globalSolution κ)
  have hm := canonical_dilation_log_moments hκ
  have hcu : translationCoefficientU κ≠0 := (div_pos (Real.exp_pos _) hκ).ne'
  have hcv : translationCoefficientV κ≠0 := (Real.exp_pos _).ne'
  have heU (x:E) : Real.log ‖x‖*(translationCoefficientU κ/translationCoefficientV κ*
      Real.exp (sol.v ‖x‖)*V x)=(translationCoefficientU κ*γ)*
        (Real.log ‖x‖*Real.exp (sol.v ‖x‖)*(2+‖x‖*sol.dv ‖x‖)) := by
    rw [(hdil x).2,radial_euler_value sol.equation_v sol.initial_dv]
    field_simp
  have heV (x:E) : Real.log ‖x‖*(translationCoefficientV κ/translationCoefficientU κ*
      Real.exp (sol.u ‖x‖)*U x)=(translationCoefficientV κ*γ)*
        (Real.log ‖x‖*Real.exp (sol.u ‖x‖)*(2+‖x‖*sol.du ‖x‖)) := by
    rw [(hdil x).1,radial_euler_value sol.equation_u sol.initial_du]
    field_simp
  dsimp only
  dsimp only [sol] at heU heV
  simp_rw [heU,heV]
  refine ⟨⟨hm.1.1.const_mul _,?_⟩,⟨hm.2.1.const_mul _,?_⟩⟩
  · rw [integral_const_mul,hm.1.2]
    ring
  · rw [integral_const_mul,hm.2.2]
    ring

/-- The true canonical mass identity makes the coefficient left after
comparison of the center and logarithmic limits strictly positive. -/
theorem canonical_dilation_coefficient_zero {κ γ : ℝ} (hκ : 0 < κ)
    (hγ : γ*(radialA κ*radialB κ-radialA κ-radialB κ)=0) : γ=0 := by
  obtain ⟨ha,hb⟩ := canonical_masses_closed_form hκ
  have hA : 0<radialA κ := by rw [ha]; positivity
  have hB : 0<radialB κ := by rw [hb]; positivity
  have hab : radialA κ*radialB κ=2*radialA κ+2*radialB κ := by
    rw [ha,hb]
    field_simp
    ring
  have hpos : 0<radialA κ*radialB κ-radialA κ-radialB κ := by linarith
  exact (mul_eq_zero.mp hγ).resolve_right hpos.ne'

end RadialPower.LinearInverse
