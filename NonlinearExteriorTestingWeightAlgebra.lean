import ReducedTestingWeightDerivative
import ProjectionExteriorCutoffJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.NonlinearFixedPoint
open ProjectedLinear ProjectionSpatial RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem translationTestingWeight_physical_rational (χ:ℝ→ℝ) {δ:ℝ} (hδ:0 < δ)
    (ξ x:E) (j:Fin 2) :
    translationTestingWeight χ δ ξ j x=
      χ ‖x-ξ‖*(64*δ^3*(x-ξ) j/(8*δ^2+‖x-ξ‖^2)^3) := by
  have hd:δ≠0 := ne_of_gt hδ
  have hD:8*δ^2+‖x-ξ‖^2≠0 := ne_of_gt (by positivity)
  simp only [translationTestingWeight,equalProfile_exp,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos hδ,PiLp.smul_apply,smul_eq_mul]
  field_simp

end RadialPower.NonlinearFixedPoint
