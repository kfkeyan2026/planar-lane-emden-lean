import AllPathSourceRobinStressAlgebra
import ReversePohozaevSingularFlux

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ReducedEquations RadialPower.ReversePohozaev RadialPower.ProjectedLinear

/-- The literal scalar dilation flux agrees with the original two trace
formula on the same physical circle. This is exact coordinate algebra. -/
theorem radial_circle_covector_flux_identity (u : Plane → ℝ) (ξ : Plane) (r θ : ℝ) :
    let x := physicalCircle ξ r θ
    let F := covectorStress (fderiv ℝ u x) (fderiv ℝ u x) (x-ξ)
    r*(F 0*Real.cos θ+F 1*Real.sin θ) =
      r^2*((circleNormalDerivative u x θ)^2-(circleTangentDerivative u x θ)^2) := by
  dsimp only
  rw [covectorStress_coordinates,covectorStress_coordinates]
  simp only [Fin.sum_univ_two,ite_true,circleNormalDerivative,
    circleTangentDerivative,coordinatePartial,physicalCircle_eq_circle,add_sub_cancel_left,
    PiLp.smul_apply,smul_eq_mul,circleNormal_zero,circleNormal_one]
  simp only [(by decide : (1:Fin 2)≠0),(by decide : (0:Fin 2)≠1),ite_false,sub_zero]
  ring

end PlanarPDE.AllPathSourceRobin
