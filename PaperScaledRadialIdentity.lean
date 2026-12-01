import PaperRadialTraceConvergence
import PaperCircleNonlinearVanishing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open RadialPower.ProjectedLinear RadialPower.ReducedEquations RadialPower.ReversePohozaev
open scoped Topology ContDiff
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

theorem circle_traces_const_mul {u : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (s θ : ℝ) :
    circleNormalDerivative (fun y => s*u y) x θ=s*circleNormalDerivative u x θ ∧
    circleTangentDerivative (fun y => s*u y) x θ=s*circleTangentDerivative u x θ := by
  simp only [circleNormalDerivative,circleTangentDerivative,coordinatePartial,
    fderiv_const_mul hu,smul_apply,smul_eq_mul]
  constructor <;> ring

theorem actualCrossFlux_const_mul {u v : E → ℝ} {a : E} {r : ℝ}
    (hu : ∀ θ, DifferentiableAt ℝ u (physicalCircle a r θ))
    (hv : ∀ θ, DifferentiableAt ℝ v (physicalCircle a r θ)) (s : ℝ) :
    actualCrossFlux (fun y => s*u y) (fun y => s*v y) a r=s^2*actualCrossFlux u v a r := by
  unfold actualCrossFlux
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [(circle_traces_const_mul (hu θ) s θ).1,(circle_traces_const_mul (hv θ) s θ).1,
    (circle_traces_const_mul (hu θ) s θ).2,(circle_traces_const_mul (hv θ) s θ).2]
  ring

/-- The genuine scalar Pohozaev identity for the actual original solution,
with both derivative factors scaled and the literal boundary energy retained. -/
theorem solution_scaled_radial_identity (D : Domain) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (Z : Solution D p q) (s : ℝ)
    {a : E} {r : ℝ} (hr : 0 < r) (hball : closedBall a r ⊆ D.region) :
    actualCrossFlux (fun y => s*Z.u y) (fun y => s*Z.v y) a r+
      (∫ θ in -Real.pi..Real.pi, r^2*(s^2*nonlinearEnergy p q Z.u Z.v (physicalCircle a r θ)))=
      2*s^2*(∫ x in closedBall a r, nonlinearEnergy p q Z.u Z.v x) := by
  have hx (θ : ℝ) : physicalCircle a r θ ∈ D.region := hball (by
    rw [mem_closedBall,dist_eq_norm,physicalCircle_radius a hr.le])
  have hu (θ : ℝ) : ContDiffAt ℝ 1 Z.u (physicalCircle a r θ) :=
    (Z.smooth_u _ (hx θ)).of_le (by norm_num)
  have hv (θ : ℝ) : ContDiffAt ℝ 1 Z.v (physicalCircle a r θ) :=
    (Z.smooth_v _ (hx θ)).of_le (by norm_num)
  have huc := circle_actual_traces_continuous hu
  have hvc := circle_actual_traces_continuous hv
  have hc : Continuous (fun θ => r^2*
      (circleNormalDerivative Z.u (physicalCircle a r θ) θ*circleNormalDerivative Z.v (physicalCircle a r θ) θ-
       circleTangentDerivative Z.u (physicalCircle a r θ) θ*circleTangentDerivative Z.v (physicalCircle a r θ) θ)) :=
    continuous_const.mul ((huc.1.mul hvc.1).sub (huc.2.mul hvc.2))
  have hE : Continuous (fun θ => r^2*nonlinearEnergy p q Z.u Z.v (physicalCircle a r θ)) := by
    apply continuous_const.mul
    simpa only [physicalCircle_eq_circle] using nonlinearEnergy_circle_continuous hp hq hr.le
      (fun x hx => (Z.smooth_u x (hball hx)).of_le (by norm_num))
      (fun x hx => (Z.smooth_v x (hball hx)).of_le (by norm_num))
  have hpo := actual_local_scalar_pohozaev hp hq hr
    (fun x hx => Z.smooth_u x (hball hx)) (fun x hx => Z.smooth_v x (hball hx))
    (by intro x hx; simpa only [max_eq_left (Z.positive_v x (hball hx)).le] using Z.equation_u x (hball hx))
    (by intro x hx; simpa only [max_eq_left (Z.positive_u x (hball hx)).le] using Z.equation_v x (hball hx))
  have hs := actualCrossFlux_const_mul
    (fun θ => (hu θ).differentiableAt one_ne_zero) (fun θ => (hv θ).differentiableAt one_ne_zero) s
  rw [hs]
  have he : (∫ θ in -Real.pi..Real.pi, r^2*(s^2*nonlinearEnergy p q Z.u Z.v (physicalCircle a r θ)))=
      s^2*(∫ θ in -Real.pi..Real.pi, r^2*nonlinearEnergy p q Z.u Z.v (physicalCircle a r θ)) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  rw [he,←mul_add]
  unfold actualCrossFlux
  rw [←intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hE.intervalIntegrable _ _)]
  have heq : (∫ θ in -Real.pi..Real.pi,
      r^2*(circleNormalDerivative Z.u (physicalCircle a r θ) θ*circleNormalDerivative Z.v (physicalCircle a r θ) θ-
        circleTangentDerivative Z.u (physicalCircle a r θ) θ*circleTangentDerivative Z.v (physicalCircle a r θ) θ)+
      r^2*nonlinearEnergy p q Z.u Z.v (physicalCircle a r θ))=
      2*(∫ x in closedBall a r, nonlinearEnergy p q Z.u Z.v x) := by
    convert hpo using 1
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  rw [heq]
  ring

end PlanarArxiv.Concentration
