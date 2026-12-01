import ProjectionEuclideanGraphTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

theorem euclideanLiftDerivative_axes (a : ℝ) :
    euclideanLiftDerivative a (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1+a • EuclideanSpace.single 1 1 ∧
    euclideanLiftDerivative a (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [euclideanLiftDerivative,coordinatesToPlane,liftDerivative]

/-- The actual two classical partials of precomposition by the Euclidean graph chart. -/
theorem euclideanGraphLift_fderiv_partials {ψ : ℝ → ℝ} {v : EuclideanPlane → ℝ}
    {x : EuclideanPlane} (hψ : DifferentiableAt ℝ ψ (x 0))
    (hv : DifferentiableAt ℝ v (euclideanGraphLift ψ x)) :
    fderiv ℝ (v ∘ euclideanGraphLift ψ) x (EuclideanSpace.single 0 1) =
      fderiv ℝ v (euclideanGraphLift ψ x) (EuclideanSpace.single 0 1) +
      deriv ψ (x 0)*fderiv ℝ v (euclideanGraphLift ψ x) (EuclideanSpace.single 1 1) ∧
    fderiv ℝ (v ∘ euclideanGraphLift ψ) x (EuclideanSpace.single 1 1) =
      fderiv ℝ v (euclideanGraphLift ψ x) (EuclideanSpace.single 1 1) := by
  have hh := (hv.hasFDerivAt.comp x (euclideanGraphLift_hasFDerivAt hψ)).fderiv
  rw [hh]
  simp only [ContinuousLinearMap.comp_apply,(euclideanLiftDerivative_axes _).1,
    (euclideanLiftDerivative_axes _).2,map_add,map_smul,smul_eq_mul]
  exact ⟨trivial,trivial⟩

def euclideanPullbackGradient (ψ : ℝ → ℝ) (G : EuclideanPlane → EuclideanPlane)
    (x : EuclideanPlane) : EuclideanPlane :=
  WithLp.toLp 2 ![G (euclideanGraphLift ψ x) 0 +
    deriv ψ (x 0)*G (euclideanGraphLift ψ x) 1,G (euclideanGraphLift ψ x) 1]

theorem euclideanPullbackGradient_components (ψ : ℝ → ℝ)
    (G : EuclideanPlane → EuclideanPlane) (x : EuclideanPlane) :
    euclideanPullbackGradient ψ G x 0 = G (euclideanGraphLift ψ x) 0+
      deriv ψ (x 0)*G (euclideanGraphLift ψ x) 1 ∧
    euclideanPullbackGradient ψ G x 1 = G (euclideanGraphLift ψ x) 1 := by
  constructor <;> rfl

end RadialPower.ProjectionBoundaryGeometry
