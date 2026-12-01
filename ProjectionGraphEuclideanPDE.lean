import ProjectionGraphPDE
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff Topology

namespace RadialPower.ProjectionBoundaryGeometry

abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

/-- The standard identification, retaining the actual Euclidean norm/Laplacian on the target. -/
def coordinatesToPlane : Coordinates ≃L[ℝ] EuclideanPlane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

theorem coordinatesToPlane_axes :
    coordinatesToPlane (1,0) = EuclideanSpace.single 0 1 ∧
    coordinatesToPlane (0,1) = EuclideanSpace.single 1 1 := by
  constructor <;> ext i <;> fin_cases i <;> rfl

theorem coordinates_hessian {u : EuclideanPlane → ℝ} {z : Coordinates}
    (hu : ContDiffAt ℝ 2 u (coordinatesToPlane z)) (v w : Coordinates) :
    fderiv ℝ (fderiv ℝ (u ∘ coordinatesToPlane)) z v w =
      fderiv ℝ (fderiv ℝ u) (coordinatesToPlane z) (coordinatesToPlane v) (coordinatesToPlane w) := by
  have he : fderiv ℝ coordinatesToPlane = fun _ => coordinatesToPlane.toContinuousLinearMap := by
    funext x
    exact coordinatesToPlane.toContinuousLinearMap.fderiv
  rw [second_fderiv_comp coordinatesToPlane.contDiff.contDiffAt hu, he]
  simp

/-- The Cartesian trace used in the graph proof equals the real Euclidean Laplacian. -/
theorem coordinateLaplacian_eq_euclidean {u : EuclideanPlane → ℝ} {z : Coordinates}
    (hu : ContDiffAt ℝ 2 u (coordinatesToPlane z)) :
    coordinateLaplacian (u ∘ coordinatesToPlane) z = Laplacian.laplacian u (coordinatesToPlane z) := by
  unfold coordinateLaplacian
  rw [coordinates_hessian hu, coordinates_hessian hu,
    coordinatesToPlane_axes.1, coordinatesToPlane_axes.2,
    laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- Actual classical harmonic functions on the Euclidean plane satisfy the true flattened
variable-coefficient equation, including the second graph derivative drift. -/
theorem euclidean_harmonic_graph_pullback {ψ : ℝ → ℝ} {u : EuclideanPlane → ℝ}
    {z : Coordinates} (hψ : ContDiffAt ℝ 2 ψ z.1)
    (hu : HarmonicAt u (coordinatesToPlane (graphLift ψ z))) :
    graphNondivergence ψ ((u ∘ coordinatesToPlane) ∘ graphLift ψ) z = 0 := by
  rw [graphNondivergence_comp_graphLift hψ
    (hu.1.comp _ coordinatesToPlane.contDiff.contDiffAt),
    coordinateLaplacian_eq_euclidean hu.1]
  exact hu.2.self_of_nhds

end RadialPower.ProjectionBoundaryGeometry
