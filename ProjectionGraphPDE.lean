import ProjectionGraphSecondDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RadialPower.ProjectionBoundaryGeometry

/-- The actual Cartesian Hessian trace. A separate Euclidean-plane interface identifies this
with Mathlib's Laplacian after the standard coordinate identification. -/
def coordinateLaplacian (u : Coordinates → ℝ) (z : Coordinates) : ℝ :=
  fderiv ℝ (fderiv ℝ u) z (1,0) (1,0) + fderiv ℝ (fderiv ℝ u) z (0,1) (0,1)

def graphNondivergence (ψ : ℝ → ℝ) (v : Coordinates → ℝ) (z : Coordinates) : ℝ :=
  fderiv ℝ (fderiv ℝ v) z (1,0) (1,0) -
    2*deriv ψ z.1*fderiv ℝ (fderiv ℝ v) z (1,0) (0,1) +
    (1+(deriv ψ z.1)^2)*fderiv ℝ (fderiv ℝ v) z (0,1) (0,1) -
    deriv (deriv ψ) z.1*fderiv ℝ v z (0,1)

theorem shear_hessian_trace_algebra (B : Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ)
    (a : ℝ) (hB : B (0,1) (1,0) = B (1,0) (0,1)) :
    B (1,a) (1,a)-2*a*B (1,a) (0,1)+(1+a^2)*B (0,1) (0,1) =
      B (1,0) (1,0)+B (0,1) (0,1) := by
  have he : ((1,a) : Coordinates) = (1,0) + a • ((0,1) : Coordinates) := by ext <;> simp
  rw [he]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hB]
  ring

/-- A true C2 scalar function satisfies the transformed equation because of the actual
chain rule. No variable-coefficient equation is assumed. -/
theorem graphNondivergence_comp_graphLift {ψ : ℝ → ℝ} {u : Coordinates → ℝ}
    {z : Coordinates} (hψ : ContDiffAt ℝ 2 ψ z.1)
    (hu : ContDiffAt ℝ 2 u (graphLift ψ z)) :
    graphNondivergence ψ (u ∘ graphLift ψ) z = coordinateLaplacian u (graphLift ψ z) := by
  have hsymm := hu.isSymmSndFDerivAt (by norm_num)
  have ht := shear_hessian_trace_algebra (fderiv ℝ (fderiv ℝ u) (graphLift ψ z))
    (deriv ψ z.1) (hsymm (0,1) (1,0))
  have hfirst := fderiv_comp z (hu.differentiableAt (by norm_num))
    ((graphLift_contDiffAt_two hψ).differentiableAt (by norm_num))
  rw [(graphLift_hasFDerivAt (hψ.differentiableAt (by norm_num)).hasDerivAt z.2).fderiv]
    at hfirst
  unfold graphNondivergence coordinateLaplacian
  rw [graphLift_composed_hessian hψ hu, graphLift_composed_hessian hψ hu,
    graphLift_composed_hessian hψ hu, hfirst]
  simp [liftDerivative]
  have he : ((0,deriv (deriv ψ) z.1) : Coordinates) = deriv (deriv ψ) z.1 • ((0,1) : Coordinates) := by
    ext <;> simp
  rw [he, map_smul]
  simp only [smul_eq_mul]
  have hz : fderiv ℝ u (graphLift ψ z) ((0,0) : Coordinates) = 0 := map_zero _
  rw [hz]
  linarith

theorem harmonic_graph_pullback {ψ : ℝ → ℝ} {u : Coordinates → ℝ}
    {z : Coordinates} (hψ : ContDiffAt ℝ 2 ψ z.1)
    (hu : ContDiffAt ℝ 2 u (graphLift ψ z))
    (hΔ : coordinateLaplacian u (graphLift ψ z) = 0) :
    graphNondivergence ψ (u ∘ graphLift ψ) z = 0 := by
  rw [graphNondivergence_comp_graphLift hψ hu, hΔ]

end RadialPower.ProjectionBoundaryGeometry
