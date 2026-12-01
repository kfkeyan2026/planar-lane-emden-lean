import ProjectionGraphEuclideanPDE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RadialPower.ProjectionBoundaryGeometry

def coordinateGradient (v : Coordinates → ℝ) (z : Coordinates) : Coordinates :=
  (fderiv ℝ v z (1,0),fderiv ℝ v z (0,1))

/-- The actual divergence-form flux A grad(v), in Cartesian components. -/
def graphFlux (ψ : ℝ → ℝ) (v : Coordinates → ℝ) (z : Coordinates) : Coordinates :=
  ((coordinateGradient v z).1-deriv ψ z.1*(coordinateGradient v z).2,
    -deriv ψ z.1*(coordinateGradient v z).1+
      (1+(deriv ψ z.1)^2)*(coordinateGradient v z).2)

def coordinateDivergence (F : Coordinates → Coordinates) (z : Coordinates) : ℝ :=
  (fderiv ℝ F z (1,0)).1+(fderiv ℝ F z (0,1)).2

theorem graphFlux_matrix (ψ : ℝ → ℝ) (v : Coordinates → ℝ) (z : Coordinates) :
    ![(graphFlux ψ v z).1,(graphFlux ψ v z).2] =
      (graphCoefficient (deriv ψ z.1)).mulVec
        ![(coordinateGradient v z).1,(coordinateGradient v z).2] := by
  ext i
  fin_cases i <;> simp [graphCoefficient,graphFlux,Matrix.mulVec]
  ring

/-- The drift term is exactly the derivative of the actual graph coefficient matrix. -/
theorem graphFlux_divergence {ψ : ℝ → ℝ} {v : Coordinates → ℝ} {z : Coordinates}
    (hψ : ContDiffAt ℝ 2 ψ z.1) (hv : ContDiffAt ℝ 2 v z) :
    coordinateDivergence (graphFlux ψ v) z = graphNondivergence ψ v z := by
  have hdv := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp1 : DifferentiableAt ℝ (fun y => fderiv ℝ v y ((1,0) : Coordinates)) z :=
    hdv.clm_apply (differentiableAt_const _)
  have hp2 : DifferentiableAt ℝ (fun y => fderiv ℝ v y ((0,1) : Coordinates)) z :=
    hdv.clm_apply (differentiableAt_const _)
  have ha : HasFDerivAt (fun y : Coordinates => deriv ψ y.1)
      (deriv (deriv ψ) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have h := (hψ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    convert! h.hasDerivAt.hasFDerivAt.comp z
      (hasFDerivAt_fst : HasFDerivAt (Prod.fst : Coordinates → ℝ)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) z) using 1
    apply ContinuousLinearMap.ext
    intro y
    simp [mul_comm]
  have hF := (hp1.hasFDerivAt.sub (ha.mul hp2.hasFDerivAt)).prodMk
    ((ha.neg.mul hp1.hasFDerivAt).add
      (((hasFDerivAt_const (1 : ℝ) z).add (ha.pow 2)).mul hp2.hasFDerivAt))
  have hF' : HasFDerivAt (graphFlux ψ v) _ z := hF
  have he1 := second_fderiv_apply_const hv ((1,0) : Coordinates) ((0,1) : Coordinates)
  have he2 := second_fderiv_apply_const hv ((0,1) : Coordinates) ((1,0) : Coordinates)
  have he11 := second_fderiv_apply_const hv ((1,0) : Coordinates) ((1,0) : Coordinates)
  have he22 := second_fderiv_apply_const hv ((0,1) : Coordinates) ((0,1) : Coordinates)
  have hsymm := hv.isSymmSndFDerivAt (by norm_num) ((0,1) : Coordinates) ((1,0) : Coordinates)
  unfold coordinateDivergence graphNondivergence
  rw [hF'.fderiv]
  simp
  rw [he1,he2,he11,he22,hsymm]
  ring

theorem euclidean_harmonic_graph_divergence {ψ : ℝ → ℝ} {u : EuclideanPlane → ℝ}
    {z : Coordinates} (hψ : ContDiffAt ℝ 2 ψ z.1)
    (hu : InnerProductSpace.HarmonicAt u (coordinatesToPlane (graphLift ψ z))) :
    coordinateDivergence (graphFlux ψ ((u ∘ coordinatesToPlane) ∘ graphLift ψ)) z = 0 := by
  rw [graphFlux_divergence hψ
    ((hu.1.comp _ coordinatesToPlane.contDiff.contDiffAt).comp _ (graphLift_contDiffAt_two hψ))]
  exact euclidean_harmonic_graph_pullback hψ hu

end RadialPower.ProjectionBoundaryGeometry
