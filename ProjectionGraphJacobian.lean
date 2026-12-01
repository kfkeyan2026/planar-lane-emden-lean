import ProjectionGraphFlattening
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set Filter MeasureTheory Module
open scoped ContDiff

namespace RadialPower.ProjectionBoundaryGeometry

theorem liftDerivative_det (a : ℝ) : (liftDerivative a).det = 1 := by
  have hm :
      LinearMap.toMatrix (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)
        (liftDerivative a).toLinearMap =
        !![1, 0; a, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Basis.finTwoProd_zero,
        Basis.finTwoProd_one, Basis.coe_finTwoProd_repr, liftDerivative]
  change (liftDerivative a).toLinearMap.det = 1
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), hm]
  simp [Matrix.det_fin_two]

theorem graphLift_integral_image {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I)
    {S : Set Coordinates} (hS : MeasurableSet S) (hSI : S ⊆ graphSlab I)
    (g : Coordinates → ℝ) :
    (∫ z in graphLift ψ '' S, g z) = ∫ z in S, g (graphLift ψ z) := by
  have hf' : ∀ z ∈ S,
      HasFDerivWithinAt (graphLift ψ)
        (liftDerivative (deriv ψ z.1)) S z := by
    intro z hz
    have hzI : z.1 ∈ I := hSI hz
    have hd : DifferentiableAt ℝ ψ z.1 :=
      ((hψ z.1 hzI).contDiffAt (hI.mem_nhds hzI)).differentiableAt
        (by norm_num : (1 : ℕ∞ω) ≠ 0)
    exact (graphLift_hasFDerivAt hd.hasDerivAt z.2).hasFDerivWithinAt
  have hf : InjOn (graphLift ψ) S := by
    intro x _ y _ hxy
    have h := congrArg (graphFlatten ψ) hxy
    simpa only [graphFlatten_graphLift] using h
  have hchange :=
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := volume) hS hf' hf g
  simpa only [liftDerivative_det, abs_one, one_smul] using hchange

end RadialPower.ProjectionBoundaryGeometry

#print axioms RadialPower.ProjectionBoundaryGeometry.liftDerivative_det
#print axioms RadialPower.ProjectionBoundaryGeometry.graphLift_integral_image
