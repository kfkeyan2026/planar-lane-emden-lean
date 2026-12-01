import ProjectionGraphJacobian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set Filter MeasureTheory Module
open scoped ContDiff ENNReal

namespace RadialPower.ProjectionBoundaryGeometry

theorem graphLift_hasFDerivWithinAt_on_measure
    {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I)
    {S : Set Coordinates} (hSI : S ⊆ graphSlab I) :
    ∀ z ∈ S, HasFDerivWithinAt (graphLift ψ)
      (liftDerivative (deriv ψ z.1)) S z := by
  intro z hz
  have hzI : z.1 ∈ I := hSI hz
  have hd : DifferentiableAt ℝ ψ z.1 :=
    ((hψ z.1 hzI).contDiffAt (hI.mem_nhds hzI)).differentiableAt
      (by norm_num : (1 : ℕ∞ω) ≠ 0)
  exact (graphLift_hasFDerivAt hd.hasDerivAt z.2).hasFDerivWithinAt

theorem graphLift_injOn_measure
    (ψ : ℝ → ℝ) (S : Set Coordinates) :
    InjOn (graphLift ψ) S := by
  intro x _ y _ hxy
  have h := congrArg (graphFlatten ψ) hxy
  simpa only [graphFlatten_graphLift] using h

theorem graphLift_measurable_image {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I)
    {S : Set Coordinates} (hS : MeasurableSet S) (hSI : S ⊆ graphSlab I) :
    MeasurableSet (graphLift ψ '' S) := by
  exact MeasureTheory.measurable_image_of_fderivWithin hS
    (graphLift_hasFDerivWithinAt_on_measure hI hψ hSI)
    (graphLift_injOn_measure ψ S)

theorem graphLift_lintegral_image {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I)
    {S : Set Coordinates} (hS : MeasurableSet S) (hSI : S ⊆ graphSlab I)
    (g : Coordinates → ℝ≥0∞) :
    (∫⁻ z in graphLift ψ '' S, g z) = ∫⁻ z in S, g (graphLift ψ z) := by
  have hchange :=
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := volume) hS
      (graphLift_hasFDerivWithinAt_on_measure hI hψ hSI)
      (graphLift_injOn_measure ψ S) g
  simpa only [liftDerivative_det, abs_one, ENNReal.ofReal_one, one_mul]
    using hchange

theorem graphLift_integrableOn_image_iff {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I)
    {S : Set Coordinates} (hS : MeasurableSet S) (hSI : S ⊆ graphSlab I)
    (g : Coordinates → ℝ) :
    IntegrableOn g (graphLift ψ '' S) ↔
      IntegrableOn (fun z => g (graphLift ψ z)) S := by
  have hchange :=
    MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (μ := volume) hS
      (graphLift_hasFDerivWithinAt_on_measure hI hψ hSI)
      (graphLift_injOn_measure ψ S) g
  simpa only [liftDerivative_det, abs_one, one_smul] using hchange

theorem graphLift_volume_image {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I)
    {S : Set Coordinates} (hS : MeasurableSet S) (hSI : S ⊆ graphSlab I) :
    volume (graphLift ψ '' S) = volume S := by
  have hchange :=
    MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
      (μ := volume) hS
      (graphLift_hasFDerivWithinAt_on_measure hI hψ hSI)
      (graphLift_injOn_measure ψ S)
  simpa [liftDerivative_det] using hchange.symm

end RadialPower.ProjectionBoundaryGeometry

#print axioms RadialPower.ProjectionBoundaryGeometry.graphLift_hasFDerivWithinAt_on_measure
#print axioms RadialPower.ProjectionBoundaryGeometry.graphLift_injOn_measure
#print axioms RadialPower.ProjectionBoundaryGeometry.graphLift_measurable_image
#print axioms RadialPower.ProjectionBoundaryGeometry.graphLift_lintegral_image
#print axioms RadialPower.ProjectionBoundaryGeometry.graphLift_integrableOn_image_iff
#print axioms RadialPower.ProjectionBoundaryGeometry.graphLift_volume_image
