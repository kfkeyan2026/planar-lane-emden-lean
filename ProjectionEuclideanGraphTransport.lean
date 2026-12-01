import ProjectionGraphEuclideanPDE
import ProjectionGraphJacobian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

def euclideanGraphLift (ψ : ℝ → ℝ) (x : EuclideanPlane) : EuclideanPlane :=
  coordinatesToPlane (graphLift ψ (coordinatesToPlane.symm x))

def euclideanGraphFlatten (ψ : ℝ → ℝ) (x : EuclideanPlane) : EuclideanPlane :=
  coordinatesToPlane (graphFlatten ψ (coordinatesToPlane.symm x))

def euclideanLiftDerivative (a : ℝ) : EuclideanPlane →L[ℝ] EuclideanPlane :=
  coordinatesToPlane.toContinuousLinearMap.comp
    ((liftDerivative a).comp coordinatesToPlane.symm.toContinuousLinearMap)

theorem euclideanGraphLift_components (ψ : ℝ → ℝ) (x : EuclideanPlane) :
    euclideanGraphLift ψ x 0 = x 0 ∧
      euclideanGraphLift ψ x 1 = x 1+ψ (x 0) := by
  constructor <;> rfl

theorem euclideanGraphLift_inverse (ψ : ℝ → ℝ) :
    Function.LeftInverse (euclideanGraphFlatten ψ) (euclideanGraphLift ψ) ∧
      Function.RightInverse (euclideanGraphFlatten ψ) (euclideanGraphLift ψ) := by
  constructor <;> intro x <;>
    simp [euclideanGraphLift,euclideanGraphFlatten,graphFlatten_graphLift,graphLift_graphFlatten]

theorem euclideanGraphLift_contDiff {ψ : ℝ → ℝ} {n : ℕ∞ω}
    (hψ : ContDiff ℝ n ψ) : ContDiff ℝ n (euclideanGraphLift ψ) := by
  have hg : ContDiff ℝ n (graphLift ψ) :=
    contDiff_fst.prodMk (contDiff_snd.add (hψ.comp contDiff_fst))
  exact coordinatesToPlane.contDiff.comp (hg.comp coordinatesToPlane.symm.contDiff)

theorem euclideanGraphLift_hasFDerivAt {ψ : ℝ → ℝ} {x : EuclideanPlane}
    (hψ : DifferentiableAt ℝ ψ (x 0)) :
    HasFDerivAt (euclideanGraphLift ψ) (euclideanLiftDerivative (deriv ψ (x 0))) x := by
  have hg := graphLift_hasFDerivAt hψ.hasDerivAt (x 1)
  have he : coordinatesToPlane.symm x = (x 0,x 1) := rfl
  rw [←he] at hg
  exact coordinatesToPlane.toContinuousLinearMap.hasFDerivAt.comp x
    (hg.comp x coordinatesToPlane.symm.toContinuousLinearMap.hasFDerivAt)

theorem euclideanLiftDerivative_det (a : ℝ) : (euclideanLiftDerivative a).det = 1 := by
  change LinearMap.det ((coordinatesToPlane.toLinearEquiv : Coordinates →ₗ[ℝ] EuclideanPlane) ∘ₗ
    (liftDerivative a).toLinearMap ∘ₗ
    (coordinatesToPlane.toLinearEquiv.symm : EuclideanPlane →ₗ[ℝ] Coordinates)) = 1
  rw [LinearMap.det_conj]
  exact liftDerivative_det a

/-- Actual planar Lebesgue measure is preserved, including null sets and Lp norms. -/
theorem euclideanGraphLift_measurePreserving {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) : MeasurePreserving (euclideanGraphLift ψ) volume volume := by
  have hm := (euclideanGraphLift_contDiff hψ).continuous.measurable
  refine ⟨hm,?_⟩
  have hchange := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
    (μ := (volume : Measure EuclideanPlane)) MeasurableSet.univ.nullMeasurableSet
    (fun x (_ : x ∈ (Set.univ : Set EuclideanPlane)) =>
      (euclideanGraphLift_hasFDerivAt (hψ.differentiable one_ne_zero (x 0))).hasFDerivWithinAt)
    (euclideanGraphLift_inverse ψ).1.injective.injOn
  have hr : euclideanGraphLift ψ '' (Set.univ : Set EuclideanPlane) = Set.univ :=
    Set.image_univ_of_surjective (euclideanGraphLift_inverse ψ).2.surjective
  simp only [euclideanLiftDerivative_det,abs_one,ENNReal.ofReal_one,
    Measure.restrict_univ,hr] at hchange
  change Measure.map (euclideanGraphLift ψ) (volume.withDensity 1) = volume at hchange
  rwa [withDensity_one] at hchange

theorem euclideanGraphLift_restrict_measurePreserving {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {Ω : Set EuclideanPlane} (hΩ : MeasurableSet Ω) :
    MeasurePreserving (euclideanGraphLift ψ)
      (volume.restrict (euclideanGraphLift ψ ⁻¹' Ω)) (volume.restrict Ω) :=
  (euclideanGraphLift_measurePreserving hψ).restrict_preimage hΩ

end RadialPower.ProjectionBoundaryGeometry

#print axioms RadialPower.ProjectionBoundaryGeometry.euclideanGraphLift_measurePreserving
