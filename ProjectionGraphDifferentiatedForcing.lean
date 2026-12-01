import ProjectionBoundedC1SobolevMultiplier
import ProjectionGraphCoefficientField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem graphCoefficientLine_hasDerivAt {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (t : ℝ) :
    HasDerivAt (fun s => graphCoefficientCLM (deriv χ s))
      (-(deriv (deriv χ) t) • coefficientCross +
        (2*deriv χ t*deriv (deriv χ) t) • coefficientVertical) t := by
  have hd : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  have h := ((hd.differentiable one_ne_zero) t).hasDerivAt
  convert! ((hasDerivAt_const t (ContinuousLinearMap.id ℝ E)).sub
    (h.smul_const coefficientCross)).add ((h.pow 2).smul_const coefficientVertical) using 1
  simp
  ext v i
  simp

theorem graphCoefficientField_partial_zero {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (x : E) :
    (fderiv ℝ (graphCoefficientField χ) x) (EuclideanSpace.single 0 1) =
      -(deriv (deriv χ) (x 0)) • coefficientCross +
        (2*deriv χ (x 0)*deriv (deriv χ) (x 0)) • coefficientVertical := by
  have h := (graphCoefficientLine_hasDerivAt hχ (x 0)).hasFDerivAt.comp x
    (EuclideanSpace.proj 0 : E →L[ℝ] ℝ).hasFDerivAt
  have h' : HasFDerivAt (graphCoefficientField χ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-(deriv (deriv χ) (x 0)) • coefficientCross +
          (2*deriv χ (x 0)*deriv (deriv χ) (x 0)) • coefficientVertical) |>.comp
            (EuclideanSpace.proj 0 : E →L[ℝ] ℝ)) x := by
    convert! h using 1
  rw [h'.fderiv]
  simp

/-- The genuine negative tangential derivative of the graph matrix applied
to an arbitrary vector, in literal coordinates. -/
theorem graphCoefficientField_negative_partial_coordinates {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (x v : E) :
    -((fderiv ℝ (graphCoefficientField χ) x) (EuclideanSpace.single 0 1)) v =
      WithLp.toLp 2 ![deriv (deriv χ) (x 0)*v 1,
        deriv (deriv χ) (x 0)*v 0-2*deriv χ (x 0)*deriv (deriv χ) (x 0)*v 1] := by
  rw [graphCoefficientField_partial_zero hχ]
  ext i
  fin_cases i <;> simp [coefficientCross,coefficientVertical,coefficientRankOne_apply]
  all_goals ring

/-- The actual commutator forcing -D0(A) grad(u) has W12 components whenever
the original gradient does. All multiplier bounds follow from finite C3
compact graph data, without ambient compactness of the lifted coefficient. -/
theorem graph_tangential_commutator_memW12 {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) (hc : HasCompactSupport χ)
    {G : E → E} (hG : ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => G x j) Ω) :
    ∀ j : Fin 2, DeGiorgi.MemW1p 2
      (fun x => (-((fderiv ℝ (graphCoefficientField χ) x)
        (EuclideanSpace.single 0 1)) (G x)) j) Ω := by
  have ha2 : ContDiff ℝ 2 (deriv χ) := hχ.deriv'
  have hb1 : ContDiff ℝ 1 (deriv (deriv χ)) := ha2.deriv'
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  let wbV := coordinateCompactC1MultiplyWitness hΩ (hG 1).someWitness hb1 hc.deriv.deriv 0
  let wbU := coordinateCompactC1MultiplyWitness hΩ (hG 0).someWitness hb1 hc.deriv.deriv 0
  let wabV := coordinateCompactC1MultiplyWitness hΩ wbV (ha2.of_le (by norm_num)) hc.deriv 0
  intro j
  simp_rw [graphCoefficientField_negative_partial_coordinates hχ2]
  fin_cases j
  · exact wbV.memW1p
  · convert! (wbU.add (wabV.smul (-2))).memW1p using 1
    funext x
    change deriv (deriv χ) (x 0)*G x 0-2*deriv χ (x 0)*deriv (deriv χ) (x 0)*G x 1 =
      deriv (deriv χ) (x 0)*G x 0+(-2)*(deriv χ (x 0)*(deriv (deriv χ) (x 0)*G x 1))
    ring

end RadialPower.ProjectionBoundaryRegularity
