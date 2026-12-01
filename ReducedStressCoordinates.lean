import ReducedLocalPohozaev
import ReducedCircleFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff BigOperators RealInnerProductSpace
namespace RadialPower.ReducedEquations
open ProjectedLinear ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem smoothGradField_coordinate (u : E → ℝ) (x : E) (i : Fin 2) :
    DeGiorgi.smoothGradField u x i = coordinatePartial u i x := rfl

theorem crossStress_smoothGradField_coordinate (u v : E → ℝ) (x n : E) (i : Fin 2) :
    crossStress (DeGiorgi.smoothGradField u x) (DeGiorgi.smoothGradField v x) n i =
      ∑ j : Fin 2,coordinateCrossStress u v i j x*n j := by
  unfold crossStress coordinateCrossStress
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
    PiLp.inner_apply,RCLike.inner_apply,conj_trivial,smoothGradField_coordinate,
    Fin.sum_univ_two]
  fin_cases i <;> simp <;> ring

theorem circleNormal_zero (θ : ℝ) : circleNormal θ 0 = Real.cos θ := rfl
theorem circleNormal_one (θ : ℝ) : circleNormal θ 1 = Real.sin θ := rfl

theorem physicalNormal_eq_circleNormal (θ : ℝ) : physicalNormal θ = circleNormal θ := by
  ext i
  fin_cases i <;> simp [physicalNormal,circleNormal,complexPlaneIsometry,
    coordinatesToPlane,Complex.polarCoord_symm_apply]
  · rw [← Complex.ofReal_cos]
    rfl
  · rw [← Complex.ofReal_sin]
    rfl

theorem physicalCircle_eq_circle (ξ : E) (R θ : ℝ) :
    physicalCircle ξ R θ = ξ+R • circleNormal θ := by
  ext i
  fin_cases i <;> simp [physicalCircle,physicalComplexChart,circleNormal,complexPlaneIsometry,
    coordinatesToPlane,Complex.polarCoord_symm_apply]
  · left
    rw [← Complex.ofReal_cos]
    rfl
  · left
    rw [← Complex.ofReal_sin]
    rfl

theorem nonlinearStress_normal_coordinate (p q : ℝ) (u v : E → ℝ)
    (x : E) (θ : ℝ) (i : Fin 2) :
    nonlinearStress p q u v i 0 x*Real.cos θ+
        nonlinearStress p q u v i 1 x*Real.sin θ =
      (crossStress (DeGiorgi.smoothGradField u x) (DeGiorgi.smoothGradField v x)
          (circleNormal θ)+nonlinearEnergy p q u v x • circleNormal θ) i := by
  rw [PiLp.add_apply,crossStress_smoothGradField_coordinate]
  simp only [Fin.sum_univ_two,circleNormal_zero,circleNormal_one,PiLp.smul_apply,
    smul_eq_mul,nonlinearStress]
  fin_cases i <;> simp [circleNormal_zero,circleNormal_one] <;> ring

end RadialPower.ReducedEquations
