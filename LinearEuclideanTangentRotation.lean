import LinearTangentGraphCurve
import ProjectionClassicalGlobalGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def tangentRotationFun (m : ℝ) (x : E) : E :=
  WithLp.toLp 2 ![tangentCos m*x 0-tangentSin m*x 1,
    tangentSin m*x 0+tangentCos m*x 1]

def tangentRotationInverseFun (m : ℝ) (x : E) : E :=
  WithLp.toLp 2 ![tangentCos m*x 0+tangentSin m*x 1,
    -tangentSin m*x 0+tangentCos m*x 1]

/-- The actual orthogonal rotation taking tangent coordinates back to
the original physical Euclidean graph coordinates. -/
def tangentRotation (m : ℝ) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := {
    toFun := tangentRotationFun m
    invFun := tangentRotationInverseFun m
    left_inv := by
      intro x
      have hs := tangentCos_sq_add_sin_sq m
      ext i
      fin_cases i
      · change tangentCos m*(tangentCos m*x 0-tangentSin m*x 1)+
          tangentSin m*(tangentSin m*x 0+tangentCos m*x 1)=x 0
        linear_combination (x 0)*hs
      · change -tangentSin m*(tangentCos m*x 0-tangentSin m*x 1)+
          tangentCos m*(tangentSin m*x 0+tangentCos m*x 1)=x 1
        linear_combination (x 1)*hs
    right_inv := by
      intro x
      have hs := tangentCos_sq_add_sin_sq m
      ext i
      fin_cases i
      · change tangentCos m*(tangentCos m*x 0+tangentSin m*x 1)-
          tangentSin m*(-tangentSin m*x 0+tangentCos m*x 1)=x 0
        linear_combination (x 0)*hs
      · change tangentSin m*(tangentCos m*x 0+tangentSin m*x 1)+
          tangentCos m*(-tangentSin m*x 0+tangentCos m*x 1)=x 1
        linear_combination (x 1)*hs
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [tangentRotationFun] <;> ring
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp [tangentRotationFun] <;> ring }
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    change (tangentCos m*x 0-tangentSin m*x 1)^2+
      (tangentSin m*x 0+tangentCos m*x 1)^2=(x 0)^2+(x 1)^2
    linear_combination ((x 0)^2+(x 1)^2)*(tangentCos_sq_add_sin_sq m)

theorem tangentRotation_zero_coordinate (m : ℝ) (x : E) :
    tangentRotation m x 0 = tangentCos m*x 0-tangentSin m*x 1 := rfl

theorem tangentRotation_one_coordinate (m : ℝ) (x : E) :
    tangentRotation m x 1 = tangentSin m*x 0+tangentCos m*x 1 := rfl

/-- Exact composition with the original oriented chart, including its
translation to the actual boundary point. -/
theorem tangentRotation_chart_comp (e : E ≃ₗᵢ[ℝ] E) (a b : E) (m : ℝ) (z : E) :
    Rigid.chart ((tangentRotation m).trans e) (Rigid.chart e a b) z =
      Rigid.chart e a (tangentRotation m z+b) := by
  simp only [Rigid.chart_apply,LinearIsometryEquiv.trans_apply,map_add]
  abel

theorem tangentRotation_graph_coordinates (ψ : ℝ → ℝ) (c : ℝ) (z : E) :
    (tangentRotation (deriv ψ c) z + euclideanGraphLift ψ (coordinatesToPlane (c,0))) 0 =
      c+tangentCos (deriv ψ c)*z 0-tangentSin (deriv ψ c)*z 1 ∧
    (tangentRotation (deriv ψ c) z + euclideanGraphLift ψ (coordinatesToPlane (c,0))) 1 =
      ψ c+tangentSin (deriv ψ c)*z 0+tangentCos (deriv ψ c)*z 1 := by
  constructor
  · change tangentCos (deriv ψ c)*z 0-tangentSin (deriv ψ c)*z 1+c = _
    ring
  · change tangentSin (deriv ψ c)*z 0+tangentCos (deriv ψ c)*z 1+(0+ψ c) = _
    ring

end RadialPower.ProjectedLinear
