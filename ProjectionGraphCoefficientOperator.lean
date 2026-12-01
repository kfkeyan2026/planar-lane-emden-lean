import ProjectionGraphEllipticity
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace Matrix

namespace RadialPower.ProjectionBoundaryGeometry

abbrev CoefficientPlane := EuclideanSpace ℝ (Fin 2)

def coefficientRankOne (i j : Fin 2) :
    CoefficientPlane →L[ℝ] CoefficientPlane :=
  (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).smulRight
    (EuclideanSpace.single i (1 : ℝ))

def coefficientCross : CoefficientPlane →L[ℝ] CoefficientPlane :=
  coefficientRankOne 0 1 + coefficientRankOne 1 0

def coefficientVertical : CoefficientPlane →L[ℝ] CoefficientPlane :=
  coefficientRankOne 1 1

def graphCoefficientCLM (a : ℝ) :
    CoefficientPlane →L[ℝ] CoefficientPlane :=
  ContinuousLinearMap.id ℝ CoefficientPlane -
    a • coefficientCross + a ^ 2 • coefficientVertical

theorem coefficientPlane_decomposition (v : CoefficientPlane) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

theorem coefficientPlane_inner (v w : CoefficientPlane) :
    ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  conv_lhs =>
    rw [coefficientPlane_decomposition w]
  simp [inner_add_right, inner_smul_right,
    EuclideanSpace.inner_single_right]
  ring

theorem coefficientPlane_norm_sq (v : CoefficientPlane) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, coefficientPlane_inner]
  ring

theorem coefficientRankOne_apply (i j : Fin 2) (v : CoefficientPlane) :
    coefficientRankOne i j v =
      v j • EuclideanSpace.single i (1 : ℝ) := by
  simp [coefficientRankOne, EuclideanSpace.inner_single_left]

theorem graphCoefficientCLM_coordinates (a : ℝ) (v : CoefficientPlane) :
    (graphCoefficientCLM a v) 0 = v 0 - a * v 1 ∧
    (graphCoefficientCLM a v) 1 = -a * v 0 + (1 + a ^ 2) * v 1 := by
  constructor <;>
    simp [graphCoefficientCLM, coefficientCross, coefficientVertical,
      coefficientRankOne_apply]
  all_goals ring

theorem graphCoefficientCLM_matrix
    (a : ℝ) (v : CoefficientPlane) (i : Fin 2) :
    (graphCoefficientCLM a v) i =
      ((graphCoefficient a).mulVec (fun j => v j)) i := by
  obtain ⟨h₀, h₁⟩ := graphCoefficientCLM_coordinates a v
  fin_cases i
  · change (graphCoefficientCLM a v) (0 : Fin 2) =
      ((graphCoefficient a).mulVec (fun j => v j)) (0 : Fin 2)
    rw [h₀]
    simp [graphCoefficient, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg]
  · change (graphCoefficientCLM a v) (1 : Fin 2) =
      ((graphCoefficient a).mulVec (fun j => v j)) (1 : Fin 2)
    rw [h₁]
    simp [graphCoefficient, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem graphCoefficientCLM_bound {K a : ℝ}
    (hK : 0 ≤ K) (ha : |a| ≤ K) :
    ‖graphCoefficientCLM a‖ ≤
      ‖ContinuousLinearMap.id ℝ CoefficientPlane‖ +
        K * ‖coefficientCross‖ + K ^ 2 * ‖coefficientVertical‖ := by
  have ha₂ : a ^ 2 ≤ K ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg a) hK).mpr ha
  calc
    ‖graphCoefficientCLM a‖ ≤
        ‖ContinuousLinearMap.id ℝ CoefficientPlane - a • coefficientCross‖ +
          ‖a ^ 2 • coefficientVertical‖ := by
      exact norm_add_le _ _
    _ ≤ (‖ContinuousLinearMap.id ℝ CoefficientPlane‖ +
          ‖a • coefficientCross‖) + ‖a ^ 2 • coefficientVertical‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ = ‖ContinuousLinearMap.id ℝ CoefficientPlane‖ +
          |a| * ‖coefficientCross‖ + a ^ 2 * ‖coefficientVertical‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg a)]
    _ ≤ ‖ContinuousLinearMap.id ℝ CoefficientPlane‖ +
          K * ‖coefficientCross‖ + K ^ 2 * ‖coefficientVertical‖ := by
      gcongr

theorem graphCoefficientCLM_difference (a b : ℝ) :
    graphCoefficientCLM a - graphCoefficientCLM b =
      -(a - b) • coefficientCross +
        (a ^ 2 - b ^ 2) • coefficientVertical := by
  apply ContinuousLinearMap.ext
  intro v
  ext i
  fin_cases i <;>
    simp [graphCoefficientCLM, coefficientCross, coefficientVertical,
      coefficientRankOne_apply] <;> ring

theorem graphCoefficientCLM_difference_bound {K a b : ℝ}
    (_hK : 0 ≤ K) (ha : |a| ≤ K) (hb : |b| ≤ K) :
    ‖graphCoefficientCLM a - graphCoefficientCLM b‖ ≤
      (‖coefficientCross‖ + 2 * K * ‖coefficientVertical‖) * |a - b| := by
  have hab : |a + b| ≤ 2 * K := by
    calc
      |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ K + K := add_le_add ha hb
      _ = 2 * K := by ring
  have hsq : |a ^ 2 - b ^ 2| = |a - b| * |a + b| := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
  rw [graphCoefficientCLM_difference]
  calc
    ‖-(a - b) • coefficientCross +
        (a ^ 2 - b ^ 2) • coefficientVertical‖ ≤
        ‖-(a - b) • coefficientCross‖ +
          ‖(a ^ 2 - b ^ 2) • coefficientVertical‖ :=
      norm_add_le _ _
    _ = |a - b| * ‖coefficientCross‖ +
          (|a - b| * |a + b|) * ‖coefficientVertical‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_neg, hsq]
    _ ≤ |a - b| * ‖coefficientCross‖ +
          (|a - b| * (2 * K)) * ‖coefficientVertical‖ := by
      gcongr
    _ = (‖coefficientCross‖ + 2 * K * ‖coefficientVertical‖) *
          |a - b| := by
      ring

theorem graphCoefficientCLM_inner_energy (a : ℝ) (v : CoefficientPlane) :
    ⟪graphCoefficientCLM a v, v⟫_ℝ =
      (graphCovector a (v 0, v 1)).1 ^ 2 +
        (graphCovector a (v 0, v 1)).2 ^ 2 := by
  rw [coefficientPlane_inner]
  obtain ⟨h₀, h₁⟩ := graphCoefficientCLM_coordinates a v
  rw [h₀, h₁]
  simp only [graphCovector]
  ring

theorem graphCoefficientCLM_coercive {K a : ℝ}
    (hK : 0 ≤ K) (ha : |a| ≤ K) (v : CoefficientPlane) :
    (1 / (2 * (1 + K ^ 2))) * ‖v‖ ^ 2 ≤
      ⟪graphCoefficientCLM a v, v⟫_ℝ := by
  rw [coefficientPlane_norm_sq, graphCoefficientCLM_inner_energy]
  exact (graphCoefficient_uniform_ellipticity hK ha (v 0, v 1)).1

#print axioms coefficientPlane_decomposition
#print axioms coefficientPlane_inner
#print axioms coefficientPlane_norm_sq
#print axioms coefficientRankOne_apply
#print axioms graphCoefficientCLM_coordinates
#print axioms graphCoefficientCLM_matrix
#print axioms graphCoefficientCLM_bound
#print axioms graphCoefficientCLM_difference
#print axioms graphCoefficientCLM_difference_bound
#print axioms graphCoefficientCLM_inner_energy
#print axioms graphCoefficientCLM_coercive

end RadialPower.ProjectionBoundaryGeometry
