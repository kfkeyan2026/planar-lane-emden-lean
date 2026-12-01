import ProjectionGraphCoefficientOperator
import ProjectionGraphSlopeLipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal InnerProductSpace
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

def graphCoefficientField (χ : ℝ → ℝ) (x : CoefficientPlane) :
    CoefficientPlane →L[ℝ] CoefficientPlane := graphCoefficientCLM (deriv χ (x 0))

theorem graphCoefficientField_lipschitz {χ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t, |deriv χ t| ≤ K) {L : ℝ≥0} (hL : LipschitzWith L (deriv χ)) :
    LipschitzWith (Real.toNNReal ((‖coefficientCross‖ + 2*K*‖coefficientVertical‖)*(L : ℝ)))
      (graphCoefficientField χ) := by
  let C : ℝ := ‖coefficientCross‖ + 2*K*‖coefficientVertical‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hxy : |x 0-y 0| ≤ ‖x-y‖ := by
    simpa only [Real.norm_eq_abs,PiLp.sub_apply] using (PiLp.norm_apply_le (x-y) (0 : Fin 2))
  have hd : |deriv χ (x 0)-deriv χ (y 0)| ≤ (L : ℝ)*|x 0-y 0| := by
    simpa only [Real.dist_eq] using hL.dist_le_mul (x 0) (y 0)
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (mul_nonneg hC L.coe_nonneg)]
  calc
    ‖graphCoefficientField χ x-graphCoefficientField χ y‖ ≤
        C*|deriv χ (x 0)-deriv χ (y 0)| :=
      graphCoefficientCLM_difference_bound hK (hbound (x 0)) (hbound (y 0))
    _ ≤ C*((L : ℝ)*|x 0-y 0|) := mul_le_mul_of_nonneg_left hd hC
    _ ≤ C*((L : ℝ)*‖x-y‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hxy L.coe_nonneg) hC
    _ = (C*(L : ℝ))*‖x-y‖ := by ring

/-- Actual finite C2 compact graph coefficients satisfy all three analytic
coefficient hypotheses required by the differentiated weak-PDE energy estimate. -/
theorem compact_C2_graph_coefficient_bounds {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ L : ℝ≥0, ∃ lam : ℝ, 0 < lam ∧
      (∀ x, ‖graphCoefficientField χ x‖ ≤ M) ∧ LipschitzWith L (graphCoefficientField χ) ∧
      ∀ x (v : CoefficientPlane), lam*‖v‖^2 ≤ ⟪graphCoefficientField χ x v,v⟫_ℝ := by
  obtain ⟨K,hK,hbound,L,hL⟩ := compact_C2_graph_slope_control hχ hc
  refine ⟨‖ContinuousLinearMap.id ℝ CoefficientPlane‖+K*‖coefficientCross‖+
    K^2*‖coefficientVertical‖,by positivity,
    Real.toNNReal ((‖coefficientCross‖+2*K*‖coefficientVertical‖)*(L : ℝ)),
    1/(2*(1+K^2)),by positivity,?_,graphCoefficientField_lipschitz hK hbound hL,?_⟩
  · intro x
    exact graphCoefficientCLM_bound hK (hbound (x 0))
  · intro x v
    exact graphCoefficientCLM_coercive hK (hbound (x 0)) v

/-- Local finite-C4 boundary data produce a genuine coefficient field with
finite boundedness, Lipschitz and strictly positive ellipticity constants. -/
theorem finite_C4_graph_coefficient_extension {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I) {c : ℝ} (hc : c ∈ I) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ I ∧ ∃ χ : ℝ → ℝ,
      ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧ EqOn χ ψ (Metric.ball c r) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∃ L : ℝ≥0, ∃ lam : ℝ, 0 < lam ∧
        (∀ x, ‖graphCoefficientField χ x‖ ≤ M) ∧ LipschitzWith L (graphCoefficientField χ) ∧
        ∀ x (v : CoefficientPlane), lam*‖v‖^2 ≤ ⟪graphCoefficientField χ x v,v⟫_ℝ := by
  obtain ⟨r,hr,hrI,χ,hχ,hcompact,heq,_⟩ := finite_C4_graph_lipschitz_extension hI hψ hc
  exact ⟨r,hr,hrI,χ,hχ,hcompact,heq,compact_C2_graph_coefficient_bounds
    (hχ.of_le (by norm_num)) hcompact⟩

#print axioms graphCoefficientField_lipschitz
#print axioms compact_C2_graph_coefficient_bounds
#print axioms finite_C4_graph_coefficient_extension
end RadialPower.ProjectionBoundaryGeometry
