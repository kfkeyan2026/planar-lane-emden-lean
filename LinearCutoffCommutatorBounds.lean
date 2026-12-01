import LinearCutoffAdjointTesting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set MeasureTheory InnerProductSpace
noncomputable section
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem cutoffCommutator_bound (χ T : E → ℝ) (x : E) :
    |cutoffCommutator χ T x| ≤
      (2*‖fderiv ℝ χ x‖+|Laplacian.laplacian χ x|)*(|T x|+‖fderiv ℝ T x‖) := by
  have hd : |fderiv ℝ T x (gradient χ x)| ≤ ‖fderiv ℝ χ x‖*‖fderiv ℝ T x‖ := by
    simpa only [gradient,LinearIsometryEquiv.norm_map,Real.norm_eq_abs,mul_comm] using
      (fderiv ℝ T x).le_opNorm (gradient χ x)
  have hh := abs_add_le (2*fderiv ℝ T x (gradient χ x)) (Laplacian.laplacian χ x*T x)
  simp only [abs_mul] at hh
  norm_num at hh
  dsimp only [cutoffCommutator]
  rw [abs_neg]
  nlinarith [mul_nonneg (norm_nonneg (fderiv ℝ χ x)) (abs_nonneg (T x)),
    mul_nonneg (abs_nonneg (Laplacian.laplacian χ x)) (norm_nonneg (fderiv ℝ T x))]

theorem cutoffCommutator_pair_bound (χ Tu Tv : E → ℝ) (x : E) {K H : ℝ}
    (hχ : 2*‖fderiv ℝ χ x‖+|Laplacian.laplacian χ x| ≤ K)
    (hT : |Tu x|+|Tv x|+‖fderiv ℝ Tu x‖+‖fderiv ℝ Tv x‖ ≤ H) :
    |cutoffCommutator χ Tu x|+|cutoffCommutator χ Tv x| ≤ K*H := by
  have hK : 0 ≤ K := (by positivity : 0 ≤ 2*‖fderiv ℝ χ x‖+|Laplacian.laplacian χ x|).trans hχ
  have hu := (cutoffCommutator_bound χ Tu x).trans
    (mul_le_mul_of_nonneg_right hχ (add_nonneg (abs_nonneg _) (norm_nonneg _)))
  have hv := (cutoffCommutator_bound χ Tv x).trans
    (mul_le_mul_of_nonneg_right hχ (add_nonneg (abs_nonneg _) (norm_nonneg _)))
  nlinarith [mul_le_mul_of_nonneg_left hT hK]

end RadialPower.ProjectedLinear
