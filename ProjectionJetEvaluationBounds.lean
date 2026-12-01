import ProjectionCoordinateOperatorBounds

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace RadialPower.ProjectionBoundaryRegularity

/-- Quantitative evaluation difference for actual continuous linear maps. -/
theorem linear_mixed_difference_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L M : E →L[ℝ] F) (x y : E) {A H D J : ℝ}
    (hA : ‖M‖ ≤ A) (hH : ‖L-M‖ ≤ H) (hD : ‖x‖ ≤ D) (hJ : ‖x-y‖ ≤ J) :
    ‖L x-M y‖ ≤ H*D+A*J := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans hH
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  calc
    ‖L x-M y‖ = ‖(L-M) x+M (x-y)‖ := by congr 1; simp
    _ ≤ ‖(L-M) x‖+‖M (x-y)‖ := norm_add_le _ _
    _ ≤ ‖L-M‖*‖x‖+‖M‖*‖x-y‖ := add_le_add ((L-M).le_opNorm x) (M.le_opNorm (x-y))
    _ ≤ H*D+A*J := add_le_add
      (mul_le_mul hH hD (norm_nonneg _) hH0)
      (mul_le_mul hA hJ (norm_nonneg _) hA0)

/-- Evaluation differences of genuine two-multilinear maps, with separately
controlled changes in the map and its two arguments. -/
theorem multilinear_two_mixed_difference_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B C : E [×2]→L[ℝ] F) (x y : Fin 2 → E) {A H D J : ℝ}
    (hA : ‖C‖ ≤ A) (hH : ‖B-C‖ ≤ H)
    (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D) (hJ : ‖x-y‖ ≤ J) :
    ‖B x-C y‖ ≤ H*D^2+2*A*D*J := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hH0 : 0 ≤ H := (norm_nonneg _).trans hH
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hx
  have hJ0 : 0 ≤ J := (norm_nonneg _).trans hJ
  have hmax : max ‖x‖ ‖y‖ ≤ D := max_le hx hy
  have hm := C.norm_image_sub_le x y
  simp only [Fintype.card_fin, Nat.reduceSub, pow_one] at hm
  calc
    ‖B x-C y‖ = ‖(B-C) x+(C x-C y)‖ := by congr 1; simp
    _ ≤ ‖(B-C) x‖+‖C x-C y‖ := norm_add_le _ _
    _ ≤ ‖B-C‖*D^2+‖C‖*2*max ‖x‖ ‖y‖*‖x-y‖ :=
      add_le_add ((B-C).le_opNorm_mul_pow_of_le hx) hm
    _ ≤ H*D^2+A*2*D*J := by gcongr
    _ = H*D^2+2*A*D*J := by ring

end RadialPower.ProjectionBoundaryRegularity
