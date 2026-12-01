import ReducedTranslationKernelDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace RadialPower.ReducedEquations

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem normalizedTranslationKernel_weighted_bound (j : Fin 2) (x : E) :
    ‖x‖ * |normalizedTranslationKernel j x| ≤
      Real.exp (RadialShooting.equalProfile ‖x‖) := by
  rw [RadialShooting.equalProfile_exp]
  let r : ℝ := ‖x‖
  let d : ℝ := 8 + r ^ 2
  have hr : 0 ≤ r := norm_nonneg x
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hc : |x j| ≤ r := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hr₂ : r ^ 2 ≤ d := by
    dsimp [d]
    nlinarith
  have habs : |normalizedTranslationKernel j x| =
      64 * |x j| / d ^ 3 := by
    change |64 * x j / d ^ 3| = 64 * |x j| / d ^ 3
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hd 3)]
    norm_num
  change r * |normalizedTranslationKernel j x| ≤ 64 / d ^ 2
  rw [habs]
  calc
    r * (64 * |x j| / d ^ 3) ≤ r * (64 * r / d ^ 3) := by
      gcongr
    _ = (64 * r ^ 2) / d ^ 3 := by ring
    _ ≤ (64 * d) / d ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    _ = 64 / d ^ 2 := by
      field_simp

theorem normalizedTranslationKernel_weighted_derivative_bound
    (j : Fin 2) (x : E) :
    ‖x‖ * ‖fderiv ℝ (normalizedTranslationKernel j) x‖ ≤
      7 * Real.exp (RadialShooting.equalProfile ‖x‖) := by
  rw [(normalizedTranslationKernel_hasFDerivAt j x).fderiv,
    RadialShooting.equalProfile_exp]
  let r : ℝ := ‖x‖
  let d : ℝ := 8 + r ^ 2
  have hr : 0 ≤ r := norm_nonneg x
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hc (v : E) : |v j| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  have hi (v : E) : |⟪x, v⟫_ℝ| ≤ r * ‖v‖ := by
    simpa only [Real.norm_eq_abs] using
      norm_inner_le_norm (𝕜 := ℝ) x v
  have ha : |64 / d ^ 3| = 64 / d ^ 3 :=
    abs_of_nonneg (by positivity)
  have hb : |384 * x j / d ^ 4| = 384 * |x j| / d ^ 4 := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hd 4)]
    norm_num
  have hN :
      ‖(64 / d ^ 3) • (EuclideanSpace.proj j : E →L[ℝ] ℝ) -
          (384 * x j / d ^ 4) • innerSL ℝ x‖ ≤
        64 / d ^ 3 + 384 * r * r / d ^ 4 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change
      |(64 / d ^ 3) * v j -
          (384 * x j / d ^ 4) * ⟪x, v⟫_ℝ| ≤
        (64 / d ^ 3 + 384 * r * r / d ^ 4) * ‖v‖
    calc
      _ ≤ |(64 / d ^ 3) * v j| +
            |(384 * x j / d ^ 4) * ⟪x, v⟫_ℝ| :=
        abs_sub _ _
      _ = (64 / d ^ 3) * |v j| +
            (384 * |x j| / d ^ 4) * |⟪x, v⟫_ℝ| := by
        rw [abs_mul, abs_mul, ha, hb]
      _ ≤ (64 / d ^ 3) * ‖v‖ +
            (384 * r / d ^ 4) * (r * ‖v‖) := by
        gcongr
        · exact hc v
        · exact hc x
        · exact hi v
      _ = (64 / d ^ 3 + 384 * r * r / d ^ 4) * ‖v‖ := by
        ring
  have hrd : r ≤ d := by
    dsimp [d]
    nlinarith [sq_nonneg (r - 1)]
  have hr₂ : r ^ 2 ≤ d := by
    dsimp [d]
    nlinarith
  have hrd₂ : r * d ≤ d ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hrd (le_of_lt hd)]
  have hr₃ : r ^ 3 ≤ d ^ 2 := by
    have h := mul_le_mul hrd hr₂ (sq_nonneg r) (le_of_lt hd)
    nlinarith [h]
  change
    r * ‖(64 / d ^ 3) • (EuclideanSpace.proj j : E →L[ℝ] ℝ) -
        (384 * x j / d ^ 4) • innerSL ℝ x‖ ≤
      7 * (64 / d ^ 2)
  calc
    _ ≤ r * (64 / d ^ 3 + 384 * r * r / d ^ 4) :=
      mul_le_mul_of_nonneg_left hN hr
    _ = (64 * (r * d) + 384 * r ^ 3) / d ^ 4 := by
      field_simp
    _ ≤ (448 * d ^ 2) / d ^ 4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [hrd₂, hr₃]
    _ = 7 * (64 / d ^ 2) := by
      field_simp
      norm_num

end RadialPower.ReducedEquations
