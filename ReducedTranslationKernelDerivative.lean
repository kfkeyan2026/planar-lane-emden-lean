import LinearTestingWeightSmooth
import RadialLaplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace RadialPower.ReducedEquations

local notation "E" => EuclideanSpace ℝ (Fin 2)

def normalizedTranslationKernel (j : Fin 2) (x : E) : ℝ :=
  64 * x j / (8 + ‖x‖ ^ 2) ^ 3

theorem normalizedTranslationKernel_contDiff (j : Fin 2) :
    ContDiff ℝ ∞ (normalizedTranslationKernel j) := by
  have hn : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2) :=
    contDiff_norm_sq ℝ
  have hd : ContDiff ℝ ∞ (fun x : E => 8 + ‖x‖ ^ 2) :=
    contDiff_const.add hn
  have hc : ContDiff ℝ ∞ (fun x : E => x j) := by
    fun_prop
  exact (contDiff_const.mul hc).div (hd.pow 3)
    (fun x => by positivity)

theorem normalizedTranslationKernel_hasFDerivAt (j : Fin 2) (x : E) :
    HasFDerivAt (normalizedTranslationKernel j)
      ((64 / (8 + ‖x‖ ^ 2) ^ 3) •
          (EuclideanSpace.proj j : E →L[ℝ] ℝ) -
        (384 * x j / (8 + ‖x‖ ^ 2) ^ 4) • innerSL ℝ x) x := by
  have hn := (hasFDerivAt_id x).norm_sq
  have hd := hn.const_add (8 : ℝ)
  have hp := hd.pow 3
  have hc := (EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hnum := hc.const_mul (64 : ℝ)
  have hzero : (8 + ‖x‖ ^ 2) ^ 3 ≠ (0 : ℝ) := by
    positivity
  have hp_inv := (hasDerivAt_inv hzero).comp_hasFDerivAt x hp
  have h := hnum.mul hp_inv
  have hbase : 8 + ‖x‖ ^ 2 ≠ (0 : ℝ) := by
    positivity
  let D : E →L[ℝ] ℝ :=
    (64 * x j) •
        (-(((8 + ‖x‖ ^ 2) ^ 3) ^ 2)⁻¹ •
          ((3 • (8 + ‖x‖ ^ 2) ^ (3 - 1)) •
            (2 • innerSL ℝ x))) +
      ((8 + ‖x‖ ^ 2) ^ 3)⁻¹ •
        ((64 : ℝ) • (EuclideanSpace.proj j : E →L[ℝ] ℝ))
  have hcanon :
      HasFDerivAt
        (fun y : E => 64 * y j * ((8 + ‖y‖ ^ 2) ^ 3)⁻¹) D x := by
    convert! h using 1
  have hfun :
      normalizedTranslationKernel j =
        (fun y : E => 64 * y j * ((8 + ‖y‖ ^ 2) ^ 3)⁻¹) := by
    funext y
    simp only [normalizedTranslationKernel, div_eq_mul_inv]
  have hD :
      D =
        (64 / (8 + ‖x‖ ^ 2) ^ 3) •
            (EuclideanSpace.proj j : E →L[ℝ] ℝ) -
          (384 * x j / (8 + ‖x‖ ^ 2) ^ 4) • innerSL ℝ x := by
    ext v
    dsimp only [D]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    field_simp [hbase]; ring
  rw [hD, ← hfun] at hcanon
  exact hcanon

theorem normalizedTranslationKernel_derivative_bound (j : Fin 2) (x : E) :
    ‖fderiv ℝ (normalizedTranslationKernel j) x‖ ≤
      Real.exp (RadialShooting.equalProfile ‖x‖) := by
  rw [(normalizedTranslationKernel_hasFDerivAt j x).fderiv,
    RadialShooting.equalProfile_exp]
  let d : ℝ := 8 + ‖x‖ ^ 2
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hc (v : E) : |v j| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  have hi (v : E) : |⟪x, v⟫_ℝ| ≤ ‖x‖ * ‖v‖ := by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x v
  have ha : |64 / d ^ 3| = 64 / d ^ 3 :=
    abs_of_nonneg (by positivity)
  have hb : |384 * x j / d ^ 4| = 384 * |x j| / d ^ 4 := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hd 4)]
    norm_num
  have hr :
      64 / d ^ 3 + 384 * ‖x‖ * ‖x‖ / d ^ 4 ≤ 64 / d ^ 2 := by
    have he₁ :
        64 / d ^ 3 + 384 * ‖x‖ * ‖x‖ / d ^ 4 =
          (64 * d + 384 * ‖x‖ ^ 2) / d ^ 4 := by
      field_simp
    have he₂ : 64 / d ^ 2 = (64 * d ^ 2) / d ^ 4 := by
      field_simp
    rw [he₁, he₂]
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [d]
    nlinarith [sq_nonneg (‖x‖ ^ 2)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change
    |(64 / d ^ 3) * v j -
        (384 * x j / d ^ 4) * ⟪x, v⟫_ℝ| ≤
      (64 / d ^ 2) * ‖v‖
  calc
    _ ≤ |(64 / d ^ 3) * v j| +
          |(384 * x j / d ^ 4) * ⟪x, v⟫_ℝ| := by
      exact abs_sub _ _
    _ = (64 / d ^ 3) * |v j| +
          (384 * |x j| / d ^ 4) * |⟪x, v⟫_ℝ| := by
      rw [abs_mul, abs_mul, ha, hb]
    _ ≤ (64 / d ^ 3) * ‖v‖ +
          (384 * ‖x‖ / d ^ 4) * (‖x‖ * ‖v‖) := by
      gcongr
      · exact hc v
      · exact hc x
      · exact hi v
    _ = (64 / d ^ 3 + 384 * ‖x‖ * ‖x‖ / d ^ 4) * ‖v‖ := by
      ring
    _ ≤ (64 / d ^ 2) * ‖v‖ :=
      mul_le_mul_of_nonneg_right hr (norm_nonneg v)

end RadialPower.ReducedEquations
