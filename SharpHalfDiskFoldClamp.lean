import SharpFlatNewtonJetMap
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open scoped NNReal

namespace RadialPower.SharpSchauder

def halfDiskFoldClamp (z : ℂ) : flatHalfDisk 2 :=
  ⟨Complex.mk (max (-1) (min 1 z.re)) (min 1 (abs z.im)), by
    change
      ‖Complex.mk (max (-1) (min 1 z.re)) (min 1 (abs z.im))‖ ≤ 2 ∧
        0 ≤ min 1 (abs z.im)
    have hre_lower : -1 ≤ max (-1 : ℝ) (min 1 z.re) :=
      le_max_left _ _
    have hre_upper : max (-1 : ℝ) (min 1 z.re) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    have hre_abs : abs (max (-1 : ℝ) (min 1 z.re)) ≤ 1 :=
      abs_le.mpr ⟨hre_lower, hre_upper⟩
    have him_lower : 0 ≤ min (1 : ℝ) (abs z.im) :=
      le_min (by norm_num) (abs_nonneg _)
    have him_upper : min (1 : ℝ) (abs z.im) ≤ 1 :=
      min_le_left _ _
    have him_abs : abs (min (1 : ℝ) (abs z.im)) ≤ 1 := by
      rw [abs_of_nonneg him_lower]
      exact him_upper
    constructor
    · have h := Complex.norm_le_abs_re_add_abs_im
        (Complex.mk (max (-1) (min 1 z.re)) (min 1 (abs z.im)))
      change
        ‖Complex.mk (max (-1) (min 1 z.re)) (min 1 (abs z.im))‖ ≤
          abs (max (-1) (min 1 z.re)) + abs (min 1 (abs z.im)) at h
      linarith
    · exact him_lower⟩

@[simp]
theorem halfDiskFoldClamp_re (z : ℂ) :
    (halfDiskFoldClamp z : ℂ).re = max (-1) (min 1 z.re) :=
  rfl

@[simp]
theorem halfDiskFoldClamp_im (z : ℂ) :
    (halfDiskFoldClamp z : ℂ).im = min 1 (abs z.im) :=
  rfl

theorem halfDiskFoldClamp_norm_le (z : ℂ) :
    ‖(halfDiskFoldClamp z : ℂ)‖ ≤ 2 :=
  (halfDiskFoldClamp z).property.1

theorem halfDiskFoldClamp_im_nonneg (z : ℂ) :
    0 ≤ (halfDiskFoldClamp z : ℂ).im :=
  (halfDiskFoldClamp z).property.2

theorem halfDiskFoldClamp_dist_le (z w : ℂ) :
    dist (halfDiskFoldClamp z) (halfDiskFoldClamp w) ≤
      2 * dist z w := by
  have hid : LipschitzWith 1 (fun t : ℝ => t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp
  have hmin : LipschitzWith 1 (fun t : ℝ => min 1 t) :=
    hid.const_min 1
  have hclamp :
      LipschitzWith 1 (fun t : ℝ => max (-1) (min 1 t)) :=
    hmin.const_max (-1)
  have hre :
      abs (max (-1) (min 1 z.re) - max (-1) (min 1 w.re)) ≤
        abs (z.re - w.re) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul]
      using hclamp.dist_le_mul z.re w.re
  have him_min :
      abs (min 1 (abs z.im) - min 1 (abs w.im)) ≤
        abs (abs z.im - abs w.im) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul]
      using hmin.dist_le_mul (abs z.im) (abs w.im)
  have him :
      abs (min 1 (abs z.im) - min 1 (abs w.im)) ≤ abs (z.im - w.im) :=
    him_min.trans (abs_abs_sub_abs_le_abs_sub _ _)
  have hre_norm : abs (z.re - w.re) ≤ ‖z - w‖ := by
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
  have him_norm : abs (z.im - w.im) ≤ ‖z - w‖ := by
    simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - w)
  change
    dist (halfDiskFoldClamp z : ℂ) (halfDiskFoldClamp w : ℂ) ≤
      2 * dist z w
  rw [dist_eq_norm, dist_eq_norm]
  have hnorm := Complex.norm_le_abs_re_add_abs_im
    ((halfDiskFoldClamp z : ℂ) - (halfDiskFoldClamp w : ℂ))
  simp only [Complex.sub_re, Complex.sub_im,
    halfDiskFoldClamp_re, halfDiskFoldClamp_im] at hnorm
  linarith

theorem halfDiskFoldClamp_lipschitzWith :
    LipschitzWith 2 halfDiskFoldClamp := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa using halfDiskFoldClamp_dist_le z w

theorem halfDiskFoldClamp_coe_of_norm_le_one
    (z : ℂ) (hz : ‖z‖ ≤ 1) (him : 0 ≤ z.im) :
    (halfDiskFoldClamp z : ℂ) = z := by
  have hre_abs : abs z.re ≤ 1 :=
    (Complex.abs_re_le_norm z).trans hz
  have him_abs : abs z.im ≤ 1 :=
    (Complex.abs_im_le_norm z).trans hz
  have hre_lower : -1 ≤ z.re := (abs_le.mp hre_abs).1
  have hre_upper : z.re ≤ 1 := (abs_le.mp hre_abs).2
  apply Complex.ext
  · change max (-1) (min 1 z.re) = z.re
    rw [min_eq_right hre_upper, max_eq_right hre_lower]
  · change min 1 (abs z.im) = z.im
    rw [min_eq_right him_abs, abs_of_nonneg him]

-- On ℂ, `star` is complex conjugation.
@[simp]
theorem halfDiskFoldClamp_conj (z : ℂ) :
    halfDiskFoldClamp (star z) = halfDiskFoldClamp z := by
  apply Subtype.ext
  apply Complex.ext <;> simp

end RadialPower.SharpSchauder
