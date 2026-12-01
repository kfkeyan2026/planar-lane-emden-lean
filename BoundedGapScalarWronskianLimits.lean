import RadialIntegralGronwall
import Mathlib

set_option autoImplicit false
set_option warningAsError true
open Filter PlanarRadial
open scoped Topology
namespace RadialPower.BoundedGap

theorem scalar_primitive_tendsto_zero :
    Tendsto (fun t : ℝ => 8 *
      ((Real.log t ^ 2 + 2 * Real.log t + 2) / t -
       (Real.log t ^ 2 + Real.log t + 1 / 2) / t ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero)
  have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  have h2 : Tendsto (fun t : ℝ => Real.log t ^ 2 / t) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero)
  have hleft : Tendsto (fun t : ℝ =>
      (Real.log t ^ 2 + 2 * Real.log t + 2) / t) atTop (𝓝 0) := by
    simpa only [add_div, ← mul_div_assoc, mul_one, mul_zero, add_zero] using
      (h2.add (h1.const_mul 2)).add (h0.const_mul 2)
  have hright : Tendsto (fun t : ℝ =>
      (Real.log t ^ 2 + Real.log t + 1 / 2) / t ^ 2) atTop (𝓝 0) := by
    have h := ((h2.add h1).add (h0.const_mul (1 / 2))).mul h0
    convert h using 1
    · ext t
      ring
    · norm_num
  simpa using (hleft.sub hright).const_mul 8

theorem scalar_primitive_radial_tendsto_zero :
    Tendsto (fun r : ℝ => 8 *
      ((Real.log (1 + r ^ 2 / 8) ^ 2 + 2 * Real.log (1 + r ^ 2 / 8) + 2) /
          (1 + r ^ 2 / 8) -
       (Real.log (1 + r ^ 2 / 8) ^ 2 + Real.log (1 + r ^ 2 / 8) + 1 / 2) /
          (1 + r ^ 2 / 8) ^ 2)) atTop (𝓝 0) := by
  have hp : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have ht : Tendsto (fun r : ℝ => 1 + r ^ 2 / 8) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (hp.atTop_div_const (by norm_num))
  exact scalar_primitive_tendsto_zero.comp ht

theorem scalar_dilation_mode_tendsto :
    Tendsto (fun r : ℝ => (8 - r ^ 2) / (8 + r ^ 2)) atTop (𝓝 (-1)) := by
  have hp : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hd : Tendsto (fun r : ℝ => 8 + r ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ hp
  have hh : Tendsto (fun r : ℝ => 16 / (8 + r ^ 2) - 1) atTop (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds.div_atTop hd :
      Tendsto (fun r : ℝ => 16 / (8 + r ^ 2)) atTop (𝓝 0)).sub_const 1
  apply hh.congr'
  filter_upwards [] with r
  have hn : 8 + r ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem radialLogWeight_div_radius_tendsto_zero :
    Tendsto (fun r : ℝ => radialLogWeight r / r) atTop (𝓝 0) := by
  have hinv : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero)
  have hshift : Tendsto (fun r : ℝ => 2 + r) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hlog : Tendsto (fun r : ℝ => Real.log (2 + r) / (2 + r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hshift
  have hr : Tendsto (fun r : ℝ => (2 + r) / r) atTop (𝓝 1) := by
    have hh : Tendsto (fun r : ℝ => 2 * (1 / r) + 1) atTop (𝓝 1) := by
      simpa using (hinv.const_mul 2).add_const 1
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp
  have hh := hinv.add (hlog.mul hr)
  simp only [zero_mul, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hs : 2 + r ≠ 0 := by positivity
  dsimp [radialLogWeight]
  field_simp

theorem scalar_corrector_mode_derivative_product_tendsto_zero
    {w : ℝ → ℝ} {C : ℝ}
    (hw : ∀ᶠ r in atTop, |w r| ≤ C * radialLogWeight r) :
    Tendsto (fun r : ℝ => r * w r * (-32 * r / (8 + r ^ 2) ^ 2)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero)
  have hwlim : Tendsto (fun r : ℝ => w r / r) atTop (𝓝 0) := by
    have hmajor : Tendsto (fun r : ℝ => C * (radialLogWeight r / r)) atTop (𝓝 0) := by
      simpa using radialLogWeight_div_radius_tendsto_zero.const_mul C
    apply squeeze_zero_norm' _ hmajor
    filter_upwards [hw, eventually_gt_atTop (0 : ℝ)] with r hwr hr
    simpa only [Real.norm_eq_abs, abs_div, abs_of_pos hr, mul_div_assoc] using
      div_le_div_of_nonneg_right hwr hr.le
  have hp : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hd : Tendsto (fun r : ℝ => 8 + r ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ hp
  have hratio : Tendsto (fun r : ℝ => r ^ 2 / (8 + r ^ 2)) atTop (𝓝 1) := by
    have hz := (tendsto_const_nhds.div_atTop hd :
      Tendsto (fun r : ℝ => 8 / (8 + r ^ 2)) atTop (𝓝 0))
    have hh : Tendsto (fun r : ℝ => 1 - 8 / (8 + r ^ 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hz
    apply hh.congr'
    filter_upwards [] with r
    have hn : 8 + r ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hh : Tendsto (fun r : ℝ => -32 * (w r / r) * (1 / r) *
      (r ^ 2 / (8 + r ^ 2)) ^ 2) atTop (𝓝 0) := by
    simpa using ((hwlim.const_mul (-32)).mul hinv).mul (hratio.pow 2)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hn : 8 + r ^ 2 ≠ 0 := by positivity
  field_simp

end RadialPower.BoundedGap
