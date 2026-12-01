import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.ProjectedLinear

theorem logarithmic_error_scale_tendsto :
    Tendsto (fun p : ℝ => (1+Real.log p)/p) atTop (𝓝 0) := by
  have hlog : Tendsto (fun p : ℝ => Real.log p/p) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Tendsto (fun p : ℝ => 1/p) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0))
  simpa only [add_div, zero_add] using hinv.add hlog

theorem exp_error_of_log_error {x a t : ℝ} (ha : a≤1)
    (hx : |x-a|≤t) (ht : t≤1) :
    |Real.exp x-Real.exp a|≤2*Real.exp 1*t := by
  have he : Real.exp x-Real.exp a = Real.exp a*(Real.exp (x-a)-1) := by
    rw [mul_sub,←Real.exp_add]
    congr 1
    · congr 1; ring
    · ring
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hs := Real.abs_exp_sub_one_le (hx.trans ht)
  calc
    _ ≤ Real.exp a*(2*t) := mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_left hx (by norm_num))) (Real.exp_pos _).le
    _ ≤ Real.exp 1*(2*t) := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ha) (by linarith [abs_nonneg (x-a)])
    _ = _ := by ring

end RadialPower.ProjectedLinear
