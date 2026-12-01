import SignedGreenLogKernel
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev

theorem renormalized_log_kernel_upper (x y : ℂ) :
    Real.log ‖x-y‖-Real.log (1+‖y‖)≤Real.log (1+‖x‖) := by
  have hx : 0<1+‖x‖ := by positivity
  have hy : 0<1+‖y‖ := by positivity
  by_cases hxy : x=y
  · subst y
    simp only [sub_self,norm_zero,Real.log_zero,zero_sub]
    have hh : 0≤Real.log (1+‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
    linarith
  · have hn : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hbound : ‖x-y‖≤(1+‖x‖)*(1+‖y‖) := by
      have ht := norm_sub_le x y
      nlinarith [norm_nonneg x,norm_nonneg y,mul_nonneg (norm_nonneg x) (norm_nonneg y)]
    have hl := Real.log_le_log hn hbound
    rw [Real.log_mul hx.ne' hy.ne'] at hl
    linarith

/-- Integrating the genuine pointwise kernel bound yields the logarithmic
lower bound for the literal renormalized Newton integral. -/
theorem renormalized_log_integral_lower {f : ℂ → ℝ}
    (hf : Integrable f) (hfn : ∀y,0≤f y) (x : ℂ)
    (hk : Integrable (fun y=>f y*(Real.log ‖x-y‖-Real.log (1+‖y‖)))) :
    -((∫y,f y)/(2*Real.pi))*Real.log (1+‖x‖) ≤
      -(2*Real.pi)⁻¹*(∫y,f y*(Real.log ‖x-y‖-Real.log (1+‖y‖))) := by
  have hb : (∫y,f y*(Real.log ‖x-y‖-Real.log (1+‖y‖))) ≤
      (∫y,f y)*Real.log (1+‖x‖) := by
    rw [←integral_mul_const]
    apply integral_mono hk (hf.mul_const _)
    intro y
    exact mul_le_mul_of_nonneg_left (renormalized_log_kernel_upper x y) (hfn y)
  have hc : 0≤(2*Real.pi)⁻¹ := by positivity
  have hh := mul_le_mul_of_nonneg_left hb hc
  simp only [div_eq_mul_inv]
  nlinarith [hh]

end RadialPower.ReversePohozaev
