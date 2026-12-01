import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter
open scoped Topology

namespace PlanarMass

/-- A varying real exponent and a varying convergent normalized value.
The positive-part base is eventually positive; no integer exponent is used. -/
theorem varying_real_power_source_limit {p z : ℕ → ℝ} {v : ℝ}
    (hp : Tendsto p atTop atTop) (hz : Tendsto z atTop (𝓝 v)) :
    Tendsto (fun n => (max (1 + z n / p n) 0) ^ p n)
      atTop (𝓝 (Real.exp v)) := by
  have hratio : Tendsto (fun n => z n / p n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using hz.mul hp.inv_tendsto_atTop
  have harg : Tendsto (fun n => 1 + z n / p n) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hratio
  have hslope : Tendsto (fun n => dslope Real.log 1 (1 + z n / p n))
      atTop (𝓝 (1 : ℝ)) := by
    have hc := (continuousAt_dslope_same.mpr
      (Real.differentiableAt_log (by norm_num : (1 : ℝ) ≠ 0))).tendsto.comp harg
    convert hc using 1 <;> simp [Function.comp_def, Real.deriv_log]
  have hexp : Tendsto (fun n => Real.exp (z n *
      dslope Real.log 1 (1 + z n / p n))) atTop (𝓝 (Real.exp v)) := by
    have hprod : Tendsto (fun n => z n * dslope Real.log 1 (1 + z n / p n)) atTop (𝓝 v) := by
      simpa only [mul_one] using hz.mul hslope
    exact Real.continuous_exp.continuousAt.tendsto.comp hprod
  refine hexp.congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0),
    harg.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hpn hpos
  have hs := sub_smul_dslope Real.log 1 (1 + z n / p n)
  simp only [add_sub_cancel_left, smul_eq_mul, Real.log_one, sub_zero] at hs
  have hid : z n * dslope Real.log 1 (1 + z n / p n) =
      Real.log (1 + z n / p n) * p n := by
    rw [← hs]
    field_simp
  rw [max_eq_left (le_of_lt hpos), Real.rpow_def_of_pos hpos, hid]

#print axioms varying_real_power_source_limit

end PlanarMass


