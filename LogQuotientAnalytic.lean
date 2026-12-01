import PowerParameterDefinition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology
noncomputable section

namespace RadialPower

def logQuotient : ℝ → ℝ := dslope (fun t : ℝ => Real.log (1+t)) 0

theorem logQuotient_analytic_zero : AnalyticAt ℝ logQuotient 0 :=
  hasFPowerSeriesAt_log_one_add.has_fpower_series_dslope_fslope.analyticAt

theorem logQuotient_zero : logQuotient 0=1 := by
  rw [logQuotient,dslope_same,hasFPowerSeriesAt_log_one_add.deriv]
  norm_num [FormalMultilinearSeries.ofScalars]

theorem logQuotient_hasDerivAt_zero : HasDerivAt logQuotient (-1/2) 0 := by
  have hh := hasFPowerSeriesAt_log_one_add.has_fpower_series_dslope_fslope.hasDerivAt
  change HasDerivAt logQuotient
    ((FormalMultilinearSeries.ofScalars ℝ (fun n => -(-1:ℝ)^n/n)).fslope.coeff 1) 0 at hh
  simpa using hh

theorem logQuotient_of_ne {t : ℝ} (ht : t ≠ 0) :
    logQuotient t=Real.log (1+t)/t := by
  rw [logQuotient,dslope_of_ne _ ht]
  simp [slope,div_eq_mul_inv,mul_comm]

theorem logQuotient_analytic {t : ℝ} (ht : -1 < t) : AnalyticAt ℝ logQuotient t := by
  by_cases hz : t=0
  · subst t
    exact logQuotient_analytic_zero
  have hlog : AnalyticAt ℝ (fun y : ℝ => Real.log (1+y)) t :=
    (analyticAt_log (by linarith : 0 < 1+t)).comp (analyticAt_const.add analyticAt_id)
  have he : logQuotient =ᶠ[𝓝 t] (fun y : ℝ => Real.log (1+y)/y) := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    exact logQuotient_of_ne hy
  exact (hlog.div analyticAt_id hz).congr he.symm

theorem parameterPower_logQuotient {rho z : ℝ} (hr : 0 ≤ rho) (ha : 0 < 1+rho*z) :
    parameterPower rho z=Real.exp (z*logQuotient (rho*z)) := by
  rcases eq_or_lt_of_le hr with hz | hp
  · rw [←hz,parameterPower_zero,zero_mul,logQuotient_zero,mul_one]
  by_cases hz : z=0
  · subst z
    simp [parameterPower,hp]
  rw [parameterPower,if_pos hp,max_eq_left ha.le,Real.rpow_def_of_pos ha,
    logQuotient_of_ne (mul_ne_zero (ne_of_gt hp) hz)]
  congr 1
  field_simp

end RadialPower

#print axioms RadialPower.logQuotient_analytic_zero
#print axioms RadialPower.logQuotient_zero
#print axioms RadialPower.logQuotient_hasDerivAt_zero
#print axioms RadialPower.logQuotient_of_ne
#print axioms RadialPower.logQuotient_analytic
#print axioms RadialPower.parameterPower_logQuotient

