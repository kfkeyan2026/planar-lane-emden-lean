import LogQuotientAnalytic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

def parameterPowerExtension (p : ℝ × ℝ) : ℝ :=
  Real.exp (p.2*logQuotient (p.1*p.2))

theorem parameterPowerExtension_analytic (z : ℝ) :
    AnalyticAt ℝ parameterPowerExtension (0,z) := by
  have hlog : AnalyticAt ℝ (fun p : ℝ×ℝ => logQuotient (p.1*p.2)) (0,z) := by
    apply AnalyticAt.comp _ (analyticAt_fst.mul analyticAt_snd)
    change AnalyticAt ℝ logQuotient ((0:ℝ)*z)
    simpa only [zero_mul] using logQuotient_analytic_zero
  exact (analyticAt_snd.mul hlog).rexp'

theorem parameterPower_eventually_extension (z : ℝ) :
    (fun p : ℝ×ℝ => parameterPower p.1 p.2) =ᶠ[𝓝[{p | 0 ≤ p.1}] (0,z)]
      parameterPowerExtension := by
  have hp : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,z), 0 < 1+p.1*p.2 := by
    exact (continuous_const.add (continuous_fst.mul continuous_snd)).continuousAt.eventually
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<1+(0:ℝ)*z))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hp] with p hp0 hpos
  exact parameterPower_logQuotient hp0 hpos

theorem parameterPower_contDiffWithinAt_zero (z : ℝ) :
    ContDiffWithinAt ℝ ∞ (fun p : ℝ×ℝ => parameterPower p.1 p.2)
      {p | 0 ≤ p.1} (0,z) := by
  apply (parameterPowerExtension_analytic z).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    (parameterPower_eventually_extension z)
  simp [parameterPowerExtension,parameterPower_zero,logQuotient_zero]

theorem parameterPowerExtension_rho_deriv (z : ℝ) :
    HasDerivAt (fun rho => parameterPowerExtension (rho,z)) (-Real.exp z*z^2/2) 0 := by
  have hq : HasDerivAt logQuotient (-1/2) ((fun rho : ℝ => rho*z) 0) := by
    simpa only [zero_mul] using logQuotient_hasDerivAt_zero
  have hh := ((hq.comp 0 ((hasDerivAt_id (0:ℝ)).mul_const z)).const_mul z).exp
  convert! hh using 1
  simp only [Function.comp_apply,id_eq,zero_mul,logQuotient_zero,mul_one,one_mul]
  ring

/-- This is the true right derivative, stated with the genuine within-set
derivative on the nonnegative parameter domain. -/
theorem parameterPower_hasDerivWithinAt_zero (z : ℝ) :
    HasDerivWithinAt (fun rho => parameterPower rho z) (-Real.exp z*z^2/2) (Ici 0) 0 := by
  have hp : ∀ᶠ rho : ℝ in 𝓝 0, 0 < 1+rho*z :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<1+(0:ℝ)*z))
  have he : (fun rho => parameterPower rho z) =ᶠ[𝓝[Ici 0] 0]
      (fun rho => parameterPowerExtension (rho,z)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hp] with rho hr hpos
    exact parameterPower_logQuotient hr hpos
  exact (parameterPowerExtension_rho_deriv z).hasDerivWithinAt.congr_of_eventuallyEq_of_mem he (by simp)

theorem parameterPower_derivWithin_zero (z : ℝ) :
    derivWithin (fun rho => parameterPower rho z) (Ici 0) 0= -Real.exp z*z^2/2 :=
  (parameterPower_hasDerivWithinAt_zero z).derivWithin (uniqueDiffOn_Ici 0 0 (by simp))

end RadialPower

#print axioms RadialPower.parameterPowerExtension_analytic
#print axioms RadialPower.parameterPower_eventually_extension
#print axioms RadialPower.parameterPower_contDiffWithinAt_zero
#print axioms RadialPower.parameterPowerExtension_rho_deriv
#print axioms RadialPower.parameterPower_hasDerivWithinAt_zero
#print axioms RadialPower.parameterPower_derivWithin_zero

