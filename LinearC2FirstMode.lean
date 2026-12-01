import LinearModeQuotient
import LinearEntireFirstModeUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

/-- An arbitrary genuine global C2 first angular mode has an actual regular
four-dimensional reduction across zero. No centre extension is assumed. -/
theorem C2_first_mode_regular_reduction {s : ℝ} (sol : Solution s)
    {phi psi : ℝ → ℝ} (hphi : ContDiff ℝ 2 phi) (hpsi : ContDiff ℝ 2 psi)
    (hphi0 : phi 0=0) (hpsi0 : psi 0=0) (hmode : EntireAngularMode sol 1 phi psi) :
    FourRadialEquation (modeQuotientExtension phi) (deriv (modeQuotientExtension phi))
      (fun r => -Real.exp (sol.v r)*modeQuotientExtension psi r) ∧
    FourRadialEquation (modeQuotientExtension psi) (deriv (modeQuotientExtension psi))
      (fun r => -Real.exp (sol.u r)*modeQuotientExtension phi r) := by
  have hF := modeQuotientExtension_C1 hphi
  have hG := modeQuotientExtension_C1 hpsi
  have hnearF (r : ℝ) (hr : 0 < r) : modeQuotientExtension phi =ᶠ[𝓝 r] (fun t => phi t/t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact modeQuotientExtension_eq_div hphi hphi0 (ne_of_gt ht)
  have hnearG (r : ℝ) (hr : 0 < r) : modeQuotientExtension psi =ᶠ[𝓝 r] (fun t => psi t/t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact modeQuotientExtension_eq_div hpsi hpsi0 (ne_of_gt ht)
  constructor
  · refine ⟨hF.continuous.continuousOn,(hF.continuous_deriv (by norm_num)).continuousOn,
      (Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).neg.mul hG.continuous.continuousOn,
      fun r _ => (hF.differentiable (by norm_num) r).hasDerivAt,?_⟩
    intro r hr
    have hh := (first_angular_mode_reduced_equations sol hmode hr).1
    convert! hh.congr_of_eventuallyEq (hnearF r hr).deriv using 1
    rw [(hnearF r hr).deriv_eq,(hnearG r hr).eq_of_nhds]
  · refine ⟨hG.continuous.continuousOn,(hG.continuous_deriv (by norm_num)).continuousOn,
      (Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).neg.mul hF.continuous.continuousOn,
      fun r _ => (hG.differentiable (by norm_num) r).hasDerivAt,?_⟩
    intro r hr
    have hh := (first_angular_mode_reduced_equations sol hmode hr).2
    convert! hh.congr_of_eventuallyEq (hnearG r hr).deriv using 1
    rw [(hnearG r hr).deriv_eq,(hnearF r hr).eq_of_nhds]

/-- True bounded C2 first angular modes are actual translations; the regular
centre condition is derived internally from the actual profile C2 and zero value. -/
theorem bounded_C2_first_mode_classification {s : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) {phi psi : ℝ → ℝ}
    (hphi : ContDiff ℝ 2 phi) (hpsi : ContDiff ℝ 2 psi)
    (hphi0 : phi 0=0) (hpsi0 : psi 0=0) (hmode : EntireAngularMode sol 1 phi psi)
    (hbound : ∃ M : ℝ, ∀ r > 0, |phi r| ≤ M) :
    ∃ c : ℝ, ∀ r > 0, phi r = c*entireTranslationU sol r ∧
      psi r = c*entireTranslationV sol r := by
  obtain ⟨hF,hG⟩ := C2_first_mode_regular_reduction sol hphi hpsi hphi0 hpsi0 hmode
  have hb : ∃ M : ℝ, ∀ r > 0, |r*modeQuotientExtension phi r| ≤ M := by
    obtain ⟨M,hM⟩ := hbound
    refine ⟨M,fun r hr => ?_⟩
    simpa only [modeQuotientExtension_mul hphi,hphi0,sub_zero] using hM r hr
  obtain ⟨c,hc⟩ := regular_reduced_first_mode_of_bounded_lift sol hfin hF hG hb
  refine ⟨c,fun r hr => ?_⟩
  obtain ⟨hu,hv⟩ := hc r hr.le
  rw [modeQuotientExtension_eq_div hphi hphi0 hr.ne',
    (reduced_translation_values sol).2.2 r hr |>.1] at hu
  rw [modeQuotientExtension_eq_div hpsi hpsi0 hr.ne',
    (reduced_translation_values sol).2.2 r hr |>.2] at hv
  constructor
  · exact (div_left_inj' hr.ne').mp (by simpa only [mul_div_assoc] using hu)
  · exact (div_left_inj' hr.ne').mp (by simpa only [mul_div_assoc] using hv)

end RadialPower.LinearInverse
