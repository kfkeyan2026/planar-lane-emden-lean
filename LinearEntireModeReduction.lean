import LinearEntireHigherModes
import LinearEntireFourCooperative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

/-- Dividing a genuine angular mode by r gives the actual dimension-four
radial operator, with the precise remaining angular coefficient lam-1. -/
theorem angular_mode_div_radius {phi : ℝ → ℝ} {r lam F : ℝ} (hr : 0 < r)
    (hf : ContDiffAt ℝ 2 phi r)
    (heq : deriv (deriv phi) r = F - deriv phi r / r + lam * phi r / r ^ 2) :
    HasDerivAt (deriv (fun t => phi t / t))
      (F/r - 3 * deriv (fun t => phi t / t) r / r +
        (lam-1) * (phi r / r) / r ^ 2) r := by
  have hd := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hdd := ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hq := hd.div (hasDerivAt_id r) hr.ne'
  have hq' : deriv (fun t => phi t / t) r = (deriv phi r * r - phi r) / r ^ 2 := by
    convert! hq.deriv using 1
    simp only [id_eq, mul_one]
  have heg : deriv (fun t => phi t / t) =ᶠ[𝓝 r]
      (fun t => (deriv phi t * t - phi t) / t ^ 2) := by
    filter_upwards [hf.eventually (by norm_num), Ioi_mem_nhds hr] with t ht htp
    have hh := ((ht.differentiableAt (by norm_num)).hasDerivAt).div
      (hasDerivAt_id t) (ne_of_gt htp)
    convert! hh.deriv using 1
    simp only [id_eq, mul_one]
  have hD := (((hdd.mul (hasDerivAt_id r)).sub hd).div
    ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr.ne')).congr_of_eventuallyEq heg
  convert! hD using 1
  rw [hq', heq]
  simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

theorem first_angular_mode_reduced_equations {s : ℝ} (sol : Solution s)
    {phi psi : ℝ → ℝ} (h : EntireAngularMode sol 1 phi psi)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (fun t => phi t / t))
      (-Real.exp (sol.v r) * (psi r / r) -
        3 * deriv (fun t => phi t / t) r / r) r ∧
    HasDerivAt (deriv (fun t => psi t / t))
      (-Real.exp (sol.u r) * (phi r / r) -
        3 * deriv (fun t => psi t / t) r / r) r := by
  constructor
  · have hh := angular_mode_div_radius hr (h.smooth_phi r hr) (h.equation_phi r hr)
    simpa only [sub_self, zero_mul, zero_div, add_zero, mul_div_assoc] using hh
  · have hh := angular_mode_div_radius hr (h.smooth_psi r hr) (h.equation_psi r hr)
    simpa only [sub_self, zero_mul, zero_div, add_zero, mul_div_assoc] using hh

end RadialPower.LinearInverse
