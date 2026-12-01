import LinearActualZeroMode
import RadialShootingUniqueness

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open MeasureTheory RadialShooting RadialPower.LinearInverse

noncomputable section

namespace PlanarArxiv.LogInverse

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem actual_zero_angular_at_center (f : ℂ → ℝ) :
    angularRealProfile f 0 0 = f 0 := by
  simp [angularRealProfile, rayAngularAverage]

theorem actual_zero_angular_vanishes_of_center_zero {s : ℝ}
    (sol : RadialShooting.Solution s) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z = Real.exp (sol.v ‖z‖) * g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z = Real.exp (sol.u ‖z‖) * f z)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    ∀ r ≥ 0, angularRealProfile f 0 r = 0 ∧ angularRealProfile g 0 r = 0 ∧
      angularImagProfile f 0 r = 0 ∧ angularImagProfile g 0 r = 0 := by
  have hm := entire_PDE_real_angular_mode sol hf hg hPDEf hPDEg 0
  let F : RadialKernelSolution sol :=
    RadialKernelSolution.ofClassical sol (angularRealProfile f 0) (angularRealProfile g 0)
      (fun r _ => (actual_angular_profiles_C2 hf 0).1.contDiffAt)
      (fun r _ => (actual_angular_profiles_C2 hg 0).1.contDiffAt)
      (by
        intro r hr
        have h := hm.equation_phi r hr
        norm_num only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0),
          zero_mul, zero_div, add_zero] at h
        linarith)
      (by
        intro r hr
        have h := hm.equation_psi r hr
        norm_num only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0),
          zero_mul, zero_div, add_zero] at h
        linarith)
  have hphi0 : F.phi 0 = 0 := (actual_zero_angular_at_center f).trans hf0
  have hpsi0 : F.psi 0 = 0 := (actual_zero_angular_at_center g).trans hg0
  intro r hr
  have hbound := pair_difference_bound F.equation_phi F.equation_psi
    (C := 1 + Real.exp s) (by positivity) hr (by
      intro t ht
      have hcentral := sol.decrease_and_tendsto.2.2.1 t ht
      have hu := Real.exp_le_exp.mpr hcentral.1
      have hv := Real.exp_le_exp.mpr hcentral.2
      rw [Real.exp_zero] at hv
      simp only [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hpsi := mul_le_mul_of_nonneg_right hv (abs_nonneg (F.psi t))
      have hphi := mul_le_mul_of_nonneg_right hu (abs_nonneg (F.phi t))
      nlinarith [abs_nonneg (F.phi t),
        mul_nonneg (Real.exp_pos s).le (abs_nonneg (F.psi t))])
  simp only [hphi0, hpsi0, abs_zero, add_zero, zero_mul] at hbound
  have hphi : |F.phi r| = 0 := by
    linarith [abs_nonneg (F.phi r), abs_nonneg (F.psi r)]
  have hpsi : |F.psi r| = 0 := by
    linarith [abs_nonneg (F.phi r), abs_nonneg (F.psi r)]
  exact ⟨abs_eq_zero.mp hphi, abs_eq_zero.mp hpsi,
    actual_imag_zero_frequency f r, actual_imag_zero_frequency g r⟩

end PlanarArxiv.LogInverse
