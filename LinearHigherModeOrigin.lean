import LinearActualAngularODE
import LinearModeQuotient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

/-- A genuine C2 Euler mode cannot have a linear centre term unless its
eigenvalue is one.  The source is only required to be continuous from the right. -/
theorem C2_euler_mode_deriv_zero {phi source : ℝ → ℝ} {lam : ℝ}
    (hphi : ContDiff ℝ 2 phi) (hzero : phi 0 = 0)
    (hsource : ContinuousWithinAt source (Ici 0) 0) (hlam : lam ≠ 1)
    (heq : ∀ r > 0, deriv (deriv phi) r =
      -source r - deriv phi r / r + lam * phi r / r ^ 2) :
    deriv phi 0 = 0 := by
  let F := modeQuotientExtension phi
  have hF : Continuous F := (modeQuotientExtension_C1 hphi).continuous
  have hd : Continuous (deriv phi) := hphi.continuous_deriv (by norm_num)
  have hdC : ContDiff ℝ 1 (deriv phi) := hphi.deriv'
  have hdd : Continuous (deriv (deriv phi)) :=
    hdC.continuous_deriv (by norm_num)
  let Q : ℝ → ℝ := fun r =>
    r * deriv (deriv phi) r + deriv phi r + r * source r - lam * F r
  have hQ : ContinuousWithinAt Q (Ici 0) 0 :=
    ((continuous_id.continuousWithinAt.mul hdd.continuousWithinAt).add
      hd.continuousWithinAt |>.add
      (continuous_id.continuousWithinAt.mul hsource)).sub
      (continuous_const.continuousWithinAt.mul hF.continuousWithinAt)
  have he : Q =ᶠ[𝓝[>] 0] (fun _ => (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h := heq r hr
    have hFr : F r = phi r / r :=
      modeQuotientExtension_eq_div hphi hzero (ne_of_gt hr)
    dsimp only [Q]
    rw [hFr]
    have hrne : r ≠ 0 := ne_of_gt hr
    field_simp [hrne] at h ⊢
    nlinarith
  have hlim : Tendsto Q (𝓝[>] 0) (𝓝 (Q 0)) :=
    hQ.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hz : Q 0 = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)
  have hz' : (1-lam) * deriv phi 0 = 0 := by
    simpa [Q,F,modeQuotientExtension_zero,sub_eq_add_neg,mul_add,add_mul] using hz
  exact (mul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr (Ne.symm hlam))

/-- Genuine higher angular modes have the required small-centre quotient;
this conclusion is derived from their actual C2 regularity and ODE. -/
theorem C2_higher_mode_origin {s lam : ℝ} (sol : Solution s)
    {phi psi : ℝ → ℝ} (hphi : ContDiff ℝ 2 phi) (hpsi : ContDiff ℝ 2 psi)
    (hphi0 : phi 0 = 0) (hpsi0 : psi 0 = 0)
    (hmode : EntireAngularMode sol lam phi psi) (hlam : lam ≠ 1) :
    Tendsto (fun r => phi r / r) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun r => psi r / r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hdz := C2_euler_mode_deriv_zero hphi hphi0
    (((Real.continuous_exp.comp_continuousOn sol.equation_v.continuous) 0 (by simp)).mul
      hpsi.continuous.continuousWithinAt)
    hlam (fun r hr => by simpa only [Pi.neg_apply,Pi.mul_apply,Function.comp_apply,neg_mul] using hmode.equation_phi r hr)
  have hdz' := C2_euler_mode_deriv_zero hpsi hpsi0
    (((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous) 0 (by simp)).mul
      hphi.continuous.continuousWithinAt)
    hlam (fun r hr => by simpa only [Pi.neg_apply,Pi.mul_apply,Function.comp_apply,neg_mul] using hmode.equation_psi r hr)
  constructor
  · have h := ((hphi.differentiable (by norm_num) 0).hasDerivAt).tendsto_slope_zero_right
    simpa [hdz,hphi0,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  · have h := ((hpsi.differentiable (by norm_num) 0).hasDerivAt).tendsto_slope_zero_right
    simpa [hdz',hpsi0,smul_eq_mul,div_eq_mul_inv,mul_comm] using h

end RadialPower.LinearInverse
