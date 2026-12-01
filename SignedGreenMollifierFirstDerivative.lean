import SignedGreenMollifierCancellation
import SignedGreenMollifierFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff Convolution

namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem smooth_kernel_convolution_fderiv {K N : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (hN : ContDiff ℝ 1 N)
    (x : E) : fderiv ℝ (fun z => ∫ y : E, N (z-y)*K y) x =
      ∫ y : E, K y • fderiv ℝ N (x-y) := by
  have hi : Integrable (fun y : E => N (x-y) • iteratedFDeriv ℝ 1 K y) volume :=
    ((hN.continuous.comp (continuous_const.sub continuous_id)).smul
      (hK.continuous_iteratedFDeriv (by norm_cast))).integrable_of_hasCompactSupport
        ((hc.iteratedFDeriv (𝕜 := ℝ) 1).smul_left)
  have hD : Integrable (fun y : E => K y • fderiv ℝ N (x-y)) volume :=
    (hK.continuous.smul ((hN.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hc.smul_right
  ext v
  have hj := congrArg (fun L => L (fun _ : Fin 1 => v))
    (smooth_kernel_convolution_jets_left hK hc hN.continuous.locallyIntegrable 1 x)
  rw [ContinuousMultilinearMap.integral_apply hi] at hj
  simp only [iteratedFDeriv_one_apply, smul_apply, smul_eq_mul] at hj
  rw [hj, ContinuousLinearMap.integral_apply hD]
  have ht := integral_directional_fderiv_mul_transfer (hK.of_le (by norm_cast)) hc hN x v
  simpa only [smul_apply, smul_eq_mul, mul_comm] using ht

theorem mollifier_first_derivative_error {N : E → ℝ} (hN : ContDiff ℝ 1 N)
    {ε H α : ℝ} (hε : 0 < ε) (hH : 0 ≤ H) (hα : 0 ≤ α) (x : E)
    (hh : ∀ y ∈ closedBall x ε, ∀ z ∈ closedBall x ε,
      ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α) :
    ‖fderiv ℝ (fun z => ∫ y : E, N (z-y)*scaledKernel (unitMollifierBump.normed volume) ε y) x
        -fderiv ℝ N x‖ ≤ H*ε^α := by
  let b := scaledMollifierBump ε hε
  let K := b.normed volume
  have hK : ContDiff ℝ ∞ K := b.contDiff_normed
  have hc : HasCompactSupport K := b.hasCompactSupport_normed
  have hm : (∫ y : E, K y) = 1 := b.integral_normed
  have hn (y : E) : 0 ≤ K y := b.nonneg_normed y
  have hDn : Continuous (fun y : E => fderiv ℝ N (x-y)) :=
    (hN.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)
  have hi1 : Integrable (fun y : E => K y • fderiv ℝ N (x-y)) volume :=
    (hK.continuous.smul hDn).integrable_of_hasCompactSupport hc.smul_right
  have hi2 : Integrable (fun y : E => K y • fderiv ℝ N x) volume :=
    (hK.continuous.smul continuous_const).integrable_of_hasCompactSupport hc.smul_right
  have he : (∫ y : E, K y • fderiv ℝ N (x-y))-fderiv ℝ N x =
      ∫ y : E, K y • (fderiv ℝ N (x-y)-fderiv ℝ N x) := by
    simp_rw [smul_sub]
    rw [integral_sub hi1 hi2, integral_smul_const, hm, one_smul]
  rw [← scaledMollifierBump_normed hε]
  change ‖fderiv ℝ (fun z => ∫ y : E, N (z-y)*K y) x-fderiv ℝ N x‖ ≤ _
  rw [smooth_kernel_convolution_fderiv hK hc hN x, he]
  have hi : Integrable (fun y : E => K y*(H*ε^α)) volume := b.integrable_normed.mul_const _
  have hb (y : E) : ‖K y • (fderiv ℝ N (x-y)-fderiv ℝ N x)‖ ≤ K y*(H*ε^α) := by
    by_cases hz : K y = 0
    · simp [hz]
    have hys : y ∈ ball (0 : E) ε := by
      have hp : y ∈ Function.support K := hz
      simpa only [K,b,ContDiffBump.support_normed_eq,scaledMollifierBump] using hp
    have hyn : ‖y‖ ≤ ε := (mem_ball_zero_iff.mp hys).le
    have hxy : x-y ∈ closedBall x ε := by
      simpa only [mem_closedBall_iff_norm,sub_sub_cancel_left,norm_neg] using hyn
    have hdiff : ‖fderiv ℝ N (x-y)-fderiv ℝ N x‖ ≤ H*ε^α := by
      have hh' := hh (x-y) hxy x (mem_closedBall_self hε.le)
      simp only [sub_sub_cancel_left,norm_neg] at hh'
      exact hh'.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hyn hα) hH)
    rw [norm_smul,Real.norm_of_nonneg (hn y)]
    exact mul_le_mul_of_nonneg_left hdiff (hn y)
  have he' := norm_integral_le_of_norm_le hi (ae_of_all _ hb)
  simpa only [integral_mul_const,hm,one_mul] using he'

end RadialPower.SignedGreen
