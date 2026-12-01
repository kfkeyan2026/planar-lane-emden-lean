import SignedGreenSmoothConvolutionJets
import SignedGreenKernelTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff

namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual high derivative of smoothing uses only the first derivative
of the rough function, with its constant part genuinely cancelled. -/
theorem smooth_kernel_convolution_cancel {K N : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (hN : ContDiff ℝ 1 N)
    (n : ℕ) (x : E) (v : Fin (n+2) → E) :
    iteratedFDeriv ℝ (n+2) (fun z => ∫ y : E, N (z-y)*K y) x v =
      ∫ y : E, iteratedFDeriv ℝ (n+1) K y (Fin.tail v) *
        ((fderiv ℝ N (x-y)-fderiv ℝ N x) (v 0)) := by
  have hj := smooth_kernel_convolution_jets_left hK hc hN.continuous.locallyIntegrable (n+2) x
  have hi : Integrable (fun y : E => N (x-y) • iteratedFDeriv ℝ (n+2) K y) volume :=
    ((hN.continuous.comp (continuous_const.sub continuous_id)).smul
      (hK.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top))).integrable_of_hasCompactSupport
        ((hc.iteratedFDeriv (𝕜 := ℝ) (n+2)).smul_left)
  have hjv := congrArg (fun L => L v) hj
  rw [ContinuousMultilinearMap.integral_apply hi] at hjv
  simp only [smul_apply, smul_eq_mul] at hjv
  rw [hjv]
  let J : E → ℝ := fun y => iteratedFDeriv ℝ (n+1) K y (Fin.tail v)
  have hJ := smooth_kernel_jet_component hK hc (n+1) (Fin.tail v)
  have hJ1 : ContDiff ℝ 1 J := hJ.1.of_le (mod_cast le_top)
  have he (y : E) : fderiv ℝ J y (v 0) = iteratedFDeriv ℝ (n+2) K y v :=
    smooth_kernel_jet_component_deriv hK (n+1) v y
  have ht := integral_directional_fderiv_mul_transfer hJ1 hJ.2 hN x (v 0)
  simp_rw [he] at ht
  simp_rw [mul_comm (N (x-_))]
  rw [ht]
  let I : E → ℝ := fun y => iteratedFDeriv ℝ n K y (Fin.tail (Fin.tail v))
  have hI := smooth_kernel_jet_component hK hc n (Fin.tail (Fin.tail v))
  have hI1 : ContDiff ℝ 1 I := hI.1.of_le (mod_cast le_top)
  have hiJ (y : E) : fderiv ℝ I y ((Fin.tail v) 0) = J y :=
    smooth_kernel_jet_component_deriv hK n (Fin.tail v) y
  have hQ : Continuous (fun y => fderiv ℝ N y (v 0)) :=
    (hN.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hh := integral_directional_fderiv_mul_cancel hI1 hI.2 hQ x ((Fin.tail v) 0)
  simp_rw [hiJ] at hh
  simpa only [sub_apply] using hh

end RadialPower.SignedGreen
