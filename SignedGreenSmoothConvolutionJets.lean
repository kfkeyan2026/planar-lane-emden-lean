import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff Convolution

namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_kernel_convolution_integrable {K : E → F} {f : E → ℝ}
    (hK : Continuous K) (hc : HasCompactSupport K) (hf : LocallyIntegrable f volume)
    (x : E) : Integrable (fun y => f y • K (x-y)) volume := by
  exact hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hK x

theorem smooth_kernel_convolution_hasFDerivAt {K : E → F} {f : E → ℝ}
    (hK : ContDiff ℝ 1 K) (hc : HasCompactSupport K) (hf : LocallyIntegrable f volume)
    (x : E) : HasFDerivAt (fun z => ∫ y : E, f y • K (z-y))
      (∫ y : E, f y • fderiv ℝ K (x-y)) x := by
  exact hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hK x

/-- Literal higher Frechet derivatives of smoothing by an actual compact
smooth kernel. Only local integrability of the other factor is needed. -/
theorem smooth_kernel_convolution_jets [CompleteSpace F] {K : E → F} {f : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (hf : LocallyIntegrable f volume)
    (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun z => ∫ y : E, f y • K (z-y)) x =
      ∫ y : E, f y • iteratedFDeriv ℝ n K (x-y) := by
  induction n generalizing x with
  | zero =>
    have hi := smooth_kernel_convolution_integrable hK.continuous hc hf x
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi).symm
  | succ n ih =>
    have hh : ContDiff ℝ 1 (iteratedFDeriv ℝ n K) :=
      hK.iteratedFDeriv_right (by norm_cast; exact le_top)
    have he : iteratedFDeriv ℝ n (fun z => ∫ y : E, f y • K (z-y)) =
      (fun z => ∫ y : E, f y • iteratedFDeriv ℝ n K (z-y)) := by
      funext z
      exact ih z
    have hd := (smooth_kernel_convolution_hasFDerivAt hh (hc.iteratedFDeriv n) hf x).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he, hd]
    have hi := smooth_kernel_convolution_integrable
      (hh.continuous_fderiv one_ne_zero) ((hc.iteratedFDeriv n).fderiv ℝ) hf x
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi).symm

theorem smooth_kernel_convolution_jets_left [CompleteSpace F] {K : E → F} {f : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (hf : LocallyIntegrable f volume)
    (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun z => ∫ y : E, f (z-y) • K y) x =
      ∫ y : E, f (x-y) • iteratedFDeriv ℝ n K y := by
  have he (J : E → F) (z : E) :
      (∫ y : E, f (z-y) • J y) = ∫ y : E, f y • J (z-y) := by
    have hh := integral_sub_left_eq_self (fun y : E => f y • J (z-y)) volume z
    simpa only [sub_sub_cancel] using hh
  have hfun : (fun z => ∫ y : E, f (z-y) • K y) =
      (fun z => ∫ y : E, f y • K (z-y)) := funext (he K)
  rw [hfun, smooth_kernel_convolution_jets hK hc hf n x]
  have hh := integral_sub_left_eq_self
    (fun y : E => f y • iteratedFDeriv ℝ n K (x-y)) volume x
  simpa only [sub_sub_cancel] using hh.symm

theorem smooth_kernel_jet_component {K : E → F} (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) (n : ℕ) (v : Fin n → E) :
    ContDiff ℝ ∞ (fun y => iteratedFDeriv ℝ n K y v) ∧
      HasCompactSupport (fun y => iteratedFDeriv ℝ n K y v) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F v
  refine ⟨L.contDiff.comp (hK.iteratedFDeriv_right ?_),
    (hc.iteratedFDeriv n).comp_left L.map_zero⟩
  norm_cast

theorem smooth_kernel_jet_component_deriv {K : E → F} (hK : ContDiff ℝ ∞ K)
    (n : ℕ) (v : Fin (n+1) → E) (x : E) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ n K y (Fin.tail v)) x (v 0) =
      iteratedFDeriv ℝ (n+1) K x v := by
  exact (hK.contDiffAt.differentiableAt_iteratedFDeriv
    (by norm_cast; exact WithTop.coe_lt_top n)).iteratedFDeriv_succ_apply_left'.symm

end RadialPower.SignedGreen
