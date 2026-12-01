import PaperRiemannLogCutoff
import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.FundamentalSolution
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Complex InnerProductSpace
open scoped Topology ContDiff ComplexConjugate
namespace PlanarArxiv.Conformal

/-- Real gradient coordinates recover the genuine logarithmic complex
derivative, with the Cauchy--Riemann sign on the imaginary coordinate. -/
theorem log_norm_derivative_coordinates {f : ℂ → ℂ} {x d : ℂ}
    (hf : HasDerivAt f d x) (hne : f x ≠ 0) :
    (fderiv ℝ (fun y => Real.log ‖f y‖) x 1 : ℂ) -
      Complex.I * (fderiv ℝ (fun y => Real.log ‖f y‖) x Complex.I : ℂ) = d / f x := by
  have hd := (DifferentialGeometry.Analysis.hasFDerivAt_log_norm_complex hne).comp x
    hf.complexToReal_fderiv
  change HasFDerivAt (fun y => Real.log ‖f y‖) _ x at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    one_apply_eq_self,smul_eq_mul,innerSL_apply_apply,Complex.inner,mul_one]
  change (((‖f x‖^2)⁻¹ * (d * conj (f x)).re : ℝ) : ℂ) -
    Complex.I * (((‖f x‖^2)⁻¹ * (d * Complex.I * conj (f x)).re : ℝ) : ℂ) = d / f x
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im,
      zero_mul,mul_zero,mul_one,zero_sub,sub_zero,Complex.div_re]
    rw [Complex.normSq_eq_norm_sq]
    ring
  · simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im,
      mul_zero,mul_one,zero_add,add_zero,Complex.div_im,Complex.mul_re,zero_sub]
    rw [Complex.normSq_eq_norm_sq]
    ring

/-- Equivalent form used to reconstruct the inverse map's derivative from
the real differential of the logarithmic modulus. -/
theorem derivative_from_log_norm {f : ℂ → ℂ} {x d : ℂ}
    (hf : HasDerivAt f d x) (hne : f x ≠ 0) :
    d = f x * ((fderiv ℝ (fun y => Real.log ‖f y‖) x 1 : ℂ) -
      Complex.I * (fderiv ℝ (fun y => Real.log ‖f y‖) x Complex.I : ℂ)) := by
  rw [log_norm_derivative_coordinates hf hne]
  field_simp

end PlanarArxiv.Conformal
