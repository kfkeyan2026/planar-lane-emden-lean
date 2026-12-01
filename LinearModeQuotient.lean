import Mathlib
import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

noncomputable section

namespace RadialPower.LinearInverse

open Set
open DifferentialGeometry.Integral

def modeQuotientExtension (f : ℝ → ℝ) : ℝ → ℝ :=
  DifferentialGeometry.Integral.radialIntegral 0 (deriv f)

private theorem deriv_C1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  change ContDiff ℝ (1 + 1) f at hf
  exact hf.deriv'

private theorem starConvex_univ_zero :
    StarConvex ℝ (0 : ℝ) (univ : Set ℝ) := by
  simp [StarConvex]

theorem modeQuotientExtension_C1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (modeQuotientExtension f) := by
  have h := contDiffOn_radialIntegral 1 0 isOpen_univ
    starConvex_univ_zero (deriv_C1 hf).contDiffOn
  convert! (contDiffOn_univ.mp h) using 1

theorem modeQuotientExtension_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (r : ℝ) :
    r * modeQuotientExtension f r = f r - f 0 := by
  have havg :
      r * modeQuotientExtension f r = ∫ s in (0 : ℝ)..r, deriv f s := by
    simpa [modeQuotientExtension, smul_eq_mul] using
      pow_smul_radialIntegral_smul 0 (deriv f) (1 : ℝ) r
  rw [havg]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => ((hf.differentiable (by norm_num)) x).hasDerivAt)
    ((deriv_C1 hf).continuous.intervalIntegrable 0 r)

theorem modeQuotientExtension_zero (f : ℝ → ℝ) :
    modeQuotientExtension f 0 = deriv f 0 := by
  simp [modeQuotientExtension, radialIntegral_zero]

theorem modeQuotientExtension_deriv_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    deriv (modeQuotientExtension f) 0 = deriv (deriv f) 0 / 2 := by
  have hd := hasFDerivAt_radialIntegral 0 isOpen_univ
    starConvex_univ_zero (deriv_C1 hf).contDiffOn (mem_univ (0 : ℝ))
  change deriv (radialIntegral 0 (deriv f)) 0 = deriv (deriv f) 0 / 2
  rw [hd.hasDerivAt.deriv, radialIntegral_zero]
  change (2 : ℝ)⁻¹ * deriv (deriv f) 0 = deriv (deriv f) 0 / 2
  ring

theorem modeQuotientExtension_eq_div {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hzero : f 0 = 0) {r : ℝ} (hr : r ≠ 0) :
    modeQuotientExtension f r = f r / r := by
  apply (eq_div_iff hr).2
  simpa [hzero, mul_comm] using modeQuotientExtension_mul hf r

end RadialPower.LinearInverse
