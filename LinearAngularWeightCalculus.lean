import Mathlib.Analysis.Fourier.AddCircle
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

namespace RadialPower.LinearInverse

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def realAngularWeight (k : ℤ) (t : ℝ) : ℝ :=
  (fourier (T := 1) (-k) (t : AddCircle (1 : ℝ))).re

def imagAngularWeight (k : ℤ) (t : ℝ) : ℝ :=
  (fourier (T := 1) (-k) (t : AddCircle (1 : ℝ))).im

private theorem angular_curve_derivative (k : ℤ) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ => fourier (T := 1) (-k) (y : AddCircle (1 : ℝ)))
      (((-(2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I *
        fourier (T := 1) (-k) (t : AddCircle (1 : ℝ))) t := by
  convert hasDerivAt_fourier (T := 1) (-k) t using 1;
    push_cast; ring

private theorem realAngularWeight_hasDerivAt (k : ℤ) (t : ℝ) :
    HasDerivAt (realAngularWeight k)
      ((2 * Real.pi * (k : ℝ)) * imagAngularWeight k t) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (angular_curve_derivative k t)
  change HasDerivAt (realAngularWeight k)
    (((( -(2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I *
      fourier (T := 1) (-k) (t : AddCircle (1 : ℝ))).re) t at h
  apply h.congr_deriv
  simp only [imagAngularWeight, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem imagAngularWeight_hasDerivAt (k : ℤ) (t : ℝ) :
    HasDerivAt (imagAngularWeight k)
      (-(2 * Real.pi * (k : ℝ)) * realAngularWeight k t) t := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (angular_curve_derivative k t)
  change HasDerivAt (imagAngularWeight k)
    (((( -(2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I *
      fourier (T := 1) (-k) (t : AddCircle (1 : ℝ))).im) t at h
  apply h.congr_deriv
  simp only [realAngularWeight, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem angular_weights_C2 (k : ℤ) :
    ContDiff ℝ 2 (realAngularWeight k) ∧
      ContDiff ℝ 2 (imagAngularWeight k) := by
  have hc : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ)) :=
    Complex.ofRealCLM.contDiff
  have hf : ContDiff ℝ 2
      (fun t : ℝ =>
        fourier (T := 1) (-k) (t : AddCircle (1 : ℝ))) := by
    simp only [fourier_coe_apply]
    fun_prop
  constructor
  · exact Complex.reCLM.contDiff.comp hf
  · exact Complex.imCLM.contDiff.comp hf

theorem angular_weights_second (k : ℤ) (t : ℝ) :
    deriv (deriv (realAngularWeight k)) t =
        -((2 * Real.pi * (k : ℝ)) ^ 2) * realAngularWeight k t ∧
    deriv (deriv (imagAngularWeight k)) t =
        -((2 * Real.pi * (k : ℝ)) ^ 2) * imagAngularWeight k t := by
  have hr : deriv (realAngularWeight k) =
      fun y => (2 * Real.pi * (k : ℝ)) * imagAngularWeight k y :=
    funext fun y => (realAngularWeight_hasDerivAt k y).deriv
  have hi : deriv (imagAngularWeight k) =
      fun y => -(2 * Real.pi * (k : ℝ)) * realAngularWeight k y :=
    funext fun y => (imagAngularWeight_hasDerivAt k y).deriv
  constructor
  · calc
      deriv (deriv (realAngularWeight k)) t =
          (2 * Real.pi * (k : ℝ)) *
            (-(2 * Real.pi * (k : ℝ)) * realAngularWeight k t) := by
        rw [hr]
        exact ((imagAngularWeight_hasDerivAt k t).const_mul
          (2 * Real.pi * (k : ℝ))).deriv
      _ = -((2 * Real.pi * (k : ℝ)) ^ 2) *
          realAngularWeight k t := by ring
  · calc
      deriv (deriv (imagAngularWeight k)) t =
          -(2 * Real.pi * (k : ℝ)) *
            ((2 * Real.pi * (k : ℝ)) * imagAngularWeight k t) := by
        rw [hi]
        exact ((realAngularWeight_hasDerivAt k t).const_mul
          (-(2 * Real.pi * (k : ℝ)))).deriv
      _ = -((2 * Real.pi * (k : ℝ)) ^ 2) *
          imagAngularWeight k t := by ring

theorem angular_weights_periodic_endpoints (k : ℤ) :
    realAngularWeight k 1 = realAngularWeight k 0 ∧
    deriv (realAngularWeight k) 1 = deriv (realAngularWeight k) 0 ∧
    imagAngularWeight k 1 = imagAngularWeight k 0 ∧
    deriv (imagAngularWeight k) 1 = deriv (imagAngularWeight k) 0 := by
  have hr : realAngularWeight k 1 = realAngularWeight k 0 := by
    simp [realAngularWeight, AddCircle.coe_period]
  have hi : imagAngularWeight k 1 = imagAngularWeight k 0 := by
    simp [imagAngularWeight, AddCircle.coe_period]
  refine ⟨hr, ?_, hi, ?_⟩
  · rw [(realAngularWeight_hasDerivAt k 1).deriv,
      (realAngularWeight_hasDerivAt k 0).deriv, hi]
  · rw [(imagAngularWeight_hasDerivAt k 1).deriv,
      (imagAngularWeight_hasDerivAt k 0).deriv, hr]

end

end RadialPower.LinearInverse
