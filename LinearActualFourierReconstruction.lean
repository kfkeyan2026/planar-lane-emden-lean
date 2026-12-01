import LinearActualAngularProfiles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- The genuine restriction of a plane function to a circle. -/
def angularCircleTrace (f : ℂ → ℝ) (hf : Continuous f) (r : ℝ) :
    C(AddCircle (1:ℝ), ℂ) :=
  ⟨fun a => (f (r • fourier (T:=1) 1 a) : ℂ),
    Complex.continuous_ofReal.comp (hf.comp ((fourier (T:=1) 1).continuous.const_smul r))⟩

/-- The two actual real angular profiles are the real and imaginary parts
of the genuine normalized Haar Fourier coefficient. -/
theorem actual_angular_profiles_fourierCoeff {f : ℂ → ℝ} (hf : Continuous f)
    (k : ℤ) (r : ℝ) :
    angularRealProfile f k r = (fourierCoeff (angularCircleTrace f hf r) k).re ∧
    angularImagProfile f k r = (fourierCoeff (angularCircleTrace f hf r) k).im := by
  have hc : Continuous (fun a : AddCircle (1:ℝ) =>
      fourier (T:=1) (-k) a * angularCircleTrace f hf r a) :=
    (fourier (T:=1) (-k)).continuous.mul (angularCircleTrace f hf r).continuous
  have hi := hc.integrable_of_hasCompactSupport (μ:=AddCircle.haarAddCircle)
    (HasCompactSupport.of_compactSpace _)
  constructor
  · simpa only [angularRealProfile,rayAngularAverage,fourierCoeff,smul_eq_mul,
      angularCircleTrace,ContinuousMap.coe_mk,RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_mul,sub_zero,mul_comm] using integral_re hi
  · simpa only [angularImagProfile,rayAngularAverage,fourierCoeff,smul_eq_mul,
      angularCircleTrace,ContinuousMap.coe_mk,RCLike.im_to_complex,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_mul,zero_add,mul_comm] using integral_im hi

/-- Genuine Fourier uniqueness for the actual circle trace. The summability
required by the Fourier reconstruction theorem follows from zero coefficients. -/
theorem actual_angular_profiles_determine_circle {f : ℂ → ℝ} (hf : Continuous f)
    (r : ℝ) (hr : ∀ k : ℤ, angularRealProfile f k r = 0)
    (hi : ∀ k : ℤ, angularImagProfile f k r = 0) :
    ∀ a : AddCircle (1:ℝ), f (r • fourier (T:=1) 1 a) = 0 := by
  have hz (k : ℤ) : fourierCoeff (angularCircleTrace f hf r) k = 0 := by
    apply Complex.ext
    · simpa using (actual_angular_profiles_fourierCoeff hf k r).1.symm.trans (hr k)
    · simpa using (actual_angular_profiles_fourierCoeff hf k r).2.symm.trans (hi k)
  have hs : Summable (fourierCoeff (angularCircleTrace f hf r)) := by
    have heq : fourierCoeff (angularCircleTrace f hf r) = (fun _ : ℤ => (0:ℂ)) := funext hz
    rw [heq]
    exact summable_zero
  intro a
  have hsum := has_pointwise_sum_fourier_series_of_summable hs a
  have he : angularCircleTrace f hf r a = 0 := by
    exact hsum.unique (by simpa only [hz,zero_smul] using (hasSum_zero : HasSum (fun _ : ℤ => (0:ℂ)) 0))
  change (f (r • fourier (T:=1) 1 a) : ℂ) = 0 at he
  exact Complex.ofReal_eq_zero.mp he

/-- Every actual plane point is covered by its norm-radius angular trace. -/
theorem actual_angular_profiles_determine_plane {f : ℂ → ℝ} (hf : Continuous f)
    (hr : ∀ r : ℝ, 0 ≤ r → ∀ k : ℤ, angularRealProfile f k r = 0)
    (hi : ∀ r : ℝ, 0 ≤ r → ∀ k : ℤ, angularImagProfile f k r = 0) :
    ∀ z : ℂ, f z = 0 := by
  intro z
  let a : AddCircle (1:ℝ) := ((z.arg/(2*Real.pi) : ℝ) : AddCircle (1:ℝ))
  have he : fourier (T:=1) 1 a = Complex.exp ((z.arg:ℂ)*Complex.I) := by
    change fourier (T:=1) 1 ((z.arg/(2*Real.pi):ℝ):AddCircle (1:ℝ)) = _
    rw [fourier_coe_apply]
    congr 1
    push_cast
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have hz : ‖z‖ • fourier (T:=1) 1 a = z := by
    rw [he,Complex.real_smul]
    exact Complex.norm_mul_exp_arg_mul_I z
  have h := actual_angular_profiles_determine_circle hf ‖z‖
    (hr ‖z‖ (norm_nonneg z)) (hi ‖z‖ (norm_nonneg z)) a
  rwa [hz] at h

end RadialPower.LinearInverse
