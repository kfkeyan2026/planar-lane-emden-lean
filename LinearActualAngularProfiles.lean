import LinearRayAngularAverage
import Mathlib.Analysis.Fourier.AddCircle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def angularRealProfile (f : ℂ → ℝ) (k : ℤ) : ℝ → ℝ :=
  rayAngularAverage (AddCircle.haarAddCircle (T:=1)) f (fourier (T:=1) 1)
    (fun a => (fourier (T:=1) (-k) a).re)

def angularImagProfile (f : ℂ → ℝ) (k : ℤ) : ℝ → ℝ :=
  rayAngularAverage (AddCircle.haarAddCircle (T:=1)) f (fourier (T:=1) 1)
    (fun a => (fourier (T:=1) (-k) a).im)

theorem actual_angular_profiles_C2 {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (k : ℤ) :
    ContDiff ℝ 2 (angularRealProfile f k) ∧ ContDiff ℝ 2 (angularImagProfile f k) := by
  have he := (fourier (T:=1) 1).continuous
  exact ⟨(rayAngularAverage_contDiff_two _ hf he
    (Complex.continuous_re.comp (fourier (T:=1) (-k)).continuous)).1,
    (rayAngularAverage_contDiff_two _ hf he
    (Complex.continuous_im.comp (fourier (T:=1) (-k)).continuous)).1⟩

theorem actual_angular_profiles_bounded {f : ℂ → ℝ} (hf : Continuous f)
    {M : ℝ} (hbound : ∀ z, |f z| ≤ M) (k : ℤ) (r : ℝ) :
    |angularRealProfile f k r| ≤ M ∧ |angularImagProfile f k r| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hbound 0)
  have he := (fourier (T:=1) 1).continuous
  have hreal := Complex.continuous_re.comp (fourier (T:=1) (-k)).continuous
  have himag := Complex.continuous_im.comp (fourier (T:=1) (-k)).continuous
  have hnorm (a : AddCircle (1:ℝ)) : ‖fourier (T:=1) (-k) a‖ = 1 := Circle.norm_coe _
  have hri : Integrable (fun a : AddCircle (1:ℝ) => |(fourier (-k) a).re|)
      AddCircle.haarAddCircle := by
    simpa only [ContinuousMap.coe_mk,mul_one,Function.comp_apply] using SignedGreen.continuous_test_mul_integrable
      AddCircle.haarAddCircle (integrable_const (1:ℝ)) (⟨_,hreal.abs⟩ : C(AddCircle (1:ℝ),ℝ))
  have hii : Integrable (fun a : AddCircle (1:ℝ) => |(fourier (-k) a).im|)
      AddCircle.haarAddCircle := by
    simpa only [ContinuousMap.coe_mk,mul_one,Function.comp_apply] using SignedGreen.continuous_test_mul_integrable
      AddCircle.haarAddCircle (integrable_const (1:ℝ)) (⟨_,himag.abs⟩ : C(AddCircle (1:ℝ),ℝ))
  have hrb : (∫ a : AddCircle (1:ℝ), |(fourier (-k) a).re| ∂AddCircle.haarAddCircle) ≤ 1 := by
    simpa using integral_mono hri (integrable_const (1:ℝ))
      (fun a => (Complex.abs_re_le_norm _).trans_eq (hnorm a))
  have hib : (∫ a : AddCircle (1:ℝ), |(fourier (-k) a).im| ∂AddCircle.haarAddCircle) ≤ 1 := by
    simpa using integral_mono hii (integrable_const (1:ℝ))
      (fun a => (Complex.abs_im_le_norm _).trans_eq (hnorm a))
  exact ⟨(rayAngularAverage_abs_bound _ hf he hreal hbound r).trans
      (by simpa using mul_le_mul_of_nonneg_left hrb hM),
    (rayAngularAverage_abs_bound _ hf he himag hbound r).trans
      (by simpa using mul_le_mul_of_nonneg_left hib hM)⟩

/-- Every genuine nonzero-frequency angular profile vanishes at the origin;
this is proved from the actual Haar translation symmetry of its Fourier test. -/
theorem actual_angular_profiles_zero {f : ℂ → ℝ} {k : ℤ} (hk : k ≠ 0) :
    angularRealProfile f k 0 = 0 ∧ angularImagProfile f k 0 = 0 := by
  have hkn : -k ≠ 0 := neg_ne_zero.mpr hk
  have hr : (∫ a : AddCircle (1:ℝ), (fourier (-k) a).re ∂AddCircle.haarAddCircle) = 0 := by
    apply integral_eq_zero_of_add_right_eq_neg
    intro a
    exact congrArg Complex.re (fourier_add_half_inv_index hkn (by norm_num : (0:ℝ)<1) a)
  have hi : (∫ a : AddCircle (1:ℝ), (fourier (-k) a).im ∂AddCircle.haarAddCircle) = 0 := by
    apply integral_eq_zero_of_add_right_eq_neg
    intro a
    exact congrArg Complex.im (fourier_add_half_inv_index hkn (by norm_num : (0:ℝ)<1) a)
  constructor
  · simp only [angularRealProfile,rayAngularAverage,zero_smul,integral_const_mul,hr,mul_zero]
  · simp only [angularImagProfile,rayAngularAverage,zero_smul,integral_const_mul,hi,mul_zero]

end RadialPower.LinearInverse
