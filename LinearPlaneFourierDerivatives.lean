import LinearPlaneFourierRotation
import Mathlib.Analysis.Fourier.FourierTransformDeriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory
open scoped ContDiff FourierTransform
namespace RadialPower.ProjectedLinear
local notation "P" => ℝ × ℝ
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- The actual coordinate dot product, as a continuous bilinear form.
No inner product is asserted for the product norm. -/
def planeDot : P →L[ℝ] P →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem planeDot_apply (x ξ : P) :
    planeDot x ξ = x.1 * ξ.1 + x.2 * ξ.2 := rfl

theorem actualPlaneFourier_eq_vector (f : P → ℂ) (ξ : P) :
    actualPlaneFourier f ξ =
      VectorFourier.fourierIntegral Real.fourierChar μ planeDot.toLinearMap₁₂ f ξ := by
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  unfold actualPlaneFourier
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, planeDot_apply,
    smul_eq_mul]
  congr 1
  funext x
  rw [mul_comm x.1 ξ.1, mul_comm x.2 ξ.2]

/-- Integration by parts for the actual plane Fourier kernel and the genuine
Fréchet derivative. Integrability of the derivative is an explicit analytic
hypothesis here and is discharged for compact smooth data below. -/
theorem actualPlaneFourier_fderiv {f : P → ℂ}
    (hf : Integrable f μ) (hd : Differentiable ℝ f)
    (hdf : Integrable (fderiv ℝ f) μ) (v ξ : P) :
    actualPlaneFourier (fun x => fderiv ℝ f x v) ξ =
      (2 * (Real.pi : ℂ) * Complex.I * (v.1 * ξ.1 + v.2 * ξ.2 : ℝ)) *
        actualPlaneFourier f ξ := by
  rw [actualPlaneFourier_eq_vector, actualPlaneFourier_eq_vector]
  rw [← Real.fourierIntegral_continuousLinearMap_apply' hdf]
  rw [VectorFourier.fourierIntegral_fderiv planeDot hf hd hdf]
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply,
    ContinuousLinearMap.flip_apply, planeDot_apply, neg_smul,
    Complex.real_smul, smul_eq_mul]
  ring

theorem compactSmooth_fderiv_integrable {f : P → ℂ}
    (hs : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) :
    Integrable (fderiv ℝ f) μ :=
  (hc.fderiv_right (m := 0) (by simp)).continuous.integrable_of_hasCompactSupport (hs.fderiv ℝ)

theorem compactSmooth_fderiv_apply_contDiff {f : P → ℂ}
    (hc : ContDiff ℝ ∞ f) (v : P) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) := by
  exact (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The genuine second directional derivative has the usual Fourier symbol.
All differentiability and integrability hypotheses follow from compact smoothness. -/
theorem actualPlaneFourier_secondFDeriv {f : P → ℂ}
    (hs : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) (v w ξ : P) :
    actualPlaneFourier (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x w) ξ =
      (-4 * (Real.pi : ℂ)^2 * (v.1*ξ.1+v.2*ξ.2 : ℝ) *
        (w.1*ξ.1+w.2*ξ.2 : ℝ)) * actualPlaneFourier f ξ := by
  have hv := compactSmooth_fderiv_apply_contDiff hc v
  rw [actualPlaneFourier_fderiv
    (hv.continuous.integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v))
    (hv.differentiable (by simp))
    (compactSmooth_fderiv_integrable (hs.fderiv_apply ℝ v) hv)]
  rw [actualPlaneFourier_fderiv (hc.continuous.integrable_of_hasCompactSupport hs)
    (hc.differentiable (by simp)) (compactSmooth_fderiv_integrable hs hc)]
  calc
    _ = 4 * (Real.pi : ℂ)^2 * (Complex.I * Complex.I) *
        (v.1*ξ.1+v.2*ξ.2 : ℝ) * (w.1*ξ.1+w.2*ξ.2 : ℝ) * actualPlaneFourier f ξ := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

theorem actualPlaneFourier_add {f g : P → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (ξ : P) :
    actualPlaneFourier (fun x => f x + g x) ξ =
      actualPlaneFourier f ξ + actualPlaneFourier g ξ := by
  unfold actualPlaneFourier
  simp only [mul_add]
  simpa only [mul_add] using
    integral_add (actualPlaneFourier_integrable hf ξ) (actualPlaneFourier_integrable hg ξ)

theorem actualPlaneFourier_neg (f : P → ℂ) (ξ : P) :
    actualPlaneFourier (fun x => -f x) ξ = -actualPlaneFourier f ξ := by
  unfold actualPlaneFourier
  simp only [mul_neg, integral_neg]

/-- Actual second directional differentiation preserves compact smoothness. -/
theorem compactSmooth_secondFDeriv {f : P → ℂ}
    (hs : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) (v w : P) :
    HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x w) ∧
      ContDiff ℝ ∞ (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x w) :=
  ⟨(hs.fderiv_apply ℝ v).fderiv_apply ℝ w,
    compactSmooth_fderiv_apply_contDiff (compactSmooth_fderiv_apply_contDiff hc v) w⟩

/-- The negative sum of the two actual coordinate second derivatives. -/
def planeNegativeLaplacian (f : P → ℂ) (x : P) : ℂ :=
  -(fderiv ℝ (fun y => fderiv ℝ f y (1,0)) x (1,0) +
    fderiv ℝ (fun y => fderiv ℝ f y (0,1)) x (0,1))

theorem compactSmooth_planeNegativeLaplacian {f : P → ℂ}
    (hs : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) :
    HasCompactSupport (planeNegativeLaplacian f) ∧ ContDiff ℝ ∞ (planeNegativeLaplacian f) := by
  have h0 := compactSmooth_secondFDeriv hs hc (1,0) (1,0)
  have h1 := compactSmooth_secondFDeriv hs hc (0,1) (0,1)
  exact ⟨(h0.1.add h1.1).neg, (h0.2.add h1.2).neg⟩

theorem actualPlaneFourier_negativeLaplacian {f : P → ℂ}
    (hs : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) (ξ : P) :
    actualPlaneFourier (planeNegativeLaplacian f) ξ =
      (4 * (Real.pi : ℂ)^2 * (ξ.1^2 + ξ.2^2 : ℝ)) * actualPlaneFourier f ξ := by
  have h0 := compactSmooth_secondFDeriv hs hc (1,0) (1,0)
  have h1 := compactSmooth_secondFDeriv hs hc (0,1) (0,1)
  unfold planeNegativeLaplacian
  rw [actualPlaneFourier_neg,
    actualPlaneFourier_add (h0.2.continuous.integrable_of_hasCompactSupport h0.1)
      (h1.2.continuous.integrable_of_hasCompactSupport h1.1),
    actualPlaneFourier_secondFDeriv hs hc, actualPlaneFourier_secondFDeriv hs hc]
  push_cast
  ring

end RadialPower.ProjectedLinear
