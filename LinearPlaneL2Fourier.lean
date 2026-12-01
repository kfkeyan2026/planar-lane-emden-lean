import LinearPlaneFourierRotation
import Mathlib.Analysis.Fourier.LpSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology FourierTransform ENNReal
namespace RadialPower.ProjectedLinear
local notation "P" => ℝ × ℝ
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem complexPlane_measurePreserving :
    MeasurePreserving Complex.measurableEquivRealProd (volume : Measure ℂ) μ := by
  simpa only [Measure.volume_eq_prod ℝ ℝ] using Complex.volume_preserving_equiv_real_prod

theorem planeComplex_measurePreserving :
    MeasurePreserving Complex.measurableEquivRealProd.symm μ (volume : Measure ℂ) :=
  complexPlane_measurePreserving.symm

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

def complexPlaneLp : Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ p (volume : Measure ℂ) :=
  Lp.compMeasurePreservingₗᵢ ℂ Complex.measurableEquivRealProd complexPlane_measurePreserving

def planeComplexLp : Lp ℂ p (volume : Measure ℂ) →ₗᵢ[ℂ] Lp ℂ p μ :=
  Lp.compMeasurePreservingₗᵢ ℂ Complex.measurableEquivRealProd.symm planeComplex_measurePreserving

theorem complexPlaneLp_coeFn (f : Lp ℂ p μ) :
    (complexPlaneLp p f : ℂ → ℂ) =ᵐ[volume]
      fun z => f (Complex.measurableEquivRealProd z) :=
  Lp.coeFn_compMeasurePreserving f complexPlane_measurePreserving

theorem planeComplexLp_coeFn (f : Lp ℂ p (volume : Measure ℂ)) :
    (planeComplexLp p f : P → ℂ) =ᵐ[μ]
      fun z => f (Complex.measurableEquivRealProd.symm z) :=
  Lp.coeFn_compMeasurePreserving f planeComplex_measurePreserving

theorem planeComplexLp_complexPlaneLp (f : Lp ℂ p μ) :
    planeComplexLp p (complexPlaneLp p f) = f := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : Complex.measurableEquivRealProd ∘ Complex.measurableEquivRealProd.symm = id :=
    funext Complex.measurableEquivRealProd.apply_symm_apply
  simp only [he,Lp.compMeasurePreserving_id_apply]

theorem complexPlaneLp_planeComplexLp (f : Lp ℂ p (volume : Measure ℂ)) :
    complexPlaneLp p (planeComplexLp p f) = f := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : Complex.measurableEquivRealProd.symm ∘ Complex.measurableEquivRealProd = id :=
    funext Complex.measurableEquivRealProd.symm_apply_apply
  simp only [he,Lp.compMeasurePreserving_id_apply]

/-- The coordinate identification is an isometry of actual Lp classes,
using measures; no claim about the pointwise product norm is involved. -/
def complexPlaneLpEquiv : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p (volume : Measure ℂ) where
  toLinearEquiv :=
    { (complexPlaneLp p).toLinearMap with
      invFun := planeComplexLp p
      left_inv := planeComplexLp_complexPlaneLp p
      right_inv := complexPlaneLp_planeComplexLp p }
  norm_map' := (complexPlaneLp p).norm_map

/-- The actual Euclidean L2 Fourier transform on product-measure coordinates. -/
def planeFourierL2 : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  (complexPlaneLpEquiv 2).trans
    ((Lp.fourierTransformₗᵢ ℂ ℂ).trans (complexPlaneLpEquiv 2).symm)

theorem planeFourierL2_apply (f : Lp ℂ 2 μ) :
    planeFourierL2 f = planeComplexLp 2 (𝓕 (complexPlaneLp 2 f)) := rfl

theorem planeFourierL2_norm (f : Lp ℂ 2 μ) : ‖planeFourierL2 f‖ = ‖f‖ :=
  planeFourierL2.norm_map f

/-- The raw coordinate kernel is exactly the genuine Fourier kernel on
the Euclidean complex plane, transported by the volume-preserving map. -/
theorem actualPlaneFourier_eq_complex (f : P → ℂ) (ξ : P) :
    actualPlaneFourier f ξ =
      𝓕 (fun z : ℂ => f (Complex.measurableEquivRealProd z))
        (Complex.measurableEquivRealProd.symm ξ) := by
  unfold actualPlaneFourier
  rw [← complexPlane_measurePreserving.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding]
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with z
  simp [Complex.inner,Complex.mul_re,smul_eq_mul]

end RadialPower.ProjectedLinear
