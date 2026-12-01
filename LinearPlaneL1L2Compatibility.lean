import LinearPlaneL2Fourier
import LinearFourierL1L2Compatibility

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology FourierTransform ENNReal
namespace RadialPower.ProjectedLinear
local notation "P" => ℝ × ℝ
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- The coordinate L2 Fourier transform agrees with the explicit original
plane integral on every actual L1 intersection L2 datum. -/
theorem planeFourierL2_coeFn_eq_of_integrable {f : P → ℂ}
    (hf1 : Integrable f μ) (hf2 : MemLp f 2 μ) :
    (planeFourierL2 (hf2.toLp f) : P → ℂ) =ᵐ[μ] actualPlaneFourier f := by
  let g : ℂ → ℂ := f ∘ Complex.measurableEquivRealProd
  have hg1 : Integrable g (volume : Measure ℂ) :=
    complexPlane_measurePreserving.integrable_comp_of_integrable hf1
  have hg2 : MemLp g 2 (volume : Measure ℂ) :=
    hf2.comp_measurePreserving complexPlane_measurePreserving
  have he : complexPlaneLp 2 (hf2.toLp f) = hg2.toLp g :=
    Lp.toLp_compMeasurePreserving hf2 complexPlane_measurePreserving
  have hraw := fourier_L2_coeFn_eq_of_integrable hg1 hg2
  have hpull := planeComplex_measurePreserving.quasiMeasurePreserving.ae_eq_comp hraw
  rw [planeFourierL2_apply,he]
  apply (planeComplexLp_coeFn 2 (𝓕 (hg2.toLp g))).trans
  filter_upwards [hpull] with ξ hξ
  change (𝓕 (hg2.toLp g) : Lp ℂ 2 (volume : Measure ℂ))
    (Complex.measurableEquivRealProd.symm ξ) = _
  calc
    _ = 𝓕 g (Complex.measurableEquivRealProd.symm ξ) := hξ
    _ = actualPlaneFourier f ξ := (actualPlaneFourier_eq_complex f ξ).symm

theorem actualPlaneFourier_memLp_two {f : P → ℂ}
    (hf1 : Integrable f μ) (hf2 : MemLp f 2 μ) :
    MemLp (actualPlaneFourier f) 2 μ :=
  (memLp_congr_ae (planeFourierL2_coeFn_eq_of_integrable hf1 hf2)).mp
    (Lp.memLp (planeFourierL2 (hf2.toLp f)))

end RadialPower.ProjectedLinear
