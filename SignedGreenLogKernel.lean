import SignedGreenWeakConvolution
import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.TruncatedGradient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RadialPower.SignedGreen
open DifferentialGeometry.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)

def planeComplex : E ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def planarLogKernel (χ : ℂ → ℝ) (x : E) : ℝ :=
  truncatedLogKernel χ (planeComplex x)

def planarLogGradient (χ : ℂ → ℝ) (x : E) : E :=
  WithLp.toLp 2 (fun i => truncatedLogGradient χ (planeComplex x)
    (planeComplex (EuclideanSpace.single i 1)))

theorem integrable_planarLogKernel {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) : Integrable (planarLogKernel χ) :=
  Complex.orthonormalBasisOneI.measurePreserving_repr_symm.integrable_comp_of_integrable
    (integrable_truncatedLogKernel hχ hc)

theorem integrable_planarLogGradient {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) : Integrable (planarLogGradient χ) := by
  apply Integrable.of_eval_piLp
  intro i
  exact Complex.orthonormalBasisOneI.measurePreserving_repr_symm.integrable_comp_of_integrable
    ((integrable_truncatedLogGradient hχ hc).apply_continuousLinearMap
      (planeComplex (EuclideanSpace.single i 1)))

/-- The logarithmic kernel's proved weak gradient is transported by the actual
volume-preserving plane-complex isometry. -/
theorem planarLogKernel_hasWeakPartial {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => planarLogGradient χ x i)
      (planarLogKernel χ) univ := by
  intro φ hφ hφc _hs
  simp only [Measure.restrict_univ]
  let ψ : ℂ → ℝ := fun z => φ (planeComplex.symm z)
  have hψ : ContDiff ℝ 1 ψ :=
    (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp planeComplex.symm.toContinuousLinearEquiv.contDiff
  have hcψ : HasCompactSupport ψ := hφc.comp_homeomorph planeComplex.symm.toHomeomorph
  let e : E := EuclideanSpace.single i 1
  have hD (x : E) : fderiv ℝ ψ (planeComplex x) (planeComplex e) = fderiv ℝ φ x e := by
    rw [show ψ = φ ∘ planeComplex.symm from rfl,
      fderiv_comp _ (hφ.differentiable (by simp) _) planeComplex.symm.differentiableAt]
    simp only [LinearIsometryEquiv.fderiv,ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.symm_apply_apply]
    change (fderiv ℝ φ x) (planeComplex.symm (planeComplex e)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hm : MeasurePreserving planeComplex volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  have hme : MeasurableEmbedding planeComplex := planeComplex.toHomeomorph.measurableEmbedding
  have hL := hm.integral_comp hme
    (fun z => truncatedLogKernel χ z * fderiv ℝ ψ z (planeComplex e))
  have hR := hm.integral_comp hme
    (fun z => ψ z * truncatedLogGradient χ z (planeComplex e))
  have hw := (integrable_and_integral_truncatedLogKernel_directional_test hχ hc hψ hcψ
    (planeComplex e)).2.2
  have hleft : (∫ x : E, planarLogKernel χ x * fderiv ℝ φ x e) =
      ∫ z : ℂ, truncatedLogKernel χ z * fderiv ℝ ψ z (planeComplex e) := by
    simpa only [hD,planarLogKernel] using hL
  have hright : (∫ x : E, planarLogGradient χ x i * φ x) =
      ∫ z : ℂ, ψ z * truncatedLogGradient χ z (planeComplex e) := by
    simpa only [ψ,planarLogGradient,WithLp.toLp_ofLp,LinearIsometryEquiv.symm_apply_apply,
      mul_comm,e] using hR
  exact hleft.trans (hw.trans (congrArg Neg.neg hright.symm))

/-- The literal logarithmic potential of integrable, merely bounded measurable
data is genuinely C1, with its actual gradient and a uniform operator bound. -/
theorem bounded_planarLogPotential_C1 {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    {g : E → ℝ} (hg : Integrable g) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ y ∂volume, |g y| ≤ M) :
    ContDiff ℝ 1 (fun x => ∫ y, g y * planarLogKernel χ (x-y)) ∧
    (∀ x, HasFDerivAt (fun x => ∫ y, g y * planarLogKernel χ (x-y))
      (innerSL ℝ (∫ y, g y • planarLogGradient χ (x-y))) x) ∧
    (∀ x, ‖fderiv ℝ (fun x => ∫ y, g y * planarLogKernel χ (x-y)) x‖ ≤
      M * ∫ y, ‖planarLogGradient χ y‖) :=
  bounded_convolution_C1_of_integrable_weak_gradient
    (integrable_planarLogKernel hχ hc) (integrable_planarLogGradient hχ hc)
    (planarLogKernel_hasWeakPartial hχ hc) hg hM hb

end RadialPower.SignedGreen
