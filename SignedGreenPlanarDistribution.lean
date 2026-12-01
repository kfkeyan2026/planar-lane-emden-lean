import SignedGreenLogDistribution
import SignedGreenLogKernel
import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open DifferentialGeometry.Analysis KernelDistribution
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The tested delta-source identity holds for the literal physical-plane
kernel, by the actual volume-preserving plane-complex isometry. -/
theorem planarLogKernel_laplacian_test {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hone : χ =ᶠ[𝓝 (0 : ℂ)] (fun _=>1))
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun x=>planarLogKernel χ x*Laplacian.laplacian φ x) ∧
    Integrable (fun x=>φ x*cutoffLogError χ (planeComplex x)) ∧
    (∫ x,planarLogKernel χ x*Laplacian.laplacian φ x) =
      -φ 0+∫ x,φ x*cutoffLogError χ (planeComplex x) := by
  let ψ : ℂ → ℝ := φ ∘ planeComplex.symm
  have hψ : ContDiff ℝ 2 ψ := hφ.comp planeComplex.symm.toContinuousLinearEquiv.contDiff
  have hcψ : HasCompactSupport ψ := hcφ.comp_homeomorph planeComplex.symm.toHomeomorph
  have hl (z : ℂ) : Laplacian.laplacian ψ z=Laplacian.laplacian φ (planeComplex.symm z) :=
    planeComplex.symm.laplacian_comp φ z
  have hm : MeasurePreserving planeComplex volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  have he : MeasurableEmbedding planeComplex := planeComplex.toHomeomorph.measurableEmbedding
  obtain ⟨hi,hj,hid⟩ := integrable_and_integral_truncatedLogKernel_laplacian_test hχ hcχ hone hψ hcψ
  have hi' := hm.integrable_comp_of_integrable hi
  have hj' := hm.integrable_comp_of_integrable hj
  have hLI := hm.integral_comp he (fun z=>truncatedLogKernel χ z*Laplacian.laplacian ψ z)
  have hRI := hm.integral_comp he (fun z=>ψ z*cutoffLogError χ z)
  simp only [hl,ψ,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.map_zero] at hi' hj' hLI hRI hid
  refine ⟨?_,?_,?_⟩
  · simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply,planarLogKernel] using hi'
  · simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using hj'
  ·
    change (∫ x,truncatedLogKernel χ (planeComplex x)*Laplacian.laplacian φ x)=_
    rw [hLI,hid,← hRI]

/-- A locally constant cutoff contributes no error at that actual point. -/
theorem cutoffLogError_eq_zero_of_locally_one {χ : ℂ → ℝ} {z : ℂ}
    (hone : χ =ᶠ[𝓝 z] (fun _=>1)) : cutoffLogError χ z=0 := by
  have hd : fderiv ℝ χ z=0 := by rw [hone.fderiv_eq]; simp
  have hdd : iteratedFDeriv ℝ 2 χ z=0 := by rw [(hone.iteratedFDeriv (𝕜:=ℝ) 2).self_of_nhds,iteratedFDeriv_const_of_ne (by decide : (2:ℕ)≠0)]; rfl
  have hL : Laplacian.laplacian χ z=0 := by
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,hdd]
    simp
  simp only [cutoffLogError,hL,hd,_root_.zero_apply,mul_zero,add_zero]

end RadialPower.SignedGreen



