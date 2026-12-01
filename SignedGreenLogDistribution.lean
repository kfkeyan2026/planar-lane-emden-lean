import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.TruncatedGradient
import Mathlib

/- Exact mathematical declaration block extracted from the pinned upstream
CutoffPoisson.lean, from cutoffLogError through the tested Laplacian identity.
Imports and namespace are isolated to avoid unrelated Schauder imports.
Two finite-order inequalities use explicit WithTop coercion for Lean 4.33.1 compatibility.
Upstream commit: fd2f07fba4c6c102ba626c59153ad98da8f0d442. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff Convolution NNReal RealInnerProductSpace
namespace RadialPower.SignedGreen.KernelDistribution
open DifferentialGeometry.Analysis

/-- The literal annular error in the Laplacian of the cutoff logarithm. -/
def cutoffLogError (χ : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(2 * Real.pi)⁻¹ * (Real.log ‖z‖ * Laplacian.laplacian χ z +
    2 * (‖z‖ ^ 2)⁻¹ * fderiv ℝ χ z z)

private theorem contDiff_laplacian {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (Laplacian.laplacian χ) := by
  have hdd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ)) :=
    (hχ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have he : Laplacian.laplacian χ = fun z => fderiv ℝ (fderiv ℝ χ) z 1 1 +
      fderiv ℝ (fderiv ℝ χ) z Complex.I Complex.I :=
    funext (laplacian_complex_eq_fderiv χ)
  rw [he]
  exact ((hdd.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((hdd.clm_apply contDiff_const).clm_apply contDiff_const)

private theorem partial_contDiff {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (v : ℂ) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ χ z v) :=
  (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem derivatives_zero_near_zero {χ : ℂ → ℝ}
    (hχ : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ χ z = 0 ∧ Laplacian.laplacian χ z = 0 := by
  have hD : fderiv ℝ χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ →L[ℝ] ℝ) := by
    filter_upwards [hχ.fderiv (𝕜 := ℝ)] with z hz
    simpa only [fderiv_const_apply] using hz
  have hDD := hD.fderiv (𝕜 := ℝ)
  filter_upwards [hD, hDD] with z hz hzz
  rw [fderiv_const_apply] at hzz
  refine ⟨hz, ?_⟩
  simp only [laplacian_complex_eq_fderiv, hzz, _root_.zero_apply, add_zero]

theorem cutoffLogError_eq_zero_near_zero {χ : ℂ → ℝ}
    (hχ : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ)) :
    cutoffLogError χ =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
  filter_upwards [derivatives_zero_near_zero hχ] with z hz
  simp only [cutoffLogError, hz.1, hz.2, _root_.zero_apply, mul_zero, add_zero]

theorem contDiff_cutoffLogError {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχone : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ)) :
    ContDiff ℝ ∞ (cutoffLogError χ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq (cutoffLogError_eq_zero_near_zero hχone)
  · have hn : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖) z := contDiffAt_id.norm ℝ hz
    have hlog := hn.log (norm_ne_zero_iff.mpr hz)
    have hinv := (hn.pow 2).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    exact contDiffAt_const.mul
      ((hlog.mul (contDiff_laplacian hχ).contDiffAt).add
        ((contDiffAt_const.mul hinv).mul
          ((hχ.fderiv_right (m := ∞) (by simp)).contDiffAt.clm_apply contDiffAt_id)))

theorem hasCompactSupport_cutoffLogError {χ : ℂ → ℝ}
    (hcχ : HasCompactSupport χ) : HasCompactSupport (cutoffLogError χ) := by
  apply hcχ.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport χ)
  intro z hz
  contrapose! hz
  have hL : Laplacian.laplacian χ z = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hz (tsupport_laplacian_subset χ h))
  simp [Function.mem_support, cutoffLogError, hL, fderiv_of_notMem_tsupport ℝ hz]

private theorem hasCompactSupport_truncatedLogKernel {χ : ℂ → ℝ}
    (hcχ : HasCompactSupport χ) : HasCompactSupport (truncatedLogKernel χ) := by
  have h : HasCompactSupport (fun z : ℂ => χ z * Real.log ‖z‖) := hcχ.mul_right
  exact h.mul_left

private theorem realLinear_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  rfl

private theorem fderiv_partial {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (z v w : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ χ y v) z w = fderiv ℝ (fderiv ℝ χ) z w v := by
  rw [fderiv_clm_apply ((hχ.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) z) (differentiableAt_const v)]
  simp

private theorem laplacian_product {χ φ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hφ : ContDiff ℝ 2 φ) (z : ℂ) :
    Laplacian.laplacian (fun y => χ y * φ y) z =
      χ z * Laplacian.laplacian φ z + Laplacian.laplacian χ z * φ z +
        2 * (fderiv ℝ χ z 1 * fderiv ℝ φ z 1 +
          fderiv ℝ χ z Complex.I * fderiv ℝ φ z Complex.I) := by
  have he := congrArg (fderiv ℝ φ z)
    (Complex.orthonormalBasisOneI.sum_repr' (gradient χ z))
  simp only [inner_gradient_right, conj_trivial, Fin.sum_univ_two,
    Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  simp only [map_add, map_smul, smul_eq_mul] at he
  have h := (hχ.contDiffAt (x := z)).laplacian_fun_smul (hφ.contDiffAt (x := z))
  simp only [smul_eq_mul] at h
  rw [← he] at h
  exact h.trans (by ring)

private theorem cutoffLogError_as_partials {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (z : ℂ) :
    cutoffLogError χ z =
      2 * (truncatedLogGradient (fun y => fderiv ℝ χ y 1) z 1 +
        truncatedLogGradient (fun y => fderiv ℝ χ y Complex.I) z Complex.I) -
      truncatedLogKernel (Laplacian.laplacian χ) z := by
  change -(2 * Real.pi)⁻¹ * (Real.log ‖z‖ * Laplacian.laplacian χ z +
      2 * (‖z‖ ^ 2)⁻¹ * fderiv ℝ χ z z) =
    2 * (-(2 * Real.pi)⁻¹ *
      (Real.log ‖z‖ * fderiv ℝ (fun y => fderiv ℝ χ y 1) z 1 +
        fderiv ℝ χ z 1 * ((‖z‖ ^ 2)⁻¹ * ⟪z, (1 : ℂ)⟫_ℝ)) +
      -(2 * Real.pi)⁻¹ *
      (Real.log ‖z‖ * fderiv ℝ (fun y => fderiv ℝ χ y Complex.I) z Complex.I +
        fderiv ℝ χ z Complex.I * ((‖z‖ ^ 2)⁻¹ * ⟪z, Complex.I⟫_ℝ))) -
      -(2 * Real.pi)⁻¹ * (Laplacian.laplacian χ z * Real.log ‖z‖)
  rw [fderiv_partial hχ, fderiv_partial hχ, laplacian_complex_eq_fderiv,
    realLinear_apply (fderiv ℝ χ z) z]
  simp [real_inner_eq_re_inner]
  ring

/-- The actual cutoff logarithm has a delta source and its explicitly computed
smooth cutoff error. Both displayed scalar integrands are proved integrable. -/
theorem integrable_and_integral_truncatedLogKernel_laplacian_test
    {χ φ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hχone : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ))
    (hφ : ContDiff ℝ 2 φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun z : ℂ => truncatedLogKernel χ z * Laplacian.laplacian φ z) ∧
    Integrable (fun z : ℂ => φ z * cutoffLogError χ z) ∧
    (∫ z : ℂ, truncatedLogKernel χ z * Laplacian.laplacian φ z) =
      -φ 0 + ∫ z : ℂ, φ z * cutoffLogError χ z := by
  let d₁ (z : ℂ) := fderiv ℝ χ z 1
  let d₂ (z : ℂ) := fderiv ℝ χ z Complex.I
  let a (z : ℂ) := truncatedLogKernel χ z * Laplacian.laplacian φ z
  let b (z : ℂ) := truncatedLogKernel (Laplacian.laplacian χ) z * φ z
  let p₁ (z : ℂ) := truncatedLogKernel d₁ z * fderiv ℝ φ z 1
  let p₂ (z : ℂ) := truncatedLogKernel d₂ z * fderiv ℝ φ z Complex.I
  let q₁ (z : ℂ) := φ z * truncatedLogGradient d₁ z 1
  let q₂ (z : ℂ) := φ z * truncatedLogGradient d₂ z Complex.I
  have hd₁ := partial_contDiff hχ (1 : ℂ)
  have hd₂ := partial_contDiff hχ Complex.I
  have hi₁ := integrable_and_integral_truncatedLogKernel_directional_test
    (hd₁.of_le (by simp)) (hcχ.fderiv_apply ℝ 1) (hφ.of_le (by norm_num)) hcφ 1
  have hi₂ := integrable_and_integral_truncatedLogKernel_directional_test
    (hd₂.of_le (by simp)) (hcχ.fderiv_apply ℝ Complex.I)
    (hφ.of_le (by norm_num)) hcφ Complex.I
  change Integrable p₁ ∧ Integrable q₁ ∧ (∫ z, p₁ z) = -(∫ z, q₁ z) at hi₁
  change Integrable p₂ ∧ Integrable q₂ ∧ (∫ z, p₂ z) = -(∫ z, q₂ z) at hi₂
  have ha : Integrable a := by
    have hi := locallyIntegrable_log_norm_complex.integrable_smul_right_of_hasCompactSupport
      (hχ.continuous.mul (continuous_laplacian_complex hφ)) hcχ.mul_right
    convert hi.const_mul (-(2 * Real.pi)⁻¹) using 1
    ext z
    dsimp [a, truncatedLogKernel]
    ring
  have hb : Integrable b := by
    have hcL : HasCompactSupport (Laplacian.laplacian χ) :=
      hcχ.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset χ)
    have hi := locallyIntegrable_log_norm_complex.integrable_smul_right_of_hasCompactSupport
      ((contDiff_laplacian hχ).continuous.mul hφ.continuous)
      hcL.mul_right
    convert hi.const_mul (-(2 * Real.pi)⁻¹) using 1
    ext z
    dsimp [b, truncatedLogKernel]
    ring
  have hexp : (fun z : ℂ => -(2 * Real.pi)⁻¹ *
      (Real.log ‖z‖ * Laplacian.laplacian (fun y => χ y * φ y) z)) =
      fun z => a z + b z + 2 * (p₁ z + p₂ z) := by
    funext z
    rw [laplacian_product (hχ.of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) hφ]
    dsimp only [a, b, p₁, p₂, d₁, d₂, truncatedLogKernel]
    ring
  have herr : (fun z : ℂ => φ z * cutoffLogError χ z) =
      fun z => 2 * (q₁ z + q₂ z) - b z := by
    funext z
    rw [cutoffLogError_as_partials hχ]
    dsimp only [q₁, q₂, d₁, d₂, b]
    ring
  have hierr : Integrable (fun z : ℂ => φ z * cutoffLogError χ z) := by
    rw [herr]
    exact ((hi₁.2.1.add hi₂.2.1).const_mul 2).sub hb
  have hfund := integral_log_norm_mul_laplacian (f := fun y => χ y * φ y) hcχ.mul_right
    ((hχ.of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) : ContDiff ℝ 2 χ).mul hφ)
  change (∫ z : ℂ, Real.log ‖z‖ * Laplacian.laplacian (fun y => χ y * φ y) z) =
    (2 * Real.pi) * (χ 0 * φ 0) at hfund
  have hχ0 : χ 0 = 1 := hχone.self_of_nhds
  have hfund' : (∫ z : ℂ, -(2 * Real.pi)⁻¹ *
      (Real.log ‖z‖ * Laplacian.laplacian (fun y => χ y * φ y) z)) = -φ 0 := by
    rw [integral_const_mul, hfund, hχ0, one_mul]
    field_simp [Real.pi_ne_zero]
  rw [hexp, integral_add (f := fun z : ℂ => a z + b z)
    (g := fun z => 2 * (p₁ z + p₂ z)) (ha.add hb) ((hi₁.1.add hi₂.1).const_mul 2),
    integral_add ha hb, integral_const_mul, integral_add hi₁.1 hi₂.1,
    hi₁.2.2, hi₂.2.2] at hfund'
  refine ⟨ha, hierr, ?_⟩
  rw [herr, integral_sub (f := fun z : ℂ => 2 * (q₁ z + q₂ z))
    ((hi₁.2.1.add hi₂.2.1).const_mul 2) hb,
    integral_const_mul, integral_add hi₁.2.1 hi₂.2.1]
  change (∫ z, a z) = _
  linarith


end RadialPower.SignedGreen.KernelDistribution

