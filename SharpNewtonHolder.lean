import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.CutoffPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Convolution NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis

/-- The literal cutoff Newton convolution has a genuine Holder Hessian, proved
from its actual weak Poisson identity, with no Hessian regularity input. -/
theorem cutoffLogPotential_holder_hessian
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hχone : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℝ))
    {f : ℂ → ℝ} (hcf : HasCompactSupport f) {α K : ℝ≥0}
    (hf : HolderWith K α f) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ContDiff ℝ 2 (cutoffLogPotential χ f) ∧
      HolderWith C α (iteratedFDeriv ℝ 2 (cutoffLogPotential χ f)) := by
  have hfc := hf.continuous hα
  have hk := integrable_truncatedLogKernel (hχ.of_le (by simp)) hcχ
  have hv : Continuous (cutoffLogPotential χ f) :=
    hcf.continuous_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) hk.locallyIntegrable hfc
  have hck : HasCompactSupport (truncatedLogKernel χ) := by
    have h : HasCompactSupport (fun z : ℂ => χ z * Real.log ‖z‖) := hcχ.mul_right
    exact h.mul_left
  have hcv : HasCompactSupport (cutoffLogPotential χ f) :=
    hck.convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hcf
  let e : ℂ → ℝ := cutoffLogError χ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have he : ContDiff ℝ ∞ e := (hasCompactSupport_cutoffLogError hcχ).contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_cutoffLogError hχ hχone) hfc.locallyIntegrable
  have hce : HasCompactSupport e := (hasCompactSupport_cutoffLogError hcχ).convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) hcf
  obtain ⟨M, L, hM, hHe⟩ := Schauder.exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    (he.of_le (by simp)) hce hα1.le
  obtain ⟨B, hB⟩ := hcf.exists_bound_of_continuous hfc
  have hbound : ∀ z : ℂ, ‖-f z + e z‖ ≤ B + M := by
    intro z
    exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add (hB z) (hM z))
  have hHolder : HolderWith (L + K) α (fun z : ℂ => -f z + e z) := by
    have hh : HolderWith (L + K) α (fun z : ℂ => e z - f z) :=
      Schauder.holderWith_sub hHe hf
    simpa only [sub_eq_add_neg, add_comm] using hh
  exact exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian hv hcv hbound
    (fun φ hφ hcφ => weak_laplacian_cutoffLogPotential hχ hcχ hχone hfc hcf φ hφ hcφ)
    hα hα1 hHolder

/-- On every bounded region the actual uncut logarithmic potential equals a
globally C2 function with a genuine Holder Hessian. The density is only Holder. -/
theorem logarithmicPotential_C2_holder_extension
    {S : Set ℂ} (hS : Bornology.IsBounded S)
    {f : ℂ → ℝ} (hcf : HasCompactSupport f) {α K : ℝ≥0}
    (hf : HolderWith K α f) (hα : 0 < α) (hα1 : α < 1) :
    ∃ N : ℂ → ℝ, ∃ C : ℝ≥0, ContDiff ℝ 2 N ∧
      HolderWith C α (iteratedFDeriv ℝ 2 N) ∧
      EqOn N (logarithmicPotential f) S := by
  obtain ⟨R, hR, hball⟩ := (hS.union hcf.isBounded).subset_closedBall_lt 0 (0 : ℂ)
  let χ : ContDiffBump (0 : ℂ) := ⟨2 * R, 3 * R, by positivity, by linarith⟩
  obtain ⟨C, hN, hH⟩ := cutoffLogPotential_holder_hessian χ.contDiff χ.hasCompactSupport
    χ.eventuallyEq_one hcf hf hα hα1
  refine ⟨cutoffLogPotential χ f, C, hN, hH, ?_⟩
  intro x hx
  unfold cutoffLogPotential logarithmicPotential
  rw [convolution_eq_swap, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ tsupport f
    · have hxR : ‖x‖ ≤ R := by simpa using hball (Or.inl hx)
      have hyR : ‖y‖ ≤ R := by simpa using hball (Or.inr hy)
      have hxy : χ (x - y) = 1 := χ.one_of_mem_closedBall (by
        simp only [mem_closedBall, dist_zero_right]
        exact (norm_sub_le x y).trans (by linarith))
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, truncatedLogKernel, hxy,
        one_mul, one_div]
      ring
    · dsimp only
      rw [image_eq_zero_of_notMem_tsupport hy]
      simp

end RadialPower.SharpSchauder
