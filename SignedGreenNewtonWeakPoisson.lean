import SignedGreenPlanarDistribution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open DifferentialGeometry.Analysis KernelDistribution
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual cutoff Newton potential has the real forcing as its negative
Laplacian on the region where the cutoff sees every support difference. -/
theorem bounded_logPotential_weak_poisson {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) {R : ℝ} (hR : 0≤R)
    (hone : ∀ z : E, ‖z‖≤2*R → χ =ᶠ[𝓝 (planeComplex z)] (fun _=>1))
    {g : E → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, y∉closedBall 0 R → g y=0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hcφ : HasCompactSupport φ)
    (hφs : tsupport φ⊆closedBall 0 R) :
    (∫ x,(∫ y,g y*planarLogKernel χ (x-y))*Laplacian.laplacian φ x) =
      -(∫ x,g x*φ x) := by
  have hk : Integrable (planarLogKernel χ) :=
    integrable_planarLogKernel (hχ.of_le (by simp)) hcχ
  have hLc : Continuous (Laplacian.laplacian φ) :=
    continuous_iff_continuousAt.mpr (fun x=> (hφ.contDiffAt (x:=x)).continuousAt_laplacian)
  have hLs : HasCompactSupport (Laplacian.laplacian φ) :=
    hcφ.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset φ)
  have ht := integral_test_convolution hk hg hLc hLs
  have h0 : χ =ᶠ[𝓝 (0 : ℂ)] (fun _=>1) := by
    simpa only [map_zero,norm_zero] using hone (0 : E) (by simpa using mul_nonneg (by norm_num : (0:ℝ)≤2) hR)
  have hp (y : E) (hy : y∈closedBall 0 R) :
      (∫ t,planarLogKernel χ t*Laplacian.laplacian φ (t+y)) = -φ y := by
    let ψ : E → ℝ := fun t=>φ (t+y)
    have hψ : ContDiff ℝ 2 ψ := hφ.comp (contDiff_id.add contDiff_const)
    have hcψ : HasCompactSupport ψ := hcφ.comp_homeomorph (Homeomorph.addRight y)
    have hL (t : E) : Laplacian.laplacian ψ t = Laplacian.laplacian φ (t+y) := by
      simp only [ψ,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_comp_add_right]
    have hi := (planarLogKernel_laplacian_test hχ hcχ h0 hψ hcψ).2.2
    simp only [hL,ψ,zero_add] at hi
    have hz : (fun t : E=>φ (t+y)*cutoffLogError χ (planeComplex t))=0 := by
      funext t
      by_cases ht : φ (t+y)=0
      · simp only [ht,zero_mul,Pi.zero_apply]
      · have htm : t+y∈tsupport φ := subset_tsupport φ (by exact ht)
        have htR : ‖t+y‖≤R := by simpa using hφs htm
        have hyR : ‖y‖≤R := by simpa using hy
        have hnorm : ‖t‖≤2*R := by
          have hb := norm_sub_le (t+y) y
          simp only [add_sub_cancel_right] at hb
          linarith
        rw [cutoffLogError_eq_zero_of_locally_one (hone t hnorm),mul_zero,Pi.zero_apply]
    rw [hz] at hi
    change (∫ t,planarLogKernel χ t*Laplacian.laplacian φ (t+y)) = -φ y+(∫ t:E,(0:ℝ)) at hi
    rw [integral_zero,add_zero] at hi
    exact hi
  calc
    _ = ∫ y,(∫ t,planarLogKernel χ t*Laplacian.laplacian φ (t+y))*g y := by
      simpa only [mul_comm] using ht
    _ = ∫ y,-(g y*φ y) := by
      apply integral_congr_ae
      filter_upwards [hs] with y hy
      by_cases hym : y∈closedBall 0 R
      · rw [hp y hym]; ring
      · simp only [hy hym,mul_zero,zero_mul,neg_zero]
    _ = _ := integral_neg _

end RadialPower.SignedGreen



