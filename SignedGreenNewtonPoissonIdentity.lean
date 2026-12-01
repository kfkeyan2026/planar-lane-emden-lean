import SignedGreenNewtonWeakPoisson
import SignedGreenNewtonPotential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open DifferentialGeometry.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal uncut Newton potential has its actual negative-Laplacian
source, as a true tested integral identity on the full support ball. -/
theorem newtonPotential_laplacian_test_ball {R : ℝ} (hR : 0<R)
    {g : E → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, y∉closedBall 0 R → g y=0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hcφ : HasCompactSupport φ)
    (hφs : tsupport φ⊆closedBall 0 R) :
    (∫ x,newtonPotential g x*Laplacian.laplacian φ x)=-(∫ x,g x*φ x) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨3*R,4*R,by positivity,by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contDiff
  have hone (z : E) (hz : ‖z‖≤2*R) : χ =ᶠ[𝓝 (planeComplex z)] (fun _=>1) := by
    apply χ.eventuallyEq_one_of_mem_ball
    simp only [mem_ball,dist_zero_right]
    change ‖planeComplex z‖<3*R
    rw [planeComplex.norm_map]
    linarith
  have he (x : E) (hx : x∈closedBall 0 R) : newtonPotential g x=
      ∫ y,g y*planarLogKernel χ (x-y) := by
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    by_cases hym : y∈closedBall 0 R
    · have hxR : ‖x‖≤R := by simpa using hx
      have hyR : ‖y‖≤R := by simpa using hym
      have hd : ‖x-y‖≤2*R := (norm_sub_le x y).trans (by linarith)
      have hh := (hone (x-y) hd).self_of_nhds
      simp only [planarLogKernel,truncatedLogKernel,hh,one_mul,planeComplex.norm_map]
    · simp only [hy hym,zero_mul]
  calc
    _ = ∫ x,(∫ y,g y*planarLogKernel χ (x-y))*Laplacian.laplacian φ x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x=>by
        dsimp only
        by_cases hx : x∈closedBall 0 R
        · rw [he x hx]
        · have hxt : x∉tsupport (Laplacian.laplacian φ) := fun h=>
            hx (hφs (tsupport_laplacian_subset φ h))
          rw [image_eq_zero_of_notMem_tsupport hxt,mul_zero,mul_zero]
    _ = _ := bounded_logPotential_weak_poisson hχ χ.hasCompactSupport hR.le hone hg hs hφ hcφ hφs

/-- Every actual C1 extension equal to this Newton potential on the ball
retains the same true forcing identity, with both tested terms integrable. -/
theorem newton_extension_laplacian_test {R : ℝ} (hR : 0<R)
    {g : E → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, y∉closedBall 0 R → g y=0)
    {N : E → ℝ} (hN : ContDiff ℝ 1 N)
    (he : EqOn N (newtonPotential g) (closedBall 0 R))
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hcφ : HasCompactSupport φ)
    (hφs : tsupport φ⊆closedBall 0 R) :
    Integrable (fun x=>N x*Laplacian.laplacian φ x) ∧
    Integrable (fun x=>g x*φ x) ∧
    (∫ x,N x*Laplacian.laplacian φ x)=-(∫ x,g x*φ x) := by
  have hLc : Continuous (Laplacian.laplacian φ) :=
    continuous_iff_continuousAt.mpr (fun x=>(hφ.contDiffAt (x:=x)).continuousAt_laplacian)
  have hLs : HasCompactSupport (Laplacian.laplacian φ) :=
    hcφ.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset φ)
  have hi : Integrable (fun x=>N x*Laplacian.laplacian φ x) :=
    (hN.continuous.mul hLc).integrable_of_hasCompactSupport hLs.mul_left
  obtain ⟨C,hC⟩ := hcφ.exists_bound_of_continuous hφ.continuous
  have hj : Integrable (fun x=>g x*φ x) := by
    simpa only [mul_comm] using hg.bdd_mul hφ.continuous.aestronglyMeasurable
      (Eventually.of_forall hC)
  refine ⟨hi,hj,?_⟩
  rw [← newtonPotential_laplacian_test_ball hR hg hs hφ hcφ hφs]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    dsimp only
    by_cases hx : x∈closedBall 0 R
    · rw [he hx]
    · have hxt : x∉tsupport (Laplacian.laplacian φ) := fun h=>
        hx (hφs (tsupport_laplacian_subset φ h))
      rw [image_eq_zero_of_notMem_tsupport hxt,mul_zero,mul_zero]

end RadialPower.SignedGreen



