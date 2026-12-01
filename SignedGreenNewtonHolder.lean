import SignedGreenNewtonPotential
import SignedGreenHolderConvolution
import SignedGreenRieszTranslate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal Newton potential of merely bounded measurable data has a
uniform C1,alpha extension on any fixed support ball. All constants precede
the actual data; the singular kernel integral is proved, not assumed. -/
theorem bounded_newtonPotential_C1_holder_extension {R a : ℝ}
    (hR : 0<R) (ha : 0<a) (ha1 : a<1) :
    ∃ C : ℝ,0<C ∧ ∀ (g : E → ℝ), Integrable g →
      (∀ᵐ y ∂volume, y∉closedBall 0 R → g y=0) → ∀ M : ℝ,0≤M →
      (∀ᵐ y ∂volume, |g y|≤M) →
      ∃ N : E → ℝ, ContDiff ℝ 1 N ∧ EqOn N (newtonPotential g) (closedBall 0 R) ∧
        (∀ x, |N x|+‖fderiv ℝ N x‖≤C*M) ∧
        ∀ x y, ‖x‖≤R → ‖y‖≤R →
          ‖fderiv ℝ N x-fderiv ℝ N y‖≤C*M*‖x-y‖^a := by
  obtain ⟨D,hD,hDI⟩ := signedGreenRieszTranslate (1+a) R (by linarith) (by linarith) hR
  have hI (x : E) (hx : ‖x‖≤R) :
      IntegrableOn (fun y=>‖x-y‖^(-1-a)) (closedBall 0 R) ∧
      (∫ y in closedBall 0 R,‖x-y‖^(-1-a))≤D := by
    simpa only [show -(1+a)= -1-a by ring] using hDI x hx
  let χ : ContDiffBump (0 : ℂ) := ⟨3*R,4*R,by positivity,by linarith⟩
  have hc : ContDiff ℝ 1 (χ : ℂ → ℝ) := χ.contDiff
  have hone (z : E) (hz : ‖z‖≤2*R) : χ =ᶠ[𝓝 (planeComplex z)] (fun _=>1) := by
    apply χ.eventuallyEq_one_of_mem_ball
    simp only [mem_ball,dist_zero_right]
    change ‖planeComplex z‖<3*R
    rw [planeComplex.norm_map]
    linarith
  let B : ℝ := 4*(2*Real.pi)⁻¹*D
  have hB : 0≤B := by dsimp [B]; positivity
  let C := (∫ y,‖planarLogKernel χ y‖)+(∫ y,‖planarLogGradient χ y‖)+B+1
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro g hg hs M hM hb
  let N := fun x : E=>∫ y,g y*planarLogKernel χ (x-y)
  have hN := bounded_planarLogPotential_C1 hc χ.hasCompactSupport hg hM hb
  refine ⟨N,hN.1,?_,?_,?_⟩
  · intro x hx
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    by_cases hym : y∈closedBall 0 R
    · have hxR : ‖x‖≤R := by simpa using hx
      have hyR : ‖y‖≤R := by simpa using hym
      have hd : ‖x-y‖≤2*R := (norm_sub_le x y).trans (by linarith)
      have hh := (hone (x-y) hd).self_of_nhds
      simp only [planarLogKernel,DifferentialGeometry.Analysis.truncatedLogKernel,
        hh,one_mul,planeComplex.norm_map]
    · simp only [hy hym,zero_mul]
  · intro x
    have hv := (bounded_convolution_uniform_bound (integrable_planarLogKernel hc χ.hasCompactSupport)
      hg.aestronglyMeasurable hb x).2
    have hd := hN.2.2 x
    change |N x|≤M*(∫ y,‖planarLogKernel χ y‖) at hv
    dsimp only [C]
    nlinarith
  · intro x y hx hy
    have ht := bounded_logPotential_gradient_holder_of_power_integrals hc χ.hasCompactSupport
      ha ha1 hone hI hg hs hM hb hx hy
    change ‖fderiv ℝ N x-fderiv ℝ N y‖≤B*M*‖x-y‖^a at ht
    have hBC : B≤C := by
      dsimp only [C]
      have hk0 : (0:ℝ)≤∫ y:E,‖planarLogKernel χ y‖ := integral_nonneg (fun y=>norm_nonneg _)
      have hg0 : (0:ℝ)≤∫ y:E,‖planarLogGradient χ y‖ := integral_nonneg (fun y=>norm_nonneg _)
      linarith
    exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hM)
      (Real.rpow_nonneg (norm_nonneg _) _))

end RadialPower.SignedGreen



