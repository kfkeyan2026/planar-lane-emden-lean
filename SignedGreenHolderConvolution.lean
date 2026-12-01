import SignedGreenGradientHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Integrating the proved inverse-gradient bound gives an actual Frechet
Holder estimate. The only numerical kernel input is its true translated
singular-power integral, independently computable on the fixed ball. -/
theorem bounded_logPotential_gradient_holder_of_power_integrals
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    {R a C : ℝ} (ha : 0<a) (ha1 : a<1)
    (hone : ∀ z : E, ‖z‖≤2*R → χ =ᶠ[𝓝 (planeComplex z)] (fun _=>1))
    (hI : ∀ x : E, ‖x‖≤R →
      IntegrableOn (fun y=>‖x-y‖^(-1-a)) (closedBall 0 R) ∧
      (∫ y in closedBall 0 R, ‖x-y‖^(-1-a))≤C)
    {g : E → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, y∉closedBall 0 R → g y=0)
    {M : ℝ} (hM : 0≤M) (hb : ∀ᵐ y ∂volume, |g y|≤M)
    {x y : E} (hx : ‖x‖≤R) (hy : ‖y‖≤R) :
    ‖fderiv ℝ (fun x=>∫ y,g y*planarLogKernel χ (x-y)) x -
      fderiv ℝ (fun x=>∫ y,g y*planarLogKernel χ (x-y)) y‖ ≤
      (4*(2*Real.pi)⁻¹*C*M)*‖x-y‖^a := by
  let k := planarLogGradient χ
  have hk : Integrable k := integrable_planarLogGradient hχ hc
  have hN := bounded_planarLogPotential_C1 hχ hc hg hM hb
  have higx := (bounded_convolution_uniform_bound hk hg.aestronglyMeasurable hb x).1
  have higy := (bounded_convolution_uniform_bound hk hg.aestronglyMeasurable hb y).1
  let F : E → E := fun z=>g z • (k (x-z)-k (y-z))
  have hsF : (∫ z in closedBall 0 R,F z) = ∫ z,F z := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hs] with z hz hzm
    simp only [F,hz hzm,zero_smul]
  have hbound : ‖∫ z in closedBall 0 R,F z‖ ≤
      M*((2*Real.pi)⁻¹*2*‖x-y‖^a)*
        ((∫ z in closedBall 0 R,‖x-z‖^(-1-a))+
         (∫ z in closedBall 0 R,‖y-z‖^(-1-a))) := by
    have hm := ((hI x hx).1.add (hI y hy).1).const_mul
      (M*((2*Real.pi)⁻¹*2*‖x-y‖^a))
    have hb' : ∀ᵐ z ∂volume.restrict (closedBall 0 R),
        ‖F z‖ ≤ M*((2*Real.pi)⁻¹*2*‖x-y‖^a)*
          (‖x-z‖^(-1-a)+‖y-z‖^(-1-a)) := by
      filter_upwards [ae_restrict_of_ae hb,ae_restrict_of_ae (volume.ae_ne x),
        ae_restrict_of_ae (volume.ae_ne y),ae_restrict_mem measurableSet_closedBall] with z hz hzx hzy hzR
      have hzR' : ‖z‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hzR
      have hxz : ‖x-z‖≤2*R := (norm_sub_le x z).trans (by linarith)
      have hyz : ‖y-z‖≤2*R := (norm_sub_le y z).trans (by linarith)
      have hkernel := planarLogGradient_holder_of_locally_one
        (sub_ne_zero.mpr hzx.symm) (sub_ne_zero.mpr hzy.symm) ha ha1
        (hone (x-z) hxz) (hone (y-z) hyz)
      rw [show x-z-(y-z)=x-y by abel] at hkernel
      change ‖g z • (planarLogGradient χ (x-z)-planarLogGradient χ (y-z))‖≤_
      rw [norm_smul,Real.norm_eq_abs]
      have ht := mul_le_mul hz hkernel (norm_nonneg _) hM
      nlinarith
    have ht := norm_integral_le_of_norm_le hm hb'
    simp only [Pi.add_apply] at ht
    rw [integral_const_mul,integral_add (hI x hx).1 (hI y hy).1] at ht
    exact ht
  rw [(hN.2.1 x).fderiv,(hN.2.1 y).fderiv,← map_sub,innerSL_apply_norm,
    ← integral_sub higx higy]
  simp_rw [← smul_sub]
  change ‖∫ z,F z‖≤_
  rw [← hsF]
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add (hI x hx).2 (hI y hy).2)
    (by positivity : 0≤M*((2*Real.pi)⁻¹*2*‖x-y‖^a))
  nlinarith [hbound.trans hB]

end RadialPower.SignedGreen



