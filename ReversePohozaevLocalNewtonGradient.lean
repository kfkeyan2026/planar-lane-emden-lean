import ReversePohozaevNewtonTransport
import SignedGreenGradientHolder

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReversePohozaev
open SignedGreen DifferentialGeometry.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem planarLogGradient_eq_real_inverse {χ : ℂ → ℝ} {x : E}
    (hχ : χ =ᶠ[𝓝 (planeComplex x)] (fun _ => 1)) :
    planarLogGradient χ x = -(2*Real.pi)⁻¹ • ((‖x‖^2)⁻¹ • x) := by
  rw [planarLogGradient_eq_inverse hχ]
  congr 1
  apply planeComplex.injective
  simp only [LinearIsometryEquiv.apply_symm_apply,map_smul]
  rw [Complex.inv_def]
  change (starRingEnd ℂ) ((starRingEnd ℂ) (planeComplex x) *
    ((Complex.normSq (planeComplex x))⁻¹ : ℝ)) = _
  rw [map_mul,Complex.conj_conj,Complex.conj_ofReal,Complex.normSq_eq_norm_sq,
    planeComplex.norm_map]
  exact mul_comm _ _

/-- Actual local Newton differentiation for a continuous, integrable source.
Only its bound on a compact disk is used, not a global source bound. -/
theorem local_newton_hasFDerivAt {f : E → ℝ}
    (hf : Continuous f) (hi : Integrable f) {R : ℝ} (hR : 0 < R)
    {x : E} (hx : ‖x‖ < R) :
    IntegrableOn (fun y : E => (f y * (‖x-y‖^2)⁻¹) • (x-y)) (ball 0 (2*R)) ∧
    HasFDerivAt (newtonPotential ((ball (0:E) (2*R)).indicator f))
      (innerSL ℝ (-(2*Real.pi)⁻¹ •
        (∫ y in ball (0:E) (2*R), (f y * (‖x-y‖^2)⁻¹) • (x-y)))) x := by
  let g : E → ℝ := (ball (0:E) (2*R)).indicator f
  let χ : ContDiffBump (0 : ℂ) := ⟨4*R,5*R,by positivity,by linarith⟩
  have hc : ContDiff ℝ 1 (χ : ℂ → ℝ) := χ.contDiff
  have hg : Integrable g := hi.indicator measurableSet_ball
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) (2*R)).exists_bound_of_continuousOn hf.continuousOn
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb : ∀ᵐ y ∂volume, |g y| ≤ B := by
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ ball (0:E) (2*R)
    · simpa only [g,indicator_of_mem hy,Real.norm_eq_abs] using
        (hM y (ball_subset_closedBall hy)).trans (le_max_left M 0)
    · simp only [g,indicator_of_notMem hy,abs_zero]
      exact hB
  let N : E → ℝ := fun z => ∫ y,g y*planarLogKernel χ (z-y)
  have hN := bounded_planarLogPotential_C1 hc χ.hasCompactSupport hg hB hb
  have hone {z y : E} (hz : ‖z‖ < R) (hy : y ∈ ball (0:E) (2*R)) :
      (χ : ℂ → ℝ) =ᶠ[𝓝 (planeComplex (z-y))] (fun _ => 1) := by
    have hy' : ‖y‖ < 2*R := by simpa only [mem_ball,dist_zero_right] using hy
    have hn : ‖planeComplex (z-y)‖ < 4*R := by
      rw [planeComplex.norm_map]
      exact (norm_sub_le z y).trans_lt (by linarith)
    have hnb : planeComplex (z-y) ∈ ball (0:ℂ) (4*R) := by
      simpa only [mem_ball,dist_zero_right] using hn
    filter_upwards [isOpen_ball.mem_nhds hnb] with w hw
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hw)
  have he : N =ᶠ[𝓝 x] newtonPotential g := by
    have hxb : x ∈ ball (0:E) R := by simpa only [mem_ball,dist_zero_right] using hx
    filter_upwards [isOpen_ball.mem_nhds hxb] with z hz
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ ball (0:E) (2*R)
    · have hv := (hone (by simpa only [mem_ball,dist_zero_right] using hz) hy).self_of_nhds
      simp only [planarLogKernel,truncatedLogKernel,hv,one_mul,planeComplex.norm_map]
    · simp only [g,indicator_of_notMem hy,zero_mul]
  have hiG := (bounded_convolution_uniform_bound
    (integrable_planarLogGradient hc χ.hasCompactSupport) hg.aestronglyMeasurable hb x).1
  let J : E → E := fun y => (f y*(‖x-y‖^2)⁻¹) • (x-y)
  have heG : (fun y => g y • planarLogGradient χ (x-y)) =
      fun y => -(2*Real.pi)⁻¹ • ((ball (0:E) (2*R)).indicator J y) := by
    funext y
    by_cases hy : y ∈ ball (0:E) (2*R)
    · rw [planarLogGradient_eq_real_inverse (hone hx hy)]
      simp only [g,indicator_of_mem hy,J]
      module
    · simp only [g,indicator_of_notMem hy,zero_smul,smul_zero]
  have hiJ : Integrable ((ball (0:E) (2*R)).indicator J) := by
    have heI : (fun y => ((-(2*Real.pi)⁻¹ : ℝ)⁻¹) •
        (g y • planarLogGradient χ (x-y))) = (ball (0:E) (2*R)).indicator J := by
      funext y
      rw [congrFun heG y]
      rw [inv_smul_smul₀ (neg_ne_zero.mpr (inv_ne_zero (by positivity : 2*Real.pi ≠ 0)))]
    rw [←heI]
    convert! hiG.smul ((-(2*Real.pi)⁻¹ : ℝ)⁻¹) using 1
  have hj : IntegrableOn J (ball (0:E) (2*R)) :=
    (integrable_indicator_iff measurableSet_ball).mp hiJ
  refine ⟨hj,?_⟩
  have hd := (hN.2.1 x).congr_of_eventuallyEq he.symm
  have hD : (∫ y,g y • planarLogGradient χ (x-y)) =
      -(2*Real.pi)⁻¹ • (∫ y in ball (0:E) (2*R),J y) := by
    rw [heG,integral_smul,integral_indicator measurableSet_ball]
  rw [hD] at hd
  exact hd

end RadialPower.ReversePohozaev
