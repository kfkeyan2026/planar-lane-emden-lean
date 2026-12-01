import SignedGreenSmoothConvolutionJets
import ProjectionClassicalConvolution
import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff Convolution
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual Laplacian commutes with smoothing by a compact smooth kernel. -/
theorem laplacian_smooth_kernel_convolution {K u : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (hu : LocallyIntegrable u volume) (x : E) :
    Laplacian.laplacian (fun z => ∫ y, u y * K (z-y)) x =
      ∫ y, u y * Laplacian.laplacian K (x-y) := by
  have hi := smooth_kernel_convolution_integrable
    (hK.continuous_iteratedFDeriv (by norm_cast : (2 : ℕ∞ω) ≤ ∞))
    (hc.iteratedFDeriv 2) hu x
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hj := smooth_kernel_convolution_jets hK hc hu 2 x
  simp only [smul_eq_mul] at hj
  rw [hj]
  simp_rw [ContinuousMultilinearMap.integral_apply hi,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  exact (integral_finsetSum _ (fun i _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]).integrable_comp hi)).symm

/-- A distributionally harmonic function gives genuinely harmonic smoothings
where the translated kernel support stays inside the equation domain. -/
theorem laplacian_smoothing_eq_zero_of_weak {Ω : Set E} {u K : E → ℝ}
    (hu : LocallyIntegrable u volume)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ y in Ω, u y * Laplacian.laplacian φ y) = 0)
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (x : E)
    (hs : ∀ y, x-y ∈ tsupport K → y ∈ Ω) :
    Laplacian.laplacian (fun z => ∫ y, u y * K (z-y)) x = 0 := by
  let T := (Homeomorph.neg E).trans (Homeomorph.addLeft x)
  let φ : E → ℝ := fun y => K (x-y)
  have hφ : ContDiff ℝ ∞ φ := hK.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := by
    simpa [φ,T,Function.comp_def,sub_eq_add_neg] using hc.comp_homeomorph T
  have hφs : tsupport φ ⊆ Ω := by
    intro y hy
    apply hs y
    exact tsupport_comp_subset_preimage K
      (continuous_const.sub continuous_id) hy
  rw [laplacian_smooth_kernel_convolution hK hc hu x]
  have he := hw φ hφ hφc hφs
  have hi : (∫ y in Ω, u y * Laplacian.laplacian φ y) =
      ∫ y, u y * Laplacian.laplacian φ y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport
      (fun h => hy (hφs (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ h)))]
    simp
  rw [hi] at he
  simpa only [φ,DifferentialGeometry.Analysis.laplacian_comp_const_sub] using he

theorem partialMollification_laplacian_zero {Ω : Set E} {u : E → ℝ}
    (hu : LocallyIntegrable u volume)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ y in Ω, u y * Laplacian.laplacian φ y) = 0)
    (n : ℕ) (x : E)
    (hball : closedBall x (PartialApproxSupport.shrinkingBump (d := 2) n).rOut ⊆ Ω) :
    Laplacian.laplacian (partialMollification u n) x = 0 := by
  let b := PartialApproxSupport.shrinkingBump (d := 2) n
  have he : partialMollification u n =
      fun z => ∫ y, u y * b.normed volume (z-y) := by
    funext z
    simpa only [partialMollification,smul_eq_mul,mul_comm] using
      (convolution_lsmul_swap (f := b.normed volume) (g := u) (x := z) (μ := volume))
  rw [he]
  apply laplacian_smoothing_eq_zero_of_weak hu hw b.contDiff_normed
    b.hasCompactSupport_normed x
  intro y hy
  apply hball
  have hh : x-y ∈ closedBall (0:E) b.rOut := by
    simpa only [b.tsupport_normed_eq] using hy
  simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,norm_sub_rev,sub_zero] using hh

/-- Continuous data give actual uniform convergence of the mollifications on
every closed ball; no derivative convergence is assumed. -/
theorem partialMollification_uniform_closedBall {u : E → ℝ} (hu : Continuous u)
    (c : E) (R : ℝ) :
    TendstoUniformlyOn (partialMollification u) u atTop (closedBall c R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have huc := (isCompact_closedBall c (R+1)).uniformContinuousOn_of_continuous hu.continuousOn
  obtain ⟨d,hd,hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε/2) (by positivity)
  have he := (PartialApproxSupport.tendsto_shrinkingBump_rOut (d := 2)).eventually
    (gt_mem_nhds (show (0:ℝ) < min d 1 by positivity))
  filter_upwards [he] with n hn
  intro x hx
  have hxR := mem_closedBall.mp hx
  have hb := (PartialApproxSupport.shrinkingBump (d := 2) n).dist_normed_convolution_le
    (μ := volume) hu.aestronglyMeasurable (x₀ := x) (ε := ε/2) ?_
  · exact lt_of_le_of_lt (by simpa only [partialMollification,dist_comm] using hb) (by linarith)
  · intro y hy
    have hxy := mem_ball.mp hy
    apply (hmod y ?_ x ?_ (hxy.trans (lt_of_lt_of_le hn (min_le_left _ _)))).le
    · apply mem_closedBall.mpr
      calc
        dist y c ≤ dist y x + dist x c := dist_triangle _ _ _
        _ ≤ R+1 := by linarith [lt_of_lt_of_le hn (min_le_right d 1)]
    · exact mem_closedBall.mpr (by linarith)

end RadialPower.ProjectedLinear
