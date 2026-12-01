import SignedGreenNewtonPotential
import Mathlib.Analysis.Calculus.ContDiff.Convolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Convolution

namespace RadialPower.ProjectedLinear
open SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine compactly supported C1 forcing produces a C2 truncated Newton
potential. The extra derivative comes from the actual integrable weak gradient
of the logarithmic kernel; the forcing is not assumed C2. -/
theorem compact_C1_logPotential_C2 {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g) :
    ContDiff ℝ 2 (fun x => ∫ y, g y * planarLogKernel χ (x-y)) := by
  obtain ⟨M,hM⟩ := hcg.exists_bound_of_continuous hg.continuous
  have hM0 : 0≤|M| := abs_nonneg M
  have hb : ∀ᵐ y ∂volume, |g y|≤|M| := ae_of_all _ (fun y =>
    (hM y).trans (le_abs_self M))
  have hN := bounded_planarLogPotential_C1 hχ hcχ
    (hg.continuous.integrable_of_hasCompactSupport hcg) hM0 hb
  have hG : ContDiff ℝ 1 (fun x => ∫ y, g y • planarLogGradient χ (x-y)) := by
    exact hcg.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hg
      (integrable_planarLogGradient hχ hcχ).locallyIntegrable
  have hD : fderiv ℝ (fun x => ∫ y, g y * planarLogKernel χ (x-y)) =
      fun x => innerSL ℝ (∫ y, g y • planarLogGradient χ (x-y)) := by
    funext x
    exact (hN.2.1 x).fderiv
  rw [show (2 : WithTop ℕ∞)=1+1 by norm_num,contDiff_succ_iff_fderiv]
  refine ⟨hN.1.differentiable one_ne_zero,by norm_num,?_⟩
  rw [hD]
  exact (innerSL ℝ).contDiff.comp hG

/-- The C2 function is locally the literal untruncated Newton integral. -/
theorem compact_C1_newton_extension {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g)
    {R : ℝ} (hR : 0<R) (hs : tsupport g ⊆ closedBall 0 R) :
    ∃ N : E → ℝ, ContDiff ℝ 2 N ∧
      EqOn N (newtonPotential g) (closedBall 0 R) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨2*R,3*R,by positivity,by linarith⟩
  refine ⟨fun x => ∫ y,g y*planarLogKernel χ (x-y),
    compact_C1_logPotential_C2 χ.contDiff χ.hasCompactSupport hg hcg,?_⟩
  intro x hx
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y∈closedBall (0:E) R
    · have hd : ‖planeComplex (x-y)‖≤2*R := by
        rw [planeComplex.norm_map]
        have hxR : ‖x‖≤R := by simpa using hx
        have hyR : ‖y‖≤R := by simpa using hy
        exact (norm_sub_le x y).trans (by linarith)
      have hone : χ (planeComplex (x-y))=1 := χ.one_of_mem_closedBall (by
        simpa only [mem_closedBall,dist_zero_right] using hd)
      simp only [planarLogKernel,DifferentialGeometry.Analysis.truncatedLogKernel,
        hone,one_mul,planeComplex.norm_map]
    · dsimp only
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hy (hs ht))]
      simp

/-- Actual uncut Newton potential of compact C1 data is globally C2. This is
an interior regularity building block and imposes no second derivative on g. -/
theorem compact_C1_newtonPotential_contDiff {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g) :
    ContDiff ℝ 2 (newtonPotential g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨R,hR,hs⟩ := hcg.isCompact.isBounded.subset_closedBall_lt (‖x‖+1) (0:E)
  obtain ⟨N,hN,he⟩ := compact_C1_newton_extension hg hcg
    (by linarith [norm_nonneg x]) hs
  have hx : x∈ball (0:E) R := by
    simp only [mem_ball,dist_zero_right]
    linarith [norm_nonneg x]
  apply hN.contDiffAt.congr_of_eventuallyEq
  exact ((he.mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).symm

end RadialPower.ProjectedLinear
