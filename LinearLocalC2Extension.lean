import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Topology ContDiff

namespace RadialPower.ProjectedLinear

/-- A genuine C2 function on a larger ball has a global C2 representative
equal to it on a neighborhood of every point of the smaller closed ball.
This is the finite-order version of the pinned DG smooth cutoff construction. -/
theorem exists_C2_eq_near_closedBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {ξ : E} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball ξ R)) :
    ∃ F : E → ℝ, ContDiff ℝ 2 F ∧ HasCompactSupport F ∧
      ∀ z ∈ Metric.closedBall ξ r, F =ᶠ[𝓝 z] f := by
  obtain ⟨s,hrs,hsR⟩ := exists_between hrR
  obtain ⟨t,hst,htR⟩ := exists_between hsR
  let b : ContDiffBump ξ := ⟨s,t,hr.trans_lt hrs,hst⟩
  let F : E → ℝ := fun z => b z*f z
  have hF : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z∈tsupport b
    · have hzR : z∈Metric.ball ξ R := by
        rw [b.tsupport_eq] at hz
        exact Metric.closedBall_subset_ball htR hz
      exact b.contDiffAt.mul ((hf z hzR).contDiffAt (Metric.isOpen_ball.mem_nhds hzR))
    · have heq : F =ᶠ[𝓝 z] (0 : E → ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with q hq
        simp [F,hq]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  refine ⟨F,hF,b.hasCompactSupport.mul_right,?_⟩
  intro z hz
  have hzs : z∈Metric.ball ξ s := Metric.closedBall_subset_ball hrs hz
  filter_upwards [b.eventuallyEq_one_of_mem_ball hzs] with q hq
  simp [F,hq]

/-- Only the actual local C2 regularity in the original open domain is needed. -/
theorem exists_C2_eq_near_closedBall_of_open
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {Ω : Set E} {ξ : E} {R : ℝ} (hR : 0 ≤ R) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) (hD : Metric.closedBall ξ R ⊆ Ω) :
    ∃ F : E → ℝ, ContDiff ℝ 2 F ∧ HasCompactSupport F ∧
      ∀ z ∈ Metric.closedBall ξ R, F =ᶠ[𝓝 z] f := by
  obtain ⟨δ,hδ,hδs⟩ := (isCompact_closedBall ξ R).exists_cthickening_subset_open hΩ hD
  rw [cthickening_closedBall hδ.le hR] at hδs
  exact exists_C2_eq_near_closedBall hR (by linarith : R < δ+R)
    (hf.mono (Metric.ball_subset_closedBall.trans hδs))

end RadialPower.ProjectedLinear
