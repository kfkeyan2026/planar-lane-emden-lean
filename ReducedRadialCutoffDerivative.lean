import LinearTestingWeightSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A fixed genuine cutoff supplies one derivative bound for every
physical translation. The bound is derived from compact support and C1. -/
theorem radial_cutoff_derivative_uniform {χ : ℝ → ℝ} {ρ : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hcut : ∀ s,2*ρ ≤ s → χ s=0) :
    ∃ K : ℝ,0 < K ∧ ∀ ξ x : E,‖fderiv ℝ (fun y => χ ‖y-ξ‖) x‖ ≤ K := by
  let f : E → ℝ := fun x => χ ‖x‖
  have hf : ContDiff ℝ 1 f := by
    simpa [f] using radial_cutoff_contDiff hχ hnear (0:E)
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:E) (2*ρ))
    intro x hx
    have hx' : 2*ρ < ‖x‖ := by
      simpa only [mem_closedBall,dist_zero_right,not_le] using hx
    exact hcut _ hx'.le
  have hDc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  obtain ⟨B,hB⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous hDc
  refine ⟨|B|+1,by positivity,?_⟩
  intro ξ x
  have he : fderiv ℝ (fun y => χ ‖y-ξ‖) x=fderiv ℝ f (x-ξ) := by
    change fderiv ℝ (fun y => f (y-ξ)) x=fderiv ℝ f (x-ξ)
    exact fderiv_comp_sub ξ
  rw [he]
  exact (hB (x-ξ)).trans ((le_abs_self B).trans (by linarith))

end RadialPower.ReducedEquations
