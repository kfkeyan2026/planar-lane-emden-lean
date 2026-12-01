import Mathlib

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A continuous core has an attained interior local maximum when its
boundary is below its center; center and upper amplitude errors sandwich it. -/
theorem exists_local_peak_of_center_bound {f : E → ℝ} {ξ : E} {r A c : ℝ}
    (hr : 0 < r) (hf : ContinuousOn f (closedBall ξ r))
    (hboundary : ∀ x ∈ sphere ξ r, f x < f ξ)
    (hcenter : |f ξ-A| ≤ c) (hupper : ∀ x ∈ closedBall ξ r, f x ≤ A+c) :
    ∃ x ∈ ball ξ r, IsLocalMax f x ∧
      (∀ y ∈ closedBall ξ r, f y ≤ f x) ∧ |f x-A| ≤ c := by
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall ξ r).exists_isMaxOn
    ⟨ξ,mem_closedBall_self hr.le⟩ hf
  have hxc : f ξ ≤ f x := hmax (mem_closedBall_self hr.le)
  have hxb : x ∈ ball ξ r := by
    by_contra hn
    have he : dist x ξ = r := le_antisymm (mem_closedBall.mp hx)
      (le_of_not_gt (fun h => hn (mem_ball.mpr h)))
    have hh := hboundary x (mem_sphere.mpr he)
    linarith
  refine ⟨x,hxb,?_,fun y hy => hmax hy,?_⟩
  · change ∀ᶠ y in 𝓝 x, f y ≤ f x
    filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
    exact hmax (ball_subset_closedBall hy)
  · apply abs_le.mpr
    have hc := (abs_le.mp hcenter).1
    have hu := hupper x hx
    constructor <;> linarith

end RadialPower.ReducedEquations
