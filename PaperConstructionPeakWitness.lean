import ConstructionLocalPeakMaximum

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- An interior witness, rather than the center of the comparison ball,
suffices to select a genuine attained local maximum. -/
theorem exists_local_peak_of_witness_bound {f:E→ℝ} {ξ x₀:E} {r A c:ℝ}
    (_hr:0<r) (hf:ContinuousOn f (closedBall ξ r)) (hx₀:x₀∈closedBall ξ r)
    (hboundary:∀x∈sphere ξ r,f x<f x₀)
    (hpoint:|f x₀-A|≤c) (hupper:∀x∈closedBall ξ r,f x≤A+c) :
    ∃x∈ball ξ r,IsLocalMax f x ∧
      (∀y∈closedBall ξ r,f y≤f x) ∧ |f x-A|≤c := by
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall ξ r).exists_isMaxOn ⟨x₀,hx₀⟩ hf
  have hxval:f x₀≤f x:=hmax hx₀
  have hxin:x∈ball ξ r := by
    by_contra hn
    have he:dist x ξ=r:=le_antisymm (mem_closedBall.mp hx)
      (le_of_not_gt (fun h=>hn (mem_ball.mpr h)))
    have hh:=hboundary x (mem_sphere.mpr he)
    linarith
  refine ⟨x,hxin,?_,fun y hy=>hmax hy,?_⟩
  · change ∀ᶠy in 𝓝 x,f y≤f x
    filter_upwards [isOpen_ball.mem_nhds hxin] with y hy
    exact hmax (ball_subset_closedBall hy)
  · apply abs_le.mpr
    have hl:=(abs_le.mp hpoint).1
    have hu:=hupper x hx
    constructor <;> linarith

end PlanarArxiv.Construction
