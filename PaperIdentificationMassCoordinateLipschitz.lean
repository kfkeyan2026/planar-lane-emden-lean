import MatchingShiftedCompactBounds
import RadialMassInverseSmooth

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PlanarArxiv.Multicore
open RadialPower RadialShooting

/-- The already constructed inverse mass coordinate has a uniform
Lipschitz bound for the actual shooting interval and the given compact
ratio interval. No local inverse is added as a hypothesis. -/
theorem original_mass_coordinate_lipschitz {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) :
    ∃C>0,∀s∈Icc l u,∀κ∈Icc k₀ k₁,
      |s-massRatioParameter globalSolution κ|≤C*|shootingMassRatio globalSolution s-κ| := by
  let a:=min (shootingMassRatio globalSolution u) k₀
  let b:=max (shootingMassRatio globalSolution l) k₁
  have hl:=hJ.finite ⟨le_rfl,hJ.ordered.le⟩
  have hu:=hJ.finite ⟨hJ.ordered.le,le_rfl⟩
  have ha:0<a:=lt_min (shooting_ratio_pos globalSolution hu) hk₀
  have hc:ContinuousOn (deriv (massRatioParameter globalSolution)) (Icc a b):=by
    intro t ht
    exact ((massRatioParameter_contDiffAt globalSolution (ha.trans_le ht.1)).derivWithin
      (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|B|+1,by positivity,?_⟩
  intro s hs κ hκ
  have hsf:=hJ.finite hs
  have hsr:shootingMassRatio globalSolution s∈Icc a b:=by
    constructor
    · exact (min_le_left _ _).trans
        ((shooting_ratio_strictAnti globalSolution).antitoneOn hsf hu hs.2)
    · exact ((shooting_ratio_strictAnti globalSolution).antitoneOn hl hsf hs.1).trans (le_max_left _ _)
  have hkr:κ∈Icc a b:=⟨(min_le_right _ _).trans hκ.1,hκ.2.trans (le_max_right _ _)⟩
  have hder (t:ℝ) (ht:t∈Icc a b):DifferentiableAt ℝ (massRatioParameter globalSolution) t:=
    (massRatioParameter_contDiffAt globalSolution (ha.trans_le ht.1)).differentiableAt (by simp)
  have hbound (t:ℝ) (ht:t∈Icc a b):‖deriv (massRatioParameter globalSolution) t‖≤|B|+1:=
    (hB t ht).trans (by linarith [le_abs_self B])
  have hh:=(convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hder hbound hkr hsr
  have he:massRatioParameter globalSolution (shootingMassRatio globalSolution s)=s:=
    (massRatioParameter_unique globalSolution (shooting_ratio_pos globalSolution hsf) hsf rfl).symm
  simpa only [he,Real.norm_eq_abs] using hh

end PlanarArxiv.Multicore
