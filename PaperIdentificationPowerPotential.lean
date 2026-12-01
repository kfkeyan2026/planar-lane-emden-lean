import PaperIdentificationSourcePotential
import PaperIdentificationMeanSlope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse RadialPower
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem truncated_power_source_regular {p S m A:ℝ}
    (hp:0<p) (hm:2 < m) (hA:0≤A) (a:Plane→ℝ)
    (ha:ContinuousOn a (closedBall 0 S))
    (hpa:∀z∈ball (0:Plane) S,|powerSource p (a z)|≤A*(1+‖z‖)^(-m)) :
    let g:=(ball (0:Plane) S).indicator (fun z=>powerSource p (a z))
    AEStronglyMeasurable g volume ∧
      (∀z,|g z|≤A*(1+‖z‖)^(-m)) ∧
      Continuous (bridgePotential g) ∧
      HasFDerivAt (bridgePotential g) (innerSL ℝ (bridgeGradient g)) 0 ∧
      (∀y,Integrable (fun z=>Real.log (‖y-z‖/‖z‖)*g z)) := by
  have hc:=((powerSource_continuous hp).comp_continuousOn ha).mono ball_subset_closedBall
  have hgm:AEStronglyMeasurable ((ball (0:Plane) S).indicator (fun z=>powerSource p (a z))) volume:=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      (hc.aestronglyMeasurable measurableSet_ball)
  have hgb:∀z,|(ball (0:Plane) S).indicator (fun z=>powerSource p (a z)) z|≤A*(1+‖z‖)^(-m) := by
    intro z
    by_cases hz:z∈ball (0:Plane) S
    · simpa only [indicator_of_mem hz] using hpa z hz
    · rw [indicator_of_notMem hz,abs_zero]
      positivity
  exact ⟨hgm,hgb,decaying_source_potential_regular hm hA hgm (Eventually.of_forall hgb)⟩

end PlanarArxiv.Multicore
