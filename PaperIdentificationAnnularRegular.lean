import PaperIdentificationActualTail
import PaperIdentificationSourcePotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A continuous source on the finite large core and a globally bounded
radial source give a bounded actual annular difference. The existing true
log moment then supplies continuity and the central derivative. -/
theorem annular_difference_potential_regular {R S γ δ C B:ℝ}
    {f g:Plane→ℝ} (hf:ContinuousOn f (closedBall (0:Plane) S)) (hg:Continuous g)
    (hB:0≤B) (hgb:∀z,|g z|≤B)
    (he:CenteredSourceEstimate γ δ C (annularTailDifference R S f g)) :
    Continuous (bridgePotential (annularTailDifference R S f g)) ∧
      HasFDerivAt (bridgePotential (annularTailDifference R S f g))
        (innerSL ℝ (bridgeGradient (annularTailDifference R S f g))) 0 := by
  obtain ⟨A,hA⟩:=(isCompact_closedBall (0:Plane) S).exists_bound_of_continuousOn hf
  let M:=max A 0+B
  have hM:0≤M:=add_nonneg (le_max_right _ _) hB
  have hmeas:=annularTailDifference_aestronglyMeasurable (R:=R)
    ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) hg.aestronglyMeasurable
  have hb:∀z,|annularTailDifference R S f g z|≤M := by
    intro z
    have h1:|(ball (0:Plane) S\ball 0 R).indicator f z| ≤ max A 0 := by
      by_cases hz:z∈ball (0:Plane) S\ball 0 R
      · rw [indicator_of_mem hz]
        exact (show |f z|≤A by simpa only [Real.norm_eq_abs] using hA z (ball_subset_closedBall hz.1)).trans (le_max_left _ _)
      · rw [indicator_of_notMem hz,abs_zero]
        exact le_max_right _ _
    have h2:|(ball (0:Plane) R)ᶜ.indicator g z|≤B := by
      by_cases hz:z∈(ball (0:Plane) R)ᶜ
      · simpa only [indicator_of_mem hz] using hgb z
      · rw [indicator_of_notMem hz,abs_zero]
        exact hB
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  exact ⟨continuous_bridgePotential hmeas ⟨M,Eventually.of_forall hb⟩ he.2.1,
    bridgePotential_hasFDerivAt_zero _ hmeas he.1 M hM (Eventually.of_forall hb) he.2.1⟩

end PlanarArxiv.Multicore
