import MatchingGreenSpatialGradientContinuity
import PaperConstructionLiftingGradientMap
import MatchingGreenSpatialDataContinuity
import MatchingGreenLogDifferential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower.MatchingGreen
open scoped NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set V} [CompactSpace (closure Ω)]

/-- Genuine spatial gradients vary continuously in the pole in the uniform
norm on the whole original closure, using actual C4 boundary-data differences. -/
theorem localLogHarmonicGradient_continuousOn
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (ξ₀ : V) {d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun ξ => liftingGradientMap hΩ hΩb hgraph hholder hα₀ hα₀1 (localLogDataFamily ξ₀ hd ξ))
      (ball ξ₀ (d/16)) := by
  obtain ⟨K,hK,A,hA,hb⟩ := liftingGradientMap_uniform_norm hΩ hΩb hgraph hholder hα₀ hα₀1
  obtain ⟨B,hB,hdata⟩ := localLogDataFamily_uniform_four_difference ξ₀ hd hK
  have hLip : LipschitzOnWith ⟨A*B,mul_nonneg hA.le hB.le⟩
      (fun ξ => liftingGradientMap hΩ hΩb hgraph hholder hα₀ hα₀1 (localLogDataFamily ξ₀ hd ξ))
      (ball ξ₀ (d/16)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro ξ hξ η hη
    have hnorm := hb (localLogDataFamily ξ₀ hd ξ-localLogDataFamily ξ₀ hd η) (B*‖ξ-η‖)
      (mul_nonneg hB.le (norm_nonneg _)) (hdata ξ hξ η hη)
    rw [liftingGradientMap_sub] at hnorm
    rw [dist_eq_norm ξ η]
    apply (ContinuousMap.dist_le (mul_nonneg (mul_nonneg hA.le hB.le) (norm_nonneg _))).mpr
    intro x
    rw [dist_eq_norm]
    exact (ContinuousMap.norm_coe_le_norm
      (liftingGradientMap hΩ hΩb hgraph hholder hα₀ hα₀1 (localLogDataFamily ξ₀ hd ξ)-
        liftingGradientMap hΩ hΩb hgraph hholder hα₀ hα₀1 (localLogDataFamily ξ₀ hd η)) x).trans
      (by simpa only [mul_assoc] using hnorm)
  exact hLip.continuousOn

end PlanarArxiv.Construction



