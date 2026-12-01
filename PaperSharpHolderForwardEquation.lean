import SharpHolderForwardEquation
import PaperSharpClosedLaplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder ProjectedLinear ProjectionWeak
open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => PlanarPDE.Plane

theorem holderAugmentedForward_solution {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (hUD : UniqueDiffOn ℝ (closure Ω)) {α : ℝ≥0} (hα : 0 < α) (_hα1 : α < 1)
    {ι : Type*} [Fintype ι]
    (a b : BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (q : ι → BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (t : AugmentedC2ZeroHolder Ω α hUD ι) :
    let H := holderAugmentedForward hΩ hb hUD hα a b q t
    ContinuousPrescribedCoupledSolution Ω
      (closedDatumExtension (holderToBoundedContinuous hα a))
      (closedDatumExtension (holderToBoundedContinuous hα b))
      (fun i => closedDatumExtension (holderToBoundedContinuous hα (q i)))
      (closedDatumExtension (holderToBoundedContinuous hα H.1.1))
      (closedDatumExtension (holderToBoundedContinuous hα H.1.2))
      (c2ZeroHolderRepresentative hUD t.1.1) (c2ZeroHolderRepresentative hUD t.1.2) t.2 H.2 := by
  dsimp only
  have hu := c2ZeroHolderRepresentative_spec hUD t.1.1
  have hv := c2ZeroHolderRepresentative_spec hUD t.1.2
  refine ⟨hu.1.continuousOn, hv.1.continuousOn, ?_, ?_, ?_⟩
  · apply isH01Poisson_source_congr hΩ
      (closedC2_zero_isH01Poisson hΩ hb hgraph hu.1 hu.2.1)
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx), holderToBoundedContinuous_apply,
      holderAugmentedForward_first]
    ring
  · apply isH01Poisson_source_congr hΩ
      (closedC2_zero_isH01Poisson hΩ hb hgraph hv.1 hv.2.1)
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx), holderToBoundedContinuous_apply,
      holderAugmentedForward_second]
    ring
  · intro i
    exact (holderAugmentedForward_moment hΩ hb hUD hα a b q t i).symm

end PlanarArxiv.Construction
