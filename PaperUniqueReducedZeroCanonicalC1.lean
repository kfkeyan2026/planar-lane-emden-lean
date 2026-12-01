import UniqueReducedZeroCanonicalC1
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalStressPointwiseIntegrated
import GeometricConfigurationRadius

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped ContDiff Topology
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual interaction gradient is genuinely C1 at every admissible
configuration, obtained from the fixed-radius canonical stress identity. -/
theorem canonical_configuration_gradient_contDiffAt {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ξ:Fin N→E}
    (hξ:ξ∈admissibleConfigurations N Ω) :
    ContDiffAt ℝ 1 (canonicalInteractionGradient hΩ hb hg) ξ := by
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hsub:({ξ}:Set (Fin N→E))⊆admissibleConfigurations N Ω:=by
    intro β hβ
    simpa only [mem_singleton_iff.mp hβ] using hξ
  obtain ⟨ρ,hρ,hi,hs⟩:=compact_configuration_radius hΩ isCompact_singleton hsub
  apply contDiffAt_pi.mpr
  intro i
  exact (canonical_interaction_gradient_pointwise_differential
    (cu:=1) (cv:=1) hΩ hb hg hholder hα₀ hα₀1 hρ (by norm_num) ξ
    (hi ξ (mem_singleton ξ)) (hs ξ (mem_singleton ξ)) i).1

end PlanarArxiv.Construction
