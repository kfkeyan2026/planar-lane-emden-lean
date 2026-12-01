import ReducedCanonicalStressDifferentialIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalCircleCoefficientBoundsIntegrated

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology ContDiff

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Differentiating the actual canonical Green stress identifies its
configuration derivative with the interaction-gradient derivative, with
all circle mixed regularity now supplied internally. -/
theorem canonical_interaction_gradient_actual_differential {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ cu cv:ℝ}
    (hρ:0<ρ) (hc:cu*cv≠0) {U:Set (Fin N→E)} (hU:IsOpen U)
    (hinside:∀ξ∈U,∀i,Metric.ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈U,∀i j,i≠j→Disjoint (Metric.ball (ξ i) (4*ρ)) (Metric.ball (ξ j) (4*ρ)))
    (i:Fin N) :
    let A := canonicalCircleGradientPair hΩ hb hg ρ cu cv i
    let DA := fun ξ θ=>movingParameterDerivative
      (fun z:(Fin N→E)×ℝ=>A z.1 z.2) (ξ,θ)
    ContDiffOn ℝ 1 (fun ξ=>canonicalInteractionGradient hΩ hb hg ξ i) U ∧
      ∀ξ∈U,HasFDerivAt (fun β=>canonicalInteractionGradient hΩ hb hg β i)
        ((cu*cv)⁻¹ • circleStressDifferential (3*ρ) A DA ξ) ξ ∧
        (cu*cv) • fderiv ℝ (fun β=>canonicalInteractionGradient hΩ hb hg β i) ξ =
          circleStressDifferential (3*ρ) A DA ξ := by
  dsimp only
  obtain ⟨hA,hDA,hd⟩ := canonicalCircleGradientPair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ cu cv
    hinside hsep i
  exact canonical_interaction_gradient_C1_from_circle_jets hΩ hb hg hρ hc hU hinside hsep i _
    (hA.continuousOn.mono (fun _ h=>⟨h.1,mem_univ _⟩))
    (hDA.mono (fun _ h=>⟨h.1,mem_univ _⟩)) (fun ξ hξ θ _=>hd ξ hξ θ)

end PlanarArxiv.Construction
