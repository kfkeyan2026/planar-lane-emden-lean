import MatchingGreenCanonicalDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set V}

/-- Canonical regular part, with the spatial point first and the pole second.
The off-domain convention makes a total function without asserting regularity there. -/
def regularPartJoint (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (z : V × V) : ℝ := by
  classical
  exact if hξ : z.2 ∈ Ω then greenRegularPart hΩ hΩb hgraph z.2 hξ z.1 else 0

def canonicalRobin (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (ξ : V) : ℝ :=
  regularPartJoint hΩ hΩb hgraph (ξ,ξ)

def canonicalGreen (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (z : V × V) : ℝ :=
  -Real.log ‖z.1-z.2‖/(2*Real.pi)-regularPartJoint hΩ hΩb hgraph z

theorem regularPartJoint_eq_greenRegularPart
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {ξ : V} (hξ : ξ ∈ Ω) (x : V) :
    regularPartJoint hΩ hΩb hgraph (x,ξ) = greenRegularPart hΩ hΩb hgraph ξ hξ x := by
  simp [regularPartJoint,hξ]

theorem regularPartJoint_eq_map
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {ξ : V} (hξ : ξ ∈ Ω) (x : closure Ω) :
    regularPartJoint hΩ hΩb hgraph (x,ξ) = regularPartMap hΩ hΩb hgraph ξ x := by
  rw [regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ,
    regularPartMap_apply hΩ hΩb hgraph hξ]

end RadialPower.MatchingGreen
