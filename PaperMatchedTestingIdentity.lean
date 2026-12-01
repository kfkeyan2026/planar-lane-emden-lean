import PaperConstructionPotentials
import LinearMatchedTestingIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower.ProjectedLinear RadialPower.Geometric RadialPower.Residual
open RadialPower.ProjectionCell RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary

/-- The two physical potential errors in the swapped weak testing formula
are exactly the accepted Lemma3.1 discrepancy; only order and signs inside
absolute values differ. No discrepancy estimate is assumed. -/
theorem matched_physical_potential_discrepancy {n : ℕ} {Ω : Set GramPlane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p) (ξ : Fin n→GramPlane)
    (z : Fin n→ℝ×ℝ) (RU RV : Fin n→GramPlane→ℝ) (i : Fin n) (x : GramPlane) :
    |physicalPotentialDifferenceU (matchedProfile p κ (z i).2 hp hq)
      (p*concentrationRate κ+(z i).1) (ξ i)
      (projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU) x|+
    |physicalPotentialDifferenceV (matchedProfile p κ (z i).2 hp hq)
      (p*concentrationRate κ+(z i).1) (ξ i)
      (projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV) x| =
      localPotentialDiscrepancy hΩ hb hgraph p κ hp hq ξ z RU RV i x := by
  dsimp only [physicalPotentialDifferenceU,physicalPotentialDifferenceV,
    localPotentialDiscrepancy,physicalRadialComponent,matchedCellU,matchedCellV]
  exact (add_comm _ _).trans (congrArg₂ (·+·) (abs_sub_comm _ _) (abs_sub_comm _ _))


end PlanarArxiv.Construction
