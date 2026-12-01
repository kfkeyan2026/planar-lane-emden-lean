import PaperConformalEnergyWithField
import PaperOutwardHolomorphicField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual
namespace PlanarArxiv.BoundaryFlux

/-- The main energy inequality of Proposition 2.12 under the original
simply connected C2-domain hypothesis. Both the outward holomorphic field
and every source/normal/flux estimate are constructed in the proof. -/
theorem original_conformal_energy_bound (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hsimple : IsSimplyConnected D.region) :
    ∃C>0,∀p q : ℝ,2 ≤ p → 2 ≤ q → ∀Z : Solution D p q,
      P p q*solutionEnergy Z ≤ C*peak D Z.u*peak D Z.v := by
  obtain ⟨X,c,hc,hX,hCR,hout⟩ := Conformal.original_outward_holomorphic_field D hg hsimple
  obtain ⟨B,hB,hbound⟩ := actual_conformal_source_and_energy_bounds D hg
    hsimple.isPathConnected.isConnected.isPreconnected X hX hCR hc hout
  refine ⟨2*B,by positivity,?_⟩
  intro p q hp hq Z
  exact (hbound p q hp hq Z).2

end PlanarArxiv.BoundaryFlux
