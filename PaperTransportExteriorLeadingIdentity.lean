import PaperTransportActualExteriorLeading
import PaperConstructionMatchedCells

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set RadialShooting
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching ProjectionCell MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The transported leading functions use precisely the original actual
finite-profile masses and physical projection amplitudes. -/
theorem actualLeadingGreen_eq_mass {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (x : Plane) :
    actualLeadingGreenU hΩ hb hgraph p κ ξ z x=
      ∑ j, (2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+(z j).1)*
        massA (matchedProfile p κ (z j).2 hp hq)/(κ*p))*canonicalGreen hΩ hb hgraph (x,ξ j) ∧
    actualLeadingGreenV hΩ hb hgraph p κ ξ z x=
      ∑ j, (2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+(z j).1)*
        massB (matchedProfile p κ (z j).2 hp hq)/p)*canonicalGreen hΩ hb hgraph (x,ξ j) := by
  constructor
  · unfold actualLeadingGreenU
    apply Finset.sum_congr rfl
    intro j _
    simp only [shiftedCoefficient_eq_actual p κ (z j).2 hp hq,matchedProfile]
    ring
  · unfold actualLeadingGreenV
    apply Finset.sum_congr rfl
    intro j _
    simp only [shiftedCoefficient_eq_actual p κ (z j).2 hp hq,matchedProfile]
    ring

end PlanarArxiv.Construction
