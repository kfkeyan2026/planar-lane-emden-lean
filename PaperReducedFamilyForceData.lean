import PaperActualReducedFamilyData
import ReducedForceMultiplier
import ReducedCanonicalOuterCoefficients

set_option autoImplicit false
noncomputable section
open Set
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations
open scoped BoundedContinuousFunction
namespace PlanarArxiv.Construction.ActualReducedFamily
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
  {k₀ k₁ ρ H Cg m η M Cc p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}

def force (a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (t:Icc k₀ k₁ × K) (i:Fin N):E :=
  nonlinearForce p ((t.1:ℝ)*p) (a.correctedU t) (a.correctedV t) ((t.2:Fin N→E) i) (3*ρ)
def normalizedForce (a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (t:Icc k₀ k₁ × K) (i:Fin N):E :=
  (p^2/(canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1)) • a.force t i


end PlanarArxiv.Construction.ActualReducedFamily
