import MainPropertiesStatement
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperMainPropertiesJointChosen
import PaperMainPropertiesChosenNondegenerate
import PaperMainPropertiesChosenPolynomial
import PaperMainPropertiesChosenPeaks
import PaperMainPropertiesLocationRates

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations Nondegenerate
  TubeModulation TubeUniqueness IndividualPeaks
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every clause refers to the literal corrected fields of the same A and ξ.
The comparison uses the sum of component supremum norms from the paper. -/
def ActualMainProperties {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr Cforce p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K)
    (κ:Icc k₀ k₁) (ξ:K) (ξstar:Fin N→E) (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (ρs cI Cloc Csingle c:ℝ) : Prop :=
  let U:=fun x=>(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x
  let V:=fun x=>(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x
  let zstar:=((A.d (κ,ξ)).closedU,(A.d (κ,ξ)).closedV)+(A.a (κ,ξ)).closedPair
  let loc:=ξstar+(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
    L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar)
  PositiveClassicalPair Ω p ((κ:ℝ)*p) zstar ∧
  ContDiffOn ℝ 1 U (closure Ω) ∧ ContDiffOn ℝ 1 V (closure Ω) ∧
  OriginalDirichletNondegenerate Ω p ((κ:ℝ)*p) U V ∧
  (∀z,PositiveClassicalPair Ω p ((κ:ℝ)*p) z→
    ‖z.1-zstar.1‖+‖z.2-zstar.2‖≤cI/p^2→z=zstar) ∧
  ‖ξ.val-loc‖≤Cloc/p^2 ∧
  ‖WithLp.toLp 2 ξ.val-WithLp.toLp 2 loc‖≤Cloc/p^2 ∧
  ∃xU xV:Fin N→E,
    (∀i,PhysicalCorePeak U (ξ.val i) ρs (xU i) ∧ PhysicalCorePeak V (ξ.val i) ρs (xV i)) ∧
    ‖xU-loc‖≤Cloc/p^2 ∧ ‖xV-loc‖≤Cloc/p^2 ∧
    ‖WithLp.toLp 2 xU-WithLp.toLp 2 loc‖≤Cloc/p^2 ∧
    ‖WithLp.toLp 2 xV-WithLp.toLp 2 loc‖≤Cloc/p^2 ∧
    (N=1→‖ξ.val-ξstar‖≤Csingle*p*Real.exp (-c*p) ∧
      ‖xU-ξstar‖≤Csingle*p*Real.exp (-c*p) ∧
      ‖xV-ξstar‖≤Csingle*p*Real.exp (-c*p))

end PlanarArxiv.Construction
