import PaperCoupledHigherLpContinuity
import PaperCoupledLowerW2Continuity
import PaperCoupledH01Continuity
import LinearAllSpacesOperatorContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048
noncomputable section
open PlanarPDE.NormalizedBoundary
open scoped NNReal
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set E} {ι T : Type*} [Fintype ι] [TopologicalSpace T]
local notation "X" => closure Ω →ᵇ ℝ
local notation "Y" => (X×X)×(ι→ℝ)

theorem coupled_inverse_all_function_spaces_continuous
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    (A B : T→X) (Q : T→ι→X) (S : T→(X×X)→L[ℝ]Y)
    (a b : T→E→ℝ) (q : T→ι→E→ℝ)
    (hA : ∀ t (x : closure Ω),A t x=a t x) (hB : ∀ t (x : closure Ω),B t x=b t x)
    (hQ : ∀ t j (x : closure Ω),Q t j x=q t j x)
    (hSol : ∀ t (h : X×X),ContinuousCoupledSolution Ω (a t) (b t) (q t)
      (closedDatumExtension h.1) (closedDatumExtension h.2)
      (closedDatumExtension (S t h).1.1) (closedDatumExtension (S t h).1.2) (S t h).2)
    (hAc : Continuous A) (hBc : Continuous B)
    (hQc : ∀ j,Continuous (fun t=>Q t j)) (hSc : Continuous S) :
    FullInverseOperatorContinuity S := by
  refine ⟨hSc,?_,?_⟩
  · intro t₀
    exact coupled_inverse_H01_operator_continuousAt hΩ hb A B Q S a b q
      hA hB hQ hSol hAc.continuousAt hBc.continuousAt
      (fun j=>(hQc j).continuousAt) hSc.continuousAt
  · intro r hr t₀
    by_cases hr2 : r≤2
    · exact coupled_inverse_lower_W2_operator_continuousAt hΩ hb hgraph A B Q S a b q
        hA hB hQ hSol hAc.continuousAt hBc.continuousAt
        (fun j=>(hQc j).continuousAt) hSc.continuousAt hr hr2
    · exact coupled_inverse_higher_Lp_operator_continuousAt hΩ hb hgraph (le_of_not_ge hr2)
        A B Q S a b q hA hB hQ hSol hAc.continuousAt hBc.continuousAt
        (fun j=>(hQc j).continuousAt) hSc.continuousAt

end PlanarArxiv.Construction
