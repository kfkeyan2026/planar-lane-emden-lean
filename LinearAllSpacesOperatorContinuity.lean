import LinearCoupledHigherLpContinuity
import LinearCoupledLowerW2Continuity
import LinearCoupledStrongOperatorContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set E} {ι T : Type*} [Fintype ι] [TopologicalSpace T]
local notation "X" => closure Ω →ᵇ ℝ
local notation "Y" => (X×X)×(ι→ℝ)

/-- Genuine Sobolev operator continuity on the full unit forcing ball.
The membership clauses ensure the weak-witness assertions are inhabited. -/
def W2OperatorContinuousAt (r : ℝ) (S : T→(X×X)→L[ℝ]Y) (t₀ : T) : Prop :=
  (∀ t (h : X×X),MemWkp 2 (ENNReal.ofReal r) (closedDatumExtension (S t h).1.1) Ω ∧
    MemWkp 2 (ENNReal.ofReal r) (closedDatumExtension (S t h).1.2) Ω) ∧
  (∀ t (h : X×X),MemWkp 2 (ENNReal.ofReal r)
    (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω ∧
    MemWkp 2 (ENNReal.ofReal r)
    (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω) ∧
  ∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ h : X×X,‖h‖≤1 →
    ∀ wU : DeGiorgi.MemW1pWitness (ENNReal.ofReal r)
      (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω,
    ∀ wdU : ∀ j : Fin 2,DeGiorgi.MemW1pWitness (ENNReal.ofReal r) (fun x=>wU.weakGrad x j) Ω,
    ∀ wV : DeGiorgi.MemW1pWitness (ENNReal.ofReal r)
      (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω,
    ∀ wdV : ∀ j : Fin 2,DeGiorgi.MemW1pWitness (ENNReal.ofReal r) (fun x=>wV.weakGrad x j) Ω,
      secondWeakLpSize wU wdU+secondWeakLpSize wV wdV<ε

def H01OperatorContinuousAt (S : T→(X×X)→L[ℝ]Y) (t₀ : T) : Prop :=
  (∀ t (h : X×X),DeGiorgi.MemH01
    (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω ∧
    DeGiorgi.MemH01
    (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω) ∧
  ∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ h : X×X,‖h‖≤1 →
    ∀ wU : DeGiorgi.MemW1pWitness 2
      (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω,
    ∀ wV : DeGiorgi.MemW1pWitness 2
      (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω,
      ProjectionBoundaryRegularity.w12Size wU+ProjectionBoundaryRegularity.w12Size wV<ε

/-- The same inverse and common multipliers are continuous in the closed
uniform norm, H01, and every finite W2,r with r>1. -/
def FullInverseOperatorContinuity (S : T→(X×X)→L[ℝ]Y) : Prop :=
  Continuous S ∧ (∀ t₀,H01OperatorContinuousAt S t₀) ∧
    ∀ r : ℝ,1<r → ∀ t₀,W2OperatorContinuousAt r S t₀

theorem coupled_inverse_all_function_spaces_continuous
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x)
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
    have hs := coupled_inverse_strong_operator_continuousAt hΩ hb hgraph A B Q S a b q
      hA hB hQ hSol hAc.continuousAt hBc.continuousAt
      (fun j=>(hQc j).continuousAt) hSc.continuousAt (t₀:=t₀)
    refine ⟨hs.1,?_⟩
    intro ε hε
    filter_upwards [hs.2 ε hε] with t ht
    intro h hh
    exact (ht h hh).2
  · intro r hr t₀
    by_cases hr2 : r≤2
    · exact coupled_inverse_lower_W2_operator_continuousAt hΩ hb hgraph A B Q S a b q
        hA hB hQ hSol hAc.continuousAt hBc.continuousAt
        (fun j=>(hQc j).continuousAt) hSc.continuousAt hr hr2
    · exact coupled_inverse_higher_Lp_operator_continuousAt hΩ hb hgraph (le_of_not_ge hr2)
        A B Q S a b q hA hB hQ hSol hAc.continuousAt hBc.continuousAt
        (fun j=>(hQc j).continuousAt) hSc.continuousAt

end RadialPower.ProjectedLinear
