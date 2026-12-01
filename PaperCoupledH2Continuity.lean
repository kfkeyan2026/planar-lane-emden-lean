import PaperCoupledHigherLpContinuity
import LinearHigherWitnessNative
import ProjectionSobolevSecondNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 4
noncomputable section
open PlanarPDE.NormalizedBoundary
open scoped NNReal
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear
open ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set E} {ι T : Type*} [Fintype ι] [TopologicalSpace T]
local notation "X" => closure Ω →ᵇ ℝ
local notation "Y" => (X×X)×(ι→ℝ)

/-- True W2,2 operator-norm continuity, expressed uniformly on the full
unit forcing ball and for all genuine weak Hessian witnesses. The global
H2 theorem supplies the regularity itself; it is not a premise. -/
theorem coupled_inverse_H2_operator_continuousAt
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (A B : T→X) (Q : T→ι→X) (S : T→(X×X)→L[ℝ]Y)
    (a b : T→E→ℝ) (q : T→ι→E→ℝ)
    (hA : ∀ t (x : closure Ω),A t x=a t x) (hB : ∀ t (x : closure Ω),B t x=b t x)
    (hQ : ∀ t j (x : closure Ω),Q t j x=q t j x)
    (hSol : ∀ t (h : X×X),ContinuousCoupledSolution Ω (a t) (b t) (q t)
      (closedDatumExtension h.1) (closedDatumExtension h.2)
      (closedDatumExtension (S t h).1.1) (closedDatumExtension (S t h).1.2) (S t h).2)
    {t₀ : T} (hAc : ContinuousAt A t₀) (hBc : ContinuousAt B t₀)
    (hQc : ∀ j,ContinuousAt (fun t=>Q t j) t₀) (hSc : ContinuousAt S t₀) :
    (∀ t (h : X×X),MemW2 (closedDatumExtension (S t h).1.1) Ω ∧
      MemW2 (closedDatumExtension (S t h).1.2) Ω) ∧
    (∀ t (h : X×X),MemW2
      (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω ∧
      MemW2
      (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω) ∧
    ∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ h : X×X,‖h‖≤1 →
      ∀ wU : DeGiorgi.MemW1pWitness 2
        (fun x=>closedDatumExtension (S t h).1.1 x-closedDatumExtension (S t₀ h).1.1 x) Ω,
      ∀ wdU : ∀ j : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wU.weakGrad x j) Ω,
      ∀ wV : DeGiorgi.MemW1pWitness 2
        (fun x=>closedDatumExtension (S t h).1.2 x-closedDatumExtension (S t₀ h).1.2 x) Ω,
      ∀ wdV : ∀ j : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>wV.weakGrad x j) Ω,
        w22Size wU wdU+w22Size wV wdV<ε := by
  obtain ⟨hind,hdiff,hcont⟩ := coupled_inverse_higher_Lp_operator_continuousAt hΩ hb hgraph
    (r:=2) le_rfl A B Q S a b q hA hB hQ hSol hAc hBc hQc hSc
  have hmem {u : E → ℝ}
      (hu : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal 2) u Ω) :
      MemW2 u Ω := by
    apply memWkp_two_exists_second_witness (by norm_num) hΩ
    simpa using hu
  refine ⟨fun t h => ⟨hmem (hind t h).1,hmem (hind t h).2⟩,
    fun t h => ⟨hmem (hdiff t h).1,hmem (hdiff t h).2⟩,?_⟩
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [htwo] at hcont
  exact hcont

end PlanarArxiv.Construction
