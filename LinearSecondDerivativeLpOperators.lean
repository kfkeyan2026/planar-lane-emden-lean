import LinearWeakDerivativeLpOperator
import LinearHigherWitnessOperations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine everywhere-defined first and second weak derivatives are bounded
linear operators. Their linearity and boundedness are proved by uniqueness
and closed graphs, rather than included among the regularity premises. -/
theorem exists_second_derivative_Lp_operators
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Ω : Set E} (hΩ : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (S : X →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω))
    (u : X → E → ℝ)
    (hS : ∀ x, (S x : E → ℝ) =ᵐ[volume.restrict Ω] u x)
    (hreg : ∀ x, ∃ w : DeGiorgi.MemW1pWitness 2 (u x) Ω,
      SecondWitnessAtExponent (ENNReal.ofReal p) w) :
    ∃ D : Fin 2 → X →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω),
      ∃ H : Fin 2 → Fin 2 → X →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω),
        (∀ x i, DeGiorgi.HasWeakPartialDeriv i (D i x) (S x) Ω) ∧
        (∀ x i j, DeGiorgi.HasWeakPartialDeriv j (H i j x) (D i x) Ω) := by
  let w := fun x => (hreg x).choose
  have hw (x : X) : SecondWitnessAtExponent (ENNReal.ofReal p) (w x) :=
    (hreg x).choose_spec
  have hp1 : 1 ≤ ENNReal.ofReal p := Fact.out
  have hex (i : Fin 2) (x : X) :
      ∃ g : Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω),
        DeGiorgi.HasWeakPartialDeriv i g (S x) Ω := by
    refine ⟨((hw x).1.2 i).toLp (fun y => (w x).weakGrad y i),?_⟩
    exact weakPartial_congr_ae ((w x).isWeakGrad i) (hS x).symm
      ((hw x).1.2 i).coeFn_toLp.symm
  let D := fun i => weakDerivativeLpOperator hΩ hp i S (hex i)
  have hD (x : X) (i : Fin 2) : DeGiorgi.HasWeakPartialDeriv i (D i x) (S x) Ω :=
    weakDerivativeLpOperator_spec hΩ hp i S (hex i) x
  have hDeq (x : X) (i : Fin 2) :
      (D i x : E → ℝ) =ᵐ[volume.restrict Ω] (fun y => (w x).weakGrad y i) := by
    have hd := weakPartial_congr_ae (hD x i) (hS x) (Filter.EventuallyEq.rfl)
    exact hd.ae_eq hΩ ((w x).isWeakGrad i) ((Lp.memLp (D i x)).locallyIntegrable hp1)
      (((hw x).1.2 i).locallyIntegrable hp1)
  have hex2 (i j : Fin 2) (x : X) :
      ∃ g : Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω),
        DeGiorgi.HasWeakPartialDeriv j g (D i x) Ω := by
    obtain ⟨wd,hwd⟩ := (hw x).2 i
    refine ⟨(hwd.2 j).toLp (fun y => wd.weakGrad y j),?_⟩
    exact weakPartial_congr_ae (wd.isWeakGrad j) (hDeq x i).symm (hwd.2 j).coeFn_toLp.symm
  refine ⟨D,(fun i j => weakDerivativeLpOperator hΩ hp j (D i) (hex2 i j)),hD,?_⟩
  intro x i j
  exact weakDerivativeLpOperator_spec hΩ hp j (D i) (hex2 i j) x

end RadialPower.ProjectedLinear
