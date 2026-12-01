import LinearSecondDerivativeLpOperators
import LinearClosedDatumLpOperator
import LinearHigherWitnessNative
import PaperFiniteC2AllExponent
import PaperClosedDirichletGraph
import LinearClosedDirichletGraphBridge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open scoped NNReal
open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual fixed-domain Dirichlet inverse has bounded first and second
derivative operators at every finite exponent at least two. The PDE gives
the higher regularity, and closed graphs give genuine operator bounds. -/
theorem closed_dirichlet_higher_Lp_operators {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G) :
    ∃ S : (closure Ω →ᵇ ℝ) →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω),
    ∃ D : Fin 2 → (closure Ω →ᵇ ℝ) →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω),
    ∃ H : Fin 2 → Fin 2 → (closure Ω →ᵇ ℝ) →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω),
      (∀ f, (S f : E → ℝ) =ᵐ[volume.restrict Ω] closedDatumExtension (G f)) ∧
      (∀ f i, DeGiorgi.HasWeakPartialDeriv i (D i f) (S f) Ω) ∧
      (∀ f i j, DeGiorgi.HasWeakPartialDeriv j (H i j f) (D i f) Ω) := by
  let S := (closedDatumLpOperator hΩ (ENNReal.ofReal p)).comp G
  have hS (f : closure Ω →ᵇ ℝ) :
      (S f : E → ℝ) =ᵐ[volume.restrict Ω] closedDatumExtension (G f) :=
    closedDatumLpOperator_coeFn hΩ (ENNReal.ofReal p) (G f)
  have hreg (f : closure Ω →ᵇ ℝ) :
      ∃ w : DeGiorgi.MemW1pWitness 2 (closedDatumExtension (G f)) Ω,
        SecondWitnessAtExponent (ENNReal.ofReal p) w := by
    have hP : IsH01Poisson Ω (closedDatumExtension f) (closedDatumExtension (G f)) :=
      (hG f _ _ (fun x hx => closedDatumExtension_apply f x (subset_closure hx))
        (closedDatumExtension (G f)).continuous.continuousOn).mp
        (fun x => closedDatumExtension_apply (G f) x x.property)
    refine ⟨hP.1.1.someWitness,?_⟩
    have h2 := finite_C2_continuous_poisson_global_W2_all hΩ hb hgraph
      (closedDatumExtension f).continuous.continuousOn hP
      (closedDatumExtension (G f)).continuous.continuousOn (r:=2) (by norm_num)
    have h2' : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 2
        (closedDatumExtension (G f)) Ω := by simpa using h2
    exact secondWitnessAtExponent_of_native (by simpa using ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ p by linarith))
      hΩ _ (fun i => memWkp_two_gradient_memW1p (by norm_num) (by norm_num) hΩ h2' _ i)
      (finite_C2_continuous_poisson_global_W2_all hΩ hb hgraph
        (closedDatumExtension f).continuous.continuousOn hP
        (closedDatumExtension (G f)).continuous.continuousOn (by linarith))
  obtain ⟨D,H,hD,hH⟩ := exists_second_derivative_Lp_operators hΩ hp S
    (fun f => closedDatumExtension (G f)) hS hreg
  exact ⟨S,D,H,hS,hD,hH⟩

end PlanarArxiv.Construction
