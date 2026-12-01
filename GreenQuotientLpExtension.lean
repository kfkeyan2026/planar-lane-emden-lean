import GreenQuotientBoundedOperator
import LinearAELinearLpMap
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Normed.Operator.Extend

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectedLinear
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def linftyInclusion {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (r : ℝ≥0∞) [Fact (1 ≤ r)] : Lp ℝ ∞ μ →ₗ[ℝ] Lp ℝ r μ :=
  SmoothLp.aeFunctionLinearMap μ r (fun f : Lp ℝ ∞ μ => (f : X → ℝ))
    (fun f => (Lp.memLp f).mono_exponent le_top)
    (fun f g => Lp.coeFn_add f g) (fun c f => Lp.coeFn_smul c f)

theorem linftyInclusion_coeFn {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : Lp ℝ ∞ μ) :
    (linftyInclusion μ r f : X → ℝ) =ᵐ[μ] f :=
  SmoothLp.aeFunctionLinearMap_coeFn μ r _ _ _ _ f

theorem linftyInclusion_denseRange {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ∞) :
    DenseRange (linftyInclusion μ r) := by
  refine (BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (p := r) hr).mono ?_
  rintro _ ⟨f,rfl⟩
  refine ⟨BoundedContinuousFunction.toLp ∞ μ ℝ f,?_⟩
  apply Lp.ext
  filter_upwards [linftyInclusion_coeFn μ r (BoundedContinuousFunction.toLp ∞ μ ℝ f),
    BoundedContinuousFunction.coeFn_toLp ∞ μ ℝ f,
    BoundedContinuousFunction.coeFn_toLp r μ ℝ f] with x hx htop hr'
  exact hx.trans (htop.trans hr'.symm)

/-- Extension of the actual bounded-source Dirichlet map to the full source
Lp space. The following theorems require and use the proved Lr-to-Ls bound;
no arbitrary solution or operator is supplied as a premise. -/
def greenLpOperator {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (r s : ℝ≥0∞)
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] :
    Lp ℝ r (volume.restrict Ω) →L[ℝ] Lp ℝ s (volume.restrict Ω) :=
  (boundedGreenToLp hΩ hb hg s).toLinearMap.extendOfNorm
    (linftyInclusion (volume.restrict Ω) r)

theorem greenLpOperator_on_bounded {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (r s : ℝ≥0∞)
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hr : r ≠ ∞)
    (hbound : ∃C : ℝ, ∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s f‖ ≤ C * ‖linftyInclusion (volume.restrict Ω) r f‖)
    (f : Lp ℝ ∞ (volume.restrict Ω)) :
    greenLpOperator hΩ hb hg r s (linftyInclusion (volume.restrict Ω) r f) =
      boundedGreenToLp hΩ hb hg s f :=
  LinearMap.extendOfNorm_eq (linftyInclusion_denseRange _ r hr) hbound f

theorem greenLpOperator_norm_le {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (r s : ℝ≥0∞)
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hr : r ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s f‖ ≤ C * ‖linftyInclusion (volume.restrict Ω) r f‖) :
    ‖greenLpOperator hΩ hb hg r s‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (linftyInclusion_denseRange _ r hr) hC hbound

end PlanarPDE.GreenQuotient
