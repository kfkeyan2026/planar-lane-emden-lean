import LeastEnergyActualGreenContinuousRange
import GreenQuotientLpDirichlet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def continuousGreenRep {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (f : Lp ℝ r (volume.restrict Ω)) : E →ᵇ ℝ :=
  closedDatumExtension (actualGreenContinuousOperator hΩ hb hg r f)

theorem continuousGreenRep_coeFn {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {D r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] (s : ℝ≥0∞) [Fact (1 ≤ s)]
    (hD : 0 < D) (hr : 1 < r) (hr2 : r ≤ 2)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ Ω, ‖x-y‖ < D)
    (f : Lp ℝ (ENNReal.ofReal r) (volume.restrict Ω)) :
    (greenLpOperator hΩ hb hg (ENNReal.ofReal r) s f : E → ℝ) =ᵐ[volume.restrict Ω]
      continuousGreenRep hΩ hb hg (ENNReal.ofReal r) f := by
  rw [←actualGreenContinuousOperator_toLp hΩ hb hg s hD hr hr2 hdiam f]
  exact closedDatumLpOperator_coeFn hΩ s _

/-- When the actual source has a bounded representative, the same continuous
Lr inverse solves the genuine all-H01 Dirichlet equation for that source. -/
theorem continuousGreenRep_isH01Poisson {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {D r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hD : 0 < D) (hr : 1 < r) (hr2 : r ≤ 2)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ Ω, ‖x-y‖ < D)
    (f : Lp ℝ (ENNReal.ofReal r) (volume.restrict Ω))
    {g : E → ℝ} (hgM : MemLp g ∞ (volume.restrict Ω))
    (he : (f : E → ℝ) =ᵐ[volume.restrict Ω] g) :
    IsH01Poisson Ω g (continuousGreenRep hΩ hb hg (ENNReal.ofReal r) f) := by
  let b := hgM.toLp g
  have hfb : f = linftyInclusion (volume.restrict Ω) (ENNReal.ofReal r) b := by
    apply Lp.ext
    exact he.trans (hgM.coeFn_toLp.symm.trans (linftyInclusion_coeFn _ _ b).symm)
  apply (boundedGreenOperator_graph hΩ hb hg b hgM.coeFn_toLp.symm
    (continuousGreenRep hΩ hb hg (ENNReal.ofReal r) f).continuous.continuousOn).mp
  intro x
  change closedDatumExtension (actualGreenContinuousOperator hΩ hb hg (ENNReal.ofReal r) f) x = _
  rw [closedDatumExtension_apply _ x x.property,hfb,
    actualGreenContinuousOperator_on_bounded hΩ hb hg hD hr hr2 hdiam]

end PlanarPDE.GreenQuotient
