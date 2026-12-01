import LeastEnergyActualGreenContinuousBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectedLinear
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The continuous closed-domain representative of the genuine Lr inverse. -/
def actualGreenContinuousOperator {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Lp ℝ r (volume.restrict Ω) →L[ℝ] (closure Ω →ᵇ ℝ) :=
  (boundedGreenOperator hΩ hb hg).toLinearMap.extendOfNorm
    (linftyInclusion (volume.restrict Ω) r)

theorem actualGreenContinuousOperator_on_bounded {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {D r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hD : 0 < D) (hr : 1 < r) (hr2 : r ≤ 2)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ Ω, ‖x-y‖ < D)
    (f : Lp ℝ ∞ (volume.restrict Ω)) :
    actualGreenContinuousOperator hΩ hb hg (ENNReal.ofReal r)
      (linftyInclusion (volume.restrict Ω) (ENNReal.ofReal r) f) =
      boundedGreenOperator hΩ hb hg f := by
  obtain ⟨C,_,hC⟩ := actual_boundedGreenOperator_has_source_norm_bound hΩ hb hg hD hr hr2 hdiam
  exact LinearMap.extendOfNorm_eq (linftyInclusion_denseRange _ _ (by simp)) ⟨C,hC⟩ f

/-- Every finite or infinite target exponent uses the same actual continuous
Dirichlet representative. The norm estimate is proved internally. -/
theorem actualGreenContinuousOperator_toLp {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {D r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] (s : ℝ≥0∞) [Fact (1 ≤ s)]
    (hD : 0 < D) (hr : 1 < r) (hr2 : r ≤ 2)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ Ω, ‖x-y‖ < D)
    (f : Lp ℝ (ENNReal.ofReal r) (volume.restrict Ω)) :
    closedDatumLpOperator hΩ s (actualGreenContinuousOperator hΩ hb hg (ENNReal.ofReal r) f) =
      greenLpOperator hΩ hb hg (ENNReal.ofReal r) s f := by
  obtain ⟨C,_,hC⟩ := actual_boundedGreenOperator_has_source_norm_bound hΩ hb hg hD hr hr2 hdiam
  have hbs : ∃ C' : ℝ, ∀ b : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s b‖ ≤ C' *
        ‖linftyInclusion (volume.restrict Ω) (ENNReal.ofReal r) b‖ := by
    refine ⟨‖closedDatumLpOperator hΩ s‖*C,?_⟩
    intro b
    exact ((closedDatumLpOperator hΩ s).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hC b) (norm_nonneg _)).trans_eq (by ring))
  refine (linftyInclusion_denseRange (volume.restrict Ω) (ENNReal.ofReal r)
    (by simp)).induction_on f ?_ ?_
  · exact isClosed_eq ((closedDatumLpOperator hΩ s).continuous.comp
      (actualGreenContinuousOperator hΩ hb hg (ENNReal.ofReal r)).continuous)
      (greenLpOperator hΩ hb hg (ENNReal.ofReal r) s).continuous
  · intro b
    rw [actualGreenContinuousOperator_on_bounded hΩ hb hg hD hr hr2 hdiam,
      greenLpOperator_on_bounded hΩ hb hg _ s (by simp) hbs]
    rfl

theorem actualGreenContinuousOperator_boundary_zero {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {D r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (hD : 0 < D) (hr : 1 < r) (hr2 : r ≤ 2)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ Ω, ‖x-y‖ < D)
    (f : Lp ℝ (ENNReal.ofReal r) (volume.restrict Ω))
    (x : E) (hx : x ∈ frontier Ω) :
    actualGreenContinuousOperator hΩ hb hg (ENNReal.ofReal r) f
      ⟨x,frontier_subset_closure hx⟩ = 0 := by
  refine (linftyInclusion_denseRange (volume.restrict Ω) (ENNReal.ofReal r)
    (by simp)).induction_on f ?_ ?_
  · exact isClosed_eq ((BoundedContinuousFunction.lipschitz_eval_const
      (β := ℝ) (⟨x,frontier_subset_closure hx⟩ : closure Ω)).continuous.comp
      (actualGreenContinuousOperator hΩ hb hg (ENNReal.ofReal r)).continuous) continuous_const
  · intro b
    rw [actualGreenContinuousOperator_on_bounded hΩ hb hg hD hr hr2 hdiam]
    exact (boundedDirichletRep_spec hΩ hb hg b (Lp.memLp b)).2.2.1 hx

end PlanarPDE.GreenQuotient
