import GreenQuotientBoundedOperator
import LinearC1Compactness
import Mathlib.Analysis.Normed.Operator.Compact.Basic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal BoundedContinuousFunction
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectedLinear RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual bounded-source inverse has compact image in the uniform norm.
This uses its genuine closed-domain first-derivative estimate. -/
theorem boundedGreenOperator_isCompact {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x) :
    IsCompactOperator (boundedGreenOperator hΩ hb hg) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (boundedGreenOperator hΩ hb hg).toLinearMap (by norm_num : (0:ℝ)<1)).mpr
  apply closed_domain_C1_precompact hΩ hb hg _ (M := boundedGreenConstant hΩ hb hg)
  rintro g ⟨f,hf,rfl⟩
  have hs := boundedDirichletRep_spec hΩ hb hg f (Lp.memLp f)
  refine ⟨boundedDirichletRep hΩ hb hg f (Lp.memLp f),hs.1,fun _ => rfl,?_⟩
  intro x hx
  have hn : ‖f‖ ≤ 1 := by simpa using hf
  have hbound := hs.2.2.2 x hx
  rw [←Lp.norm_def] at hbound
  exact hbound.trans (by nlinarith [boundedGreenConstant_pos hΩ hb hg])

/-- The same actual bounded-source inverse is compact into every target Ls.
Extension from the full Lr source space is a separate step. -/
theorem boundedGreenToLp_isCompact {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (s : ℝ≥0∞) [Fact (1 ≤ s)] :
    IsCompactOperator (boundedGreenToLp hΩ hb hg s) :=
  (boundedGreenOperator_isCompact hΩ hb hg).clm_comp (closedDatumLpOperator hΩ s)

end PlanarPDE.GreenQuotient
