import MatchingGreenPoleC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen

/-- Finite-dimensional parameter derivatives may be evaluated jointly in
space. This uses pointwise continuity in each parameter direction, not false
operator-norm continuity of the spatial evaluation functionals. -/
theorem continuousOn_evaluated_parameter_derivative
    {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {s : Set P} {D : P → P →L[ℝ] C(X,ℝ)} (hD : ContinuousOn D s) :
    ContinuousOn (fun z : P × X => (ContinuousMap.evalCLM ℝ z.2).comp (D z.1))
      (s ×ˢ univ) := by
  apply continuousOn_clm_apply.mpr
  intro h
  have hc : ContinuousOn (fun z : P × X => D z.1 h) (s ×ˢ univ) :=
    ((ContinuousLinearMap.apply ℝ C(X,ℝ) h).continuous.comp_continuousOn
      (hD.comp continuous_fst.continuousOn (fun z hz => hz.1)))
  exact hc.eval continuous_snd.continuousOn

end RadialPower.MatchingGreen
