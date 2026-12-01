import EndpointSelectedSource
import EndpointExhaustionCompactFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original quantitative center selection gives the uniform center
convergence needed by all the same-stage measure limits. -/
theorem EndpointCompactConstruction.centers_uniform {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁:ℝ} {ξstar:Fin N→E}
    (F:EndpointCompactConstruction hΩ hb hg k₀ k₁ ξstar) :
    ∀ε>0,∃Q:ℝ,F.P≤Q ∧ ∀p hp,Q≤p→∀κ,
      ‖(F.Ξ p hp κ:Fin N→E)-ξstar‖<ε := by
  intro ε hε
  have hlim:Tendsto (fun p:ℝ=>F.C*(1+Real.log p)/p) atTop (𝓝 0):=by
    simpa only [mul_div_assoc,mul_zero] using logarithmic_error_scale_tendsto.const_mul F.C
  obtain ⟨Q,hQ⟩:=eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max F.P Q,le_max_left _ _,?_⟩
  intro p hp hpQ κ
  have hp0:0<p:=F.hP.trans_le hp
  have hsmall:=hQ p ((le_max_right _ _).trans hpQ)
  exact ((F.selected p hp κ).2.2.1.trans (by
    apply div_le_div_of_nonneg_right _ hp0.le
    exact mul_le_mul_of_nonneg_left (by linarith : Real.log p≤1+Real.log p) F.hC.le)).trans_lt hsmall

/-- The missing source-measure data belong to the very same actual stage
construction, not to a newly selected family. -/
theorem EndpointCompactConstruction.source {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁:ℝ} {ξstar:Fin N→E}
    (F:EndpointCompactConstruction hΩ hb hg k₀ k₁ ξstar)
    (hk₀:0<k₀) (hk:k₀≤k₁) : SelectedSourceLimit F.A F.Ξ ξstar := by
  exact actual_selected_source_limit hΩ hb hg F.hJ hk₀ hk F.hm2 F.hρ F.hH F.hCg.le
    F.hK F.hinside F.hsep F.hη F.hM (F.hχ2.of_le (by norm_num)) F.hnear
    F.A F.Ξ F.inner F.centers_uniform (fun p hp κ=>(F.selected p hp κ).2.1)

end RadialPower.ReducedEquations
