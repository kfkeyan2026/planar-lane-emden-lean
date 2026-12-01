import EndpointExhaustionDatum
import EndpointCompactSource
import EndpointMeasureUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- One threshold controls all literal scalar, exterior and four measure
errors for the same constructed solution and its actual maxima. -/
theorem EndpointCompactConstruction.uniform_data
    {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x} {k₀ k₁ : ℝ}
    {ξstar : Fin N → E}
    (F : EndpointCompactConstruction hΩ hb hg k₀ k₁ ξstar)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ p : ℝ, Q ≤ p → ∀ κ : Icc k₀ k₁,
      ∃ D : EndpointPositiveDatum Ω N p κ,
        EndpointScalarAccuracy D ξstar ε ∧
        EndpointOuterAccuracy hΩ hb hg D ξstar r ε ∧
        EndpointMeasureAccuracy D ξstar ε := by
  classical
  obtain ⟨QC,hPC,hcenter⟩ := F.centers_uniform ε hε
  obtain ⟨QS,_hPS,hscale⟩ := F.scale_uniform hk₀ hε
  obtain ⟨QH,_hPH,hpeaks⟩ := F.peaks_uniform hε
  obtain ⟨QO,_hPO,houter⟩ := F.outer_uniform hk₀ hr hε
  obtain ⟨QM,_hPM,hmeasure⟩ := F.measures_uniform hk₀ hk ε hε
  let Q := max (max (max QC QS) (max QH QO)) QM
  have hQC : QC ≤ Q := (le_max_left QC QS).trans
    ((le_max_left (max QC QS) (max QH QO)).trans (le_max_left _ QM))
  have hQS : QS ≤ Q := (le_max_right QC QS).trans
    ((le_max_left (max QC QS) (max QH QO)).trans (le_max_left _ QM))
  have hQH : QH ≤ Q := (le_max_left QH QO).trans
    ((le_max_right (max QC QS) (max QH QO)).trans (le_max_left _ QM))
  have hQO : QO ≤ Q := (le_max_right QH QO).trans
    ((le_max_right (max QC QS) (max QH QO)).trans (le_max_left _ QM))
  have hQM : QM ≤ Q := le_max_right _ _
  refine ⟨Q,F.hP.trans_le (hPC.trans hQC),?_⟩
  intro p hpQ κ
  have hp : F.P ≤ p := hPC.trans (hQC.trans hpQ)
  choose xU xV hU hV herr using hpeaks p hp (hQH.trans hpQ) κ
  let D := F.toEndpointDatum p hp κ xU xV hU hV
  refine ⟨D,?_,?_,?_⟩
  · exact ⟨hcenter p hp (hQC.trans hpQ) κ,herr,hscale p hp (hQS.trans hpQ) κ⟩
  · exact houter p hp (hQO.trans hpQ) κ
  · intro f hf j
    simpa only [D,toEndpointDatum,EndpointPositiveDatum.density,measureDensity] using
      hmeasure p hp (hQM.trans hpQ) κ f hf j

end RadialPower.ReducedEquations
