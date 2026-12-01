import ShootingEndpointActualParameter

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.EndpointParameter
open LargeRatioCorrector RadialPower.Matching

/-- Original `prop:sc-endpoint-parameter`: the literal right-endpoint
variation integral is positive and finite, both shape expansions hold,
and both shape derivatives have the stated endpoint limits. -/
theorem original_shooting_endpoint_parameter :
    let S := shootingEndpoint globalSolution
    let L := actualLinearizedSolution globalSolution S
    (∀r : ℝ, 0 ≤ r →
      HasDerivAt (fun s => (globalSolution s).u r) (L.P r) S ∧
      HasDerivAt (fun s => (globalSolution s).v r) (-L.Q r) S) ∧
    IntegrableOn (fun r : ℝ => r*Real.exp ((globalSolution S).v r)*L.Q r) (Ioi 0) ∧
    0 < endpointDerivative ∧
    Tendsto (deriv (shootingMassA globalSolution)) (𝓝[<] S) (𝓝 (-endpointDerivative)) ∧
    Tendsto (fun κ => (massRatioParameter globalSolution κ-S+2*κ/endpointDerivative)/κ)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun κ => κ*(massRatioParameter globalSolution κ+S-2/(endpointDerivative*κ)))
      atTop (𝓝 0) ∧
    Tendsto radialBP atTop (𝓝 endpointDerivative) ∧
    Tendsto (fun κ => radialAP κ/κ^2) atTop (𝓝 (-endpointDerivative)) := by
  intro S L
  exact ⟨fun r hr => parameter_derivative_identification globalSolution L hr,
    actual_right_mass_derivative_limit.1,endpointDerivative_pos,
    actual_massA_derivative_at_right_endpoint,actual_parameter_small_ratio_remainder,
    actual_parameter_large_ratio_remainder,actual_radialBP_endpoint_limit,
    actual_radialAP_normalized_endpoint_limit⟩

end RadialShooting.EndpointParameter
