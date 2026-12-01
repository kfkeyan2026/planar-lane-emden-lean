import ProfileEndpointsUpperC2
import ProfileEndpointsTailConstants

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.ProfileEndpoints
open LargeRatioCorrector RadialPower
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The endpoint, finite profiles, coefficients and masses are the actual
shooting objects throughout, rather than supplied asymptotic data. -/
structure OriginalProfileEndpointConclusions : Prop where
  endpoint_positive : 0<shootingEndpoint globalSolution
  parameter_at_infinity : Tendsto (massRatioParameter globalSolution) atTop
    (𝓝 (-shootingEndpoint globalSolution))
  parameter_at_zero : Tendsto (massRatioParameter globalSolution) (𝓝[>] 0)
    (𝓝 (shootingEndpoint globalSolution))
  initial_values : lowerEndpointSolution.u 0= -shootingEndpoint globalSolution ∧
    lowerEndpointSolution.v 0=0 ∧ upperEndpointSolution.u 0=shootingEndpoint globalSolution ∧
    upperEndpointSolution.v 0=0
  lower_planar_regularity :
    ContDiff ℝ 2 (fun x:E => lowerEndpointSolution.u ‖x‖) ∧
    ContDiff ℝ 2 (fun x:E => lowerEndpointSolution.v ‖x‖) ∧
    (∀x:E,-Laplacian.laplacian (fun y:E => lowerEndpointSolution.u ‖y‖) x=
      Real.exp (lowerEndpointSolution.v ‖x‖)) ∧
    (∀x:E,-Laplacian.laplacian (fun y:E => lowerEndpointSolution.v ‖y‖) x=
      Real.exp (lowerEndpointSolution.u ‖x‖))
  local_C2_at_infinity : ∀R≥0,∀ε>0,∀ᶠκ:ℝ in atTop,∀x:E,‖x‖≤R →
    profilePairC2Distance (globalSolution (massRatioParameter globalSolution κ)) lowerEndpointSolution x<ε
  endpoint_masses :
    IntegrableOn (fun r:ℝ => r*Real.exp (lowerEndpointSolution.u r)) (Ioi 0) ∧
    (∫r in Ioi (0:ℝ),r*Real.exp (lowerEndpointSolution.u r))=2 ∧
    extendedRadialMass lowerEndpointSolution.v=⊤
  endpoint_rapid_tails : ∃γ c:ℝ,∀N:ℝ,0<N → ∃C>0,∀r≥1,
    |lowerEndpointSolution.v r+2*Real.log r-Real.log 4|≤C*r^(-N) ∧
    |lowerEndpointSolution.u r+2*(Real.log r)^2-γ*Real.log r-c|≤C*r^(-N)
  finite_tail_constants : ∃C>0,∀κ:ℝ,1≤κ →
    let coeff:=entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)
    |coeff.2.2-Real.log 4|≤C/κ ∧ |coeff.2.1-κ^2|≤C*κ
  exponential_radius_mass : ∀x:ℝ,0<x →
    Tendsto (fun κ:ℝ =>
      (∫r in Ioi (Real.exp (x/(2/κ))),r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r))/
      (∫r in Ioi (0:ℝ),r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r)))
      atTop (𝓝 (Real.exp (-x)))
  reciprocal_exchange : ∀κ:ℝ,0<κ →
    massRatioParameter globalSolution (1/κ)= -massRatioParameter globalSolution κ ∧
    ∀r≥0,let s:=massRatioParameter globalSolution κ
      (globalSolution (massRatioParameter globalSolution (1/κ))).u r=
        (globalSolution s).v (Real.exp (-s/2)*r)-s ∧
      (globalSolution (massRatioParameter globalSolution (1/κ))).v r=
        (globalSolution s).u (Real.exp (-s/2)*r)-s
  local_C2_at_zero : ∀R≥0,∀ε>0,∀ᶠκ:ℝ in 𝓝[>] 0,∀x:E,‖x‖≤R →
    profilePairC2Distance (globalSolution (massRatioParameter globalSolution κ)) upperEndpointSolution x<ε
  upper_endpoint_masses : extendedRadialMass upperEndpointSolution.v=2 ∧
    extendedRadialMass upperEndpointSolution.u=⊤
  endpoint_exchange : ∀r≥0,
    upperEndpointSolution.u r=
      lowerEndpointSolution.v (Real.exp (shootingEndpoint globalSolution/2)*r)+shootingEndpoint globalSolution ∧
    upperEndpointSolution.v r=
      lowerEndpointSolution.u (Real.exp (shootingEndpoint globalSolution/2)*r)+shootingEndpoint globalSolution
  upper_rapid_tails : ∃γ c:ℝ,∀N:ℝ,0<N → ∃C>0,∀r≥1,
    |upperEndpointSolution.u r+2*Real.log r-Real.log 4|≤C*r^(-N) ∧
    |upperEndpointSolution.v r+2*(Real.log r)^2-γ*Real.log r-c|≤C*r^(-N)

/-- Complete original endpoint profiles and mass-distribution proposition.
No target endpoint mass, tail expansion or local convergence is assumed. -/
theorem original_profile_endpoints : OriginalProfileEndpointConclusions := by
  refine {
    endpoint_positive := (finite_mass_parameters_interval globalSolution).1
    parameter_at_infinity := actual_mass_ratio_parameter_atTop globalSolution
    parameter_at_zero := actual_mass_ratio_parameter_atZero globalSolution
    initial_values := ⟨lowerEndpointSolution.initial_u,lowerEndpointSolution.initial_v,
      upperEndpointSolution.initial_u,upperEndpointSolution.initial_v⟩
    lower_planar_regularity := ⟨lowerEndpointSolution.toPlanarEntire.smooth_u,
      lowerEndpointSolution.toPlanarEntire.smooth_v,lowerEndpointSolution.toPlanarEntire.equation_u,
      lowerEndpointSolution.toPlanarEntire.equation_v⟩
    local_C2_at_infinity := fun _ hR _ hε => actual_endpoint_planar_C2_convergence hR hε
    endpoint_masses := ⟨actual_endpoint_first_mass.1,actual_endpoint_first_mass.2,
      (shooting_endpoint_masses globalSolution).2.2.1⟩
    endpoint_rapid_tails := ?_
    finite_tail_constants := actual_named_tail_constant_bounds
    exponential_radius_mass := fun _ hx => actual_exponential_tail_fraction hx
    reciprocal_exchange := fun _ hκ => ⟨MatchingExchange.actual_shape_reciprocal globalSolution hκ,
      fun _ hr => MatchingExchange.actual_entire_profile_reciprocal globalSolution hκ hr⟩
    local_C2_at_zero := fun _ hR _ hε => actual_upper_endpoint_planar_C2_convergence hR hε
    upper_endpoint_masses := ⟨(shooting_endpoint_masses globalSolution).1,
      (shooting_endpoint_masses globalSolution).2.1⟩
    endpoint_exchange := fun _ hr => actual_endpoint_component_exchange hr
    upper_rapid_tails := actual_upper_endpoint_rapid_tails
  }
  obtain ⟨γ,c,hu⟩ := actual_endpoint_u_rapid_tail
  refine ⟨γ,c,fun N hN => ?_⟩
  obtain ⟨Cu,hCu,huN⟩ := hu N hN
  obtain ⟨Cv,hCv,hvN⟩ := actual_endpoint_v_rapid_tail hN
  refine ⟨Cu+Cv,by positivity,fun r hr => ?_⟩
  have hp := Real.rpow_nonneg (zero_le_one.trans hr) (-N)
  exact ⟨(hvN r hr).trans (mul_le_mul_of_nonneg_right (by linarith) hp),
    (huN r hr).trans (mul_le_mul_of_nonneg_right (by linarith) hp)⟩

end RadialShooting.ProfileEndpoints
