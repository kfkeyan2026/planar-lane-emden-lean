import LargeRatioCorrectorEndpointDerivative
import RadialMassRatioDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.EndpointParameter
open LargeRatioCorrector RadialPower.Matching

theorem actual_inverse_parameter_derivative {κ : ℝ} (hκ : 0 < κ) :
    HasDerivAt (massRatioParameter globalSolution) (2/radialAP κ) κ := by
  let s := massRatioParameter globalSolution κ
  have hs := (massRatioParameter_spec globalSolution hκ).1
  have hd := massRatioParameter_hasDerivAt globalSolution hκ
  have hA := (shooting_masses_hasDerivAt globalSolution hs).1.differentiableAt.hasDerivAt
  have hcomp := hA.comp κ hd
  have he : (fun t => shootingMassA globalSolution (massRatioParameter globalSolution t))
      =ᶠ[𝓝 κ] (fun t => 2*(1+t)) := by
    filter_upwards [Ioi_mem_nhds hκ] with t ht
    exact (massRatioParameter_masses globalSolution ht).1
  have hlin : HasDerivAt (fun t : ℝ => 2*(1+t)) 2 κ := by
    convert! ((hasDerivAt_id κ).const_add 1).const_mul 2 using 1
    norm_num
  have hh := hcomp.unique (hlin.congr_of_eventuallyEq he)
  change radialAP κ * (deriv (shootingMassRatio globalSolution) s)⁻¹=2 at hh
  have hne : radialAP κ ≠ 0 :=
    (radial_coefficients_signs hκ).2.2.1.ne
  have hv : (deriv (shootingMassRatio globalSolution) s)⁻¹=2/radialAP κ := by
    apply (eq_div_iff hne).mpr
    nlinarith
  rwa [hv] at hd

theorem actual_inverse_parameter_derivative_limit :
    Tendsto (fun κ => 2/radialAP κ) (𝓝[>] 0) (𝓝 (-2/endpointDerivative)) := by
  have hneg := actual_right_mass_derivative_limit.2.2
  have ha : Tendsto radialAP (𝓝[>] 0) (𝓝 (-endpointDerivative)) := by
    simpa only [neg_neg,endpointDerivative] using hneg.neg
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2:ℝ))
    (𝓝[>] 0) (𝓝 2)).div ha (neg_ne_zero.mpr endpointDerivative_pos.ne')
  simpa only [Pi.div_def,div_neg,neg_div] using hh

/-- The original endpoint derivative statement in the shape variable s,
not only along the already parametrized mass-ratio branch. -/
theorem actual_massA_derivative_at_right_endpoint :
    Tendsto (deriv (shootingMassA globalSolution))
      (𝓝[<] (shootingEndpoint globalSolution)) (𝓝 (-endpointDerivative)) := by
  let S := shootingEndpoint globalSolution
  have hS : 0 < S := (finite_mass_parameters_interval globalSolution).1
  have hj : ∀ᶠs : ℝ in 𝓝[<] S,s∈finiteMassParameters globalSolution := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hS)] with s hs hs0
    change 0<s at hs0
    rw [(finite_mass_parameters_interval globalSolution).2]
    exact ⟨by change -S<s;linarith,hs⟩
  have ht : Tendsto (shootingMassRatio globalSolution) (𝓝[<] S) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨shooting_ratio_right_limit globalSolution,?_⟩
    filter_upwards [hj] with s hs
    exact shooting_ratio_pos globalSolution hs
  have ha : Tendsto radialAP (𝓝[>] 0) (𝓝 (-endpointDerivative)) := by
    simpa only [neg_neg,endpointDerivative] using actual_right_mass_derivative_limit.2.2.neg
  apply (ha.comp ht).congr'
  filter_upwards [hj] with s hs
  have he := massRatioParameter_unique globalSolution (shooting_ratio_pos globalSolution hs) hs rfl
  dsimp only [radialAP,Function.comp_def]
  rw [←he]

theorem actual_radialAP_normalized_endpoint_limit :
    Tendsto (fun κ => radialAP κ/κ^2) atTop (𝓝 (-endpointDerivative)) := by
  apply actual_radialBP_endpoint_limit.neg.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  have hk : 0<κ := zero_lt_one.trans_le hκ
  have hh := actual_prescribed_mass_derivative_relation hk
  apply (eq_div_iff (pow_ne_zero 2 hk.ne')).2
  nlinarith

end RadialShooting.EndpointParameter
