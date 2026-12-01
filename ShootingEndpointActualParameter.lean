import ShootingEndpointActualDerivative
import ShootingEndpointSecant

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.EndpointParameter
open LargeRatioCorrector RadialPower.Matching

theorem actual_parameter_small_ratio_secant :
    Tendsto (fun κ => (massRatioParameter globalSolution κ-
      shootingEndpoint globalSolution)/κ) (𝓝[>] 0) (𝓝 (-2/endpointDerivative)) :=
  right_endpoint_secant_of_derivative_limit (fun _ hκ => actual_inverse_parameter_derivative hκ)
    (actual_mass_ratio_parameter_atZero globalSolution) actual_inverse_parameter_derivative_limit

theorem actual_parameter_large_ratio_secant :
    Tendsto (fun κ => κ*(massRatioParameter globalSolution κ+
      shootingEndpoint globalSolution)) atTop (𝓝 (2/endpointDerivative)) := by
  have hi : Tendsto (fun κ : ℝ => 1/κ) atTop (𝓝[>] 0) := by
    simpa only [one_div] using tendsto_inv_atTop_nhdsGT_zero
  have hh := (actual_parameter_small_ratio_secant.comp hi).neg
  simp only [neg_div,neg_neg] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  have hk : 0<κ := zero_lt_one.trans_le hκ
  dsimp only [Function.comp_def]
  rw [RadialPower.MatchingExchange.actual_shape_reciprocal globalSolution hk]
  field_simp
  ring

theorem actual_parameter_small_ratio_remainder :
    Tendsto (fun κ => (massRatioParameter globalSolution κ-
      shootingEndpoint globalSolution+2*κ/endpointDerivative)/κ)
      (𝓝[>] 0) (𝓝 0) := by
  have hh := actual_parameter_small_ratio_secant.add_const (2/endpointDerivative)
  have he : -2/endpointDerivative+2/endpointDerivative=0 := by ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hk : κ≠0 := ne_of_gt hκ
  field_simp

theorem actual_parameter_large_ratio_remainder :
    Tendsto (fun κ => κ*(massRatioParameter globalSolution κ+
      shootingEndpoint globalSolution-2/(endpointDerivative*κ))) atTop (𝓝 0) := by
  have hh := actual_parameter_large_ratio_secant.sub_const (2/endpointDerivative)
  simp only [sub_self] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  have hk : κ≠0 := ne_of_gt (zero_lt_one.trans_le hκ)
  field_simp

end RadialShooting.EndpointParameter
