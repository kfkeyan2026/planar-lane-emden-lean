import LargeRatioCorrectorNormalizedCoefficients
import LargeRatioCorrectorEndpointDerivative
import LargeRatioCorrectorTLimit

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector
open RadialPower RadialPower.Matching

/-- The genuine matching shape coefficient has the original endpoint
asymptotic, with the actual right-endpoint variation integral. -/
theorem actual_normalized_radialT_limit :
    Tendsto (fun κ => radialT κ/κ) atTop (𝓝 (-2/endpointDerivative)) := by
  apply matching_shape_limit_from_normalized_rows endpointDerivative_pos
    actual_radialB_large_ratio_limit actual_radialBP_endpoint_limit
    actual_normalized_radialLambda_limit actual_normalized_radialJv_limit
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  exact (actual_leading_constants_solve (zero_lt_one.trans_le hκ)).2

theorem actual_radialT_normalized_remainder_limit :
    Tendsto (fun κ => (radialT κ+2*κ/endpointDerivative)/κ)
      atTop (𝓝 0) := by
  have hh := actual_normalized_radialT_limit.add_const (2/endpointDerivative)
  have he : -2/endpointDerivative+2/endpointDerivative=0 := by ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  have hn : κ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hκ)
  field_simp

end RadialShooting.LargeRatioCorrector
