import LargeRatioCorrectorRightDerivative
import LargeRatioCorrectorLeftDerivative
import MatchingExchangeShape
import LargeRatioCorrectorMatchingIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector
open RadialPower RadialPower.Matching

/-- The original right-endpoint integral, with the actual parameter
variation and its actual positive source. -/
def endpointDerivative : ℝ :=
  ∫r in Ioi (0:ℝ),r*Real.exp ((globalSolution (shootingEndpoint globalSolution)).v r)*
    (actualLinearizedSolution globalSolution (shootingEndpoint globalSolution)).Q r

theorem actual_mass_derivative_reciprocal {κ : ℝ} (hκ : 0 < κ) :
    radialBP κ = -radialAP (1/κ) := by
  let s := massRatioParameter globalSolution κ
  have hs := (massRatioParameter_spec globalSolution hκ).1
  have hn := (finite_mass_parameters_symmetric globalSolution s).mpr hs
  have hA := (shooting_masses_hasDerivAt globalSolution hn).1.differentiableAt.hasDerivAt
  have hB := (shooting_masses_hasDerivAt globalSolution hs).2.1.differentiableAt.hasDerivAt
  have he : (fun t => shootingMassA globalSolution (-t))=shootingMassB globalSolution := by
    funext t
    exact (solution_family_total_mass_swap globalSolution t).1
  have hd := hA.comp s (hasDerivAt_id s).neg
  change HasDerivAt (fun t => shootingMassA globalSolution (-t))
    (deriv (shootingMassA globalSolution) (-s)*(-1)) s at hd
  rw [he] at hd
  have hh := hd.unique hB
  dsimp only [radialAP,radialBP]
  rw [MatchingExchange.actual_shape_reciprocal globalSolution hκ]
  change deriv (shootingMassB globalSolution) s = -deriv (shootingMassA globalSolution) (-s)
  linarith

theorem endpointDerivative_pos : 0 < endpointDerivative :=
  actual_right_mass_derivative_limit.2.1

theorem actual_radialBP_endpoint_limit :
    Tendsto radialBP atTop (𝓝 endpointDerivative) := by
  have hh := actual_right_mass_derivative_limit.2.2
  have hi : Tendsto (fun κ : ℝ => 1/κ) atTop (𝓝[>] 0) := by
    simpa only [one_div] using tendsto_inv_atTop_nhdsGT_zero
  apply (hh.comp hi).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with κ hκ
  exact (actual_mass_derivative_reciprocal (zero_lt_one.trans_le hκ)).symm

theorem actual_left_endpoint_integral_eq :
    (∫r in Ioi (0:ℝ),r*Real.exp ((globalSolution (-shootingEndpoint globalSolution)).u r)*
      (actualLinearizedSolution globalSolution (-shootingEndpoint globalSolution)).P r) =
      endpointDerivative :=
  tendsto_nhds_unique actual_left_mass_derivative_limit.2.2 actual_radialBP_endpoint_limit

end RadialShooting.LargeRatioCorrector
