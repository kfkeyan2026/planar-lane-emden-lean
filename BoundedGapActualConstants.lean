import BoundedGapScalarMatching
import BoundedGapScalarCorrectorMoments

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RadialPower.BoundedGap
open Matching RadialShooting

/-- The scalar matching constants of the actual entire profile. The
corrector moments are computed by its genuine Wronskian identity. -/
theorem actual_scalar_matching_constants :
    radialLambda 1=(3/2:ℝ)*Real.log 2+3/4 ∧ radialT 1=0 :=
  actual_scalar_matching_of_corrector_moments actual_scalar_corrector_moments

/-- Uniform bounded-gap substitution into the actual entire-profile data,
with the scalar matching constant now evaluated exactly. -/
theorem signed_gap_actual_radial_constants :
    ∃C:ℝ,0<C ∧ ∀p θ Θ:ℝ,0<p→0≤Θ→|θ|≤Θ→2*Θ≤p→
      let κ:=1+θ/p
      |massRatioParameter globalSolution κ|+
        |radialLambda κ-((3/2:ℝ)*Real.log 2+3/4)|≤C*Θ/p := by
  simpa only [actual_scalar_matching_constants.1] using signed_gap_actual_radial_data

end RadialPower.BoundedGap
