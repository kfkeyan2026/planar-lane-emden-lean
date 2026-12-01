import DiskEndpointInnerFlux
import DiskEndpointInnerMassLower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

theorem central_log_radius (z : Exponents) :
    Real.log (1/centralScale z) =
      (Real.log (exponentQ z)+exponentP z*Real.log (centerN z)-Real.log (centerM z))/2 := by
  have hM := (centers_pos z).1
  have hN := (centers_pos z).2
  have hq : 0 < exponentQ z := zero_lt_one.trans z.2.2
  have hNp := Real.rpow_pos_of_pos hN (exponentP z)
  have he := congrArg Real.log (centralScale_sq z)
  rw [Real.log_pow,Real.log_div hM.ne' (mul_pos hq hNp).ne',
    Real.log_mul hq.ne' hNp.ne',Real.log_rpow hN] at he
  rw [Real.log_div one_ne_zero (centralScale_pos z).ne',Real.log_one,zero_sub]
  norm_num only [Nat.cast_ofNat] at he
  nlinarith only [he]

/-- The exact height identity contains the literal source logarithmic
moment; its error has not yet been replaced by an assumed bound. -/
theorem actual_exact_height_identity (z : Exponents) :
    2*centerN z/(exponentP z*physicalMassB z) =
      Real.log (exponentQ z)/exponentP z+Real.log (centerN z)-
        Real.log (centerM z)/exponentP z-2*centralK z/(exponentP z*centralJ z) := by
  have hp : 0 < exponentP z := zero_lt_one.trans z.2.1
  have hN := (centers_pos z).2
  have hτ := centralTau_pos z
  have hJ : 0 < centralJ z := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8) (actual_centralJ_lower z)
  have hflux := (actual_central_fluxes z).2
  have hpb : exponentP z*physicalMassB z = centralTau z*centralJ z*centerN z :=
    ((eq_div_iff hN.ne').mp hflux).symm
  have hlhs : 2*centerN z/(exponentP z*physicalMassB z) = 2/(centralTau z*centralJ z) := by
    rw [hpb]
    field_simp
  have he := actual_central_log_identity z
  rw [central_log_radius] at he
  rw [hlhs]
  field_simp
  nlinarith only [he]

end DiskEndpointInner
