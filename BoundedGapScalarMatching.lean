import BoundedGapSymmetricTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set RadialShooting
open scoped Topology ContDiff
namespace RadialPower.BoundedGap
open Matching

/-- Exact scalar matching constants from the genuine scalar corrector
integrals. This algebraic interface preserves its explicit integral input;
the separate Wronskian computation supplies that input. -/
theorem actual_scalar_matching_of_corrector_moments
    (hM:(correctorMomentFamily globalSolution 1 0).1=((-12:ℝ),-12)) :
    radialLambda 1=(3/2:ℝ)*Real.log 2+3/4 ∧ radialT 1=0 := by
  have hA:=actual_radial_masses_at_one.1
  have hB:=actual_radial_masses_at_one.2
  have hJu:radialJu 1=2*Real.log 8+3:=by
    simp only [radialJu,actual_shape_at_one,actual_symmetric_entire_coefficients,hM,hB]
    norm_num
  have hJv:radialJv 1=2*Real.log 8+3:=by
    simp only [radialJv,actual_shape_at_one,actual_symmetric_entire_coefficients,hM,hB]
    norm_num
  have hs:=actual_leading_constants_solve (by norm_num : (0:ℝ)<1)
  rw [hA,hB,hJu,hJv] at hs
  have hsign:=radial_coefficients_signs (by norm_num : (0:ℝ)<1)
  have hc:radialAP 1/4-radialBP 1/4≠0:=by
    have hn:radialAP 1/4-radialBP 1/4<0:=by linarith [hsign.2.2.1,hsign.2.2.2.1]
    exact hn.ne
  have hzero:(radialAP 1/4-radialBP 1/4)*radialT 1=0:=by nlinarith [hs.1,hs.2]
  have hT:radialT 1=0:=(mul_eq_zero.mp hzero).resolve_left hc
  have hlog:Real.log (8:ℝ)=3*Real.log 2:=by
    have he:(8:ℝ)=2^3:=by norm_num
    rw [he,Real.log_pow]
    norm_num
  refine ⟨?_,hT⟩
  rw [hT,mul_zero,add_zero,hlog] at hs
  linarith [hs.1]

end RadialPower.BoundedGap
