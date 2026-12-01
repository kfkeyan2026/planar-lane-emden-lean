import DiskEndpointInnerHeightIdentity
import DiskEndpointInnerInputsBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

def heightError (z : Exponents) : ℝ :=
  2*centerN z/(exponentP z*physicalMassB z)-
    Real.log (exponentQ z)/exponentP z-Real.log (centerN z)

theorem heightError_exact (z : Exponents) :
    exponentP z*heightError z = -Real.log (centerM z)-2*centralK z/centralJ z := by
  unfold heightError
  rw [actual_exact_height_identity]
  have hp : 0 < exponentP z := zero_lt_one.trans z.2.1
  have hJ : 0 < centralJ z := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8) (actual_centralJ_lower z)
  field_simp
  ring

/-- The exact equation turns a bound on the actual logarithmic moment
into the stated first-order height error. The moment bound is kept
explicit here and supplied by the actual tail theorem in the consumer. -/
theorem height_error_of_moment_bound (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {B : ℝ} (hB : 0 ≤ B) (hK : ∀ᶠn in atTop,|centralK (z n)| ≤ B) :
    ∀ᶠn in atTop,|heightError (z n)| ≤ (1+(16/3)*B)/exponentP (z n) := by
  have hM := (actual_central_endpoint_inputs z hp hq hr).1
  have hlog : Tendsto (fun n => |Real.log (centerM (z n))|) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,Real.log_one,abs_zero] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hM).abs
  filter_upwards [hK,hlog.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with n hKn hMn
  have hpn : 0 < exponentP (z n) := zero_lt_one.trans (z n).2.1
  have hJn := actual_centralJ_lower (z n)
  have hJ0 : 0 < centralJ (z n) := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8) hJn
  have hquot : |2*centralK (z n)/centralJ (z n)| ≤ (16/3)*B := by
    rw [abs_div,abs_mul,abs_of_pos hJ0]
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ hJ0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hJn hB]
  have heq := congrArg abs (heightError_exact (z n))
  rw [abs_mul,abs_of_pos hpn] at heq
  have hab := abs_sub (-(Real.log (centerM (z n)))) (2*centralK (z n)/centralJ (z n))
  rw [abs_neg] at hab
  apply (le_div_iff₀ hpn).mpr
  nlinarith only [heq,hab,hquot,hMn]

end DiskEndpointInner
