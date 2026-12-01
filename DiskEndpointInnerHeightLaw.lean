import DiskEndpointInnerActualTail
import DiskEndpointInnerHeightRemainder

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

/-- The original O(1/p) height identity on every actual endpoint path.
The moment bound and all compactness inputs are internally supplied. -/
theorem actual_height_error_bound (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop) :
    ∃C : ℝ,0 < C ∧ ∀ᶠn in atTop,|heightError (z n)| ≤ C/exponentP (z n) := by
  obtain ⟨B,hB,hbound⟩ := actual_centralK_eventually_bounded z hp hq hr
  exact ⟨1+(16/3)*B,by positivity,height_error_of_moment_bound z hp hq hr hB.le hbound⟩

theorem actual_height_error_tendsto (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop) :
    Tendsto (fun n => heightError (z n)) atTop (𝓝 0) := by
  obtain ⟨C,_hC,hbound⟩ := actual_height_error_bound z hp hq hr
  have hlim : Tendsto (fun n => C/exponentP (z n)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,mul_zero,div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hp).const_mul C
  apply Metric.tendsto_atTop.2
  intro ε hε
  have he : ∀ᶠn in atTop,dist (heightError (z n)) 0 < ε := by
    filter_upwards [hbound,hlim.eventually (gt_mem_nhds hε)] with n hn hen
    simpa only [Real.dist_eq,sub_zero] using hn.trans_lt hen
  exact eventually_atTop.1 he

end DiskEndpointInner
