import CoreGlobalCoreNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric

namespace RadialPower.LinearBarrier

/-- On a bounded domain, the actual closed continuous representatives supply
bounded images before their original separate supremum norms are used. -/
theorem pair_abs_le_sum_sup {Ω : Set Plane} (hb : Bornology.IsBounded Ω)
    {u v : Plane → ℝ} (hu : ContinuousOn u (closure Ω))
    (hv : ContinuousOn v (closure Ω)) {x : Plane} (hx : x ∈ Ω) :
    |u x| + |v x| ≤ Residual.starGauge Ω (fun _ => 1) u +
      Residual.starGauge Ω (fun _ => 1) v := by
  have hbu : BddAbove ((fun x => |u x| / (1 : ℝ)) '' Ω) := by
    simpa only [div_one] using (hb.isCompact_closure.bddAbove_image hu.abs).mono
      (image_mono subset_closure)
  have hbv : BddAbove ((fun x => |v x| / (1 : ℝ)) '' Ω) := by
    simpa only [div_one] using (hb.isCompact_closure.bddAbove_image hv.abs).mono
      (image_mono subset_closure)
  have hu' := le_csSup hbu (mem_image_of_mem (fun x => |u x| / (1 : ℝ)) hx)
  have hv' := le_csSup hbv (mem_image_of_mem (fun x => |v x| / (1 : ℝ)) hx)
  simpa only [Residual.starGauge, div_one] using add_le_add hu' hv'

end RadialPower.LinearBarrier
