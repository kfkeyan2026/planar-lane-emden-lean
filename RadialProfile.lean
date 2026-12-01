import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace PlanarRadial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction to a full straight line, so the profile extends smoothly
through radius zero whenever the original function is smooth there. -/
def rayProfile (w : E → ℝ) (e : E) : ℝ → ℝ := fun r => w (r • e)

lemma norm_ray {e : E} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • e‖ = r := by
  simp [norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hr]

lemma rayProfile_continuousOn {w : E → ℝ} {e : E} (he : ‖e‖ = 1)
    (hc : ContinuousOn w (Metric.closedBall 0 1)) :
    ContinuousOn (rayProfile w e) (Icc 0 1) := by
  apply hc.comp (by fun_prop : ContinuousOn (fun r : ℝ => r • e) (Icc 0 1))
  intro r hr
  simpa [Metric.mem_closedBall, dist_zero_right, norm_ray he hr.1] using hr.2

lemma rayProfile_contDiffAt {w : E → ℝ} {e : E} (he : ‖e‖ = 1)
    (hC2 : ∀ x ∈ Metric.ball (0 : E) 1, ContDiffAt ℝ 2 w x)
    {r : ℝ} (hr : r ∈ Ico 0 1) :
    ContDiffAt ℝ 2 (rayProfile w e) r := by
  have hx : r • e ∈ Metric.ball (0 : E) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, norm_ray he hr.1] using hr.2
  exact (hC2 (r • e) hx).comp r (by fun_prop)

lemma rayProfile_boundary {w : E → ℝ} {e : E} (he : ‖e‖ = 1)
    (hb : ∀ x ∈ Metric.sphere (0 : E) 1, w x = 0) :
    rayProfile w e 1 = 0 := by
  apply hb
  simp [he]

lemma rayProfile_positive {w : E → ℝ} {e : E} (he : ‖e‖ = 1)
    (hp : ∀ x ∈ Metric.ball (0 : E) 1, 0 < w x)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    0 < rayProfile w e r := by
  apply hp
  simpa [Metric.mem_ball, dist_zero_right, norm_ray he hr.1.le] using hr.2

end PlanarRadial

#print axioms PlanarRadial.rayProfile_continuousOn
#print axioms PlanarRadial.rayProfile_contDiffAt
#print axioms PlanarRadial.rayProfile_boundary
#print axioms PlanarRadial.rayProfile_positive

