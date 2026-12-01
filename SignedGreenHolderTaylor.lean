import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
open scoped Topology
namespace RadialPower.SignedGreen

/-- Actual first derivative Hölder continuity yields the genuine first-order
Taylor estimate on a convex set. No Taylor remainder is assumed. -/
theorem holder_first_order_taylor {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : Convex ℝ S) {f : E → F} {D : E → E →L[ℝ] F}
    (hD : ∀ z ∈ S, HasFDerivWithinAt f (D z) S z)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hhold : ∀ z ∈ S, ∀ w ∈ S, ‖D z-D w‖ ≤ H*‖z-w‖^α)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y-f x-D x (y-x)‖ ≤ H*‖y-x‖^α*‖y-x‖ := by
  let r : E → F := fun z => f z-f x-D x (z-x)
  have hseg : segment ℝ x y ⊆ S := hS.segment_subset hx hy
  have hr (z : E) (hz : z ∈ segment ℝ x y) :
      HasFDerivWithinAt r (D z-D x) (segment ℝ x y) z := by
    have ha := (D x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    have hh := ((hD z (hseg hz)).mono hseg).sub_const (f x)
    have hp := hh.sub ha.hasFDerivWithinAt
    simp only [ContinuousLinearMap.comp_id] at hp
    dsimp [r]
    convert hp using 1
    rfl
  have hb (z : E) (hz : z ∈ segment ℝ x y) : ‖D z-D x‖ ≤ H*‖y-x‖^α := by
    exact (hhold z (hseg hz) x hx).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
        (norm_sub_le_of_mem_segment hz) hα) hH)
  have hh := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hr hb (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [r,sub_self,ContinuousLinearMap.map_zero,sub_zero] using hh

end RadialPower.SignedGreen
