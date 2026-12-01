import LinearPhysicalDiskChart
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Boundary circles have zero planar Lebesgue measure, so the true open-core
estimates and the closed-ball Green identity use the same measure. -/
theorem physical_ball_restrict_eq (ξ : Plane) (R : ℝ) :
    volume.restrict (closedBall ξ R)=volume.restrict (ball ξ R) := by
  apply Measure.restrict_congr_set
  apply ae_eq_set.mpr
  constructor
  · rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume ξ R
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall]
    exact measure_empty

end RadialPower.ProjectedLinear
