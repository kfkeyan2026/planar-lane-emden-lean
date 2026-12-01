import IndividualPeaksSharpInnerError
import ProjectionAmplitudeUniform

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.FineScales

/-- A true maximum above the central value transfers a normalized profile error
to the physical height; the profile is bounded above by its central value. -/
theorem peak_height_sandwich {A q s v v₀ f E : ℝ}
    (hA : 0 < A) (hq : 0 < q) (hf : f ≤ s)
    (hmax : q * (v₀ / A - 1) ≤ q * (v / A - 1))
    (hzero : |q * (v₀ / A - 1) - s| ≤ E)
    (herror : |q * (v / A - 1) - f| ≤ E) :
    |v - A * (1 + s / q)| ≤ (A / q) * E := by
  have hqA : 0 < q / A := div_pos hq hA
  have hid : q * (v / A - 1) - s = (q / A) * (v - A * (1 + s / q)) := by
    field_simp
    ring
  have hlow := (abs_le.mp hzero).1
  have hhi := (abs_le.mp herror).2
  have hn : |q * (v / A - 1) - s| ≤ E := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hid, abs_mul, abs_of_pos hqA] at hn
  have hh : |v - A * (1 + s / q)| ≤ E / (q / A) :=
    (le_div_iff₀ hqA).mpr (by simpa only [mul_comm] using hn)
  convert hh using 1
  field_simp

end RadialPower.FineScales
