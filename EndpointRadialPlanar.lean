import RadialC2Extension
import EndpointRadialSmallMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace EndpointRadial

theorem Solution.source_quadratic_remainders {tau : ℝ} (sol : Solution tau) (htau : 0 ≤ tau) :
    (∀ r ≥ 0, |-Real.exp (sol.w r)-(-Real.exp (sol.w 0))| ≤ (tau/4)*r^2) ∧
    (∀ r ≥ 0, |-(tau*Real.exp (sol.z r))-(-(tau*Real.exp (sol.z 0)))| ≤ (tau/4)*r^2) := by
  constructor
  · intro r hr
    have hq := sol.quadratic_bounds htau r hr
    have hh := exp_difference_le hq.2.2.2 (show sol.w 0≤0 by rw [sol.initial_w])
    simp only [sol.initial_w,Real.exp_zero,sub_zero,one_mul,
      Real.exp_zero,abs_of_nonpos hq.2.2.2] at hh
    rw [neg_sub_neg,abs_sub_comm,sol.initial_w]
    simp only [Real.exp_zero]
    nlinarith [hq.2.2.1]
  · intro r hr
    have hq := sol.quadratic_bounds htau r hr
    have hh := exp_difference_le hq.2.1 (show sol.z 0≤0 by rw [sol.initial_z])
    simp only [sol.initial_z,Real.exp_zero,sub_zero,one_mul,
      Real.exp_zero,abs_of_nonpos hq.2.1] at hh
    rw [neg_sub_neg,abs_sub_comm,←mul_sub,abs_mul,abs_of_nonneg htau,sol.initial_z]
    simp only [Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hh htau
    nlinarith [mul_le_mul_of_nonneg_left hq.1 htau]

theorem Solution.planar_contDiff_two {tau : ℝ} (sol : Solution tau) (htau : 0 ≤ tau) :
    ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => sol.z ‖x‖) ∧
    ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => sol.w ‖x‖) :=
  ⟨sol.equation_z.radial_contDiff_two sol.initial_dz (sol.source_quadratic_remainders htau).1,
   sol.equation_w.radial_contDiff_two sol.initial_dw (sol.source_quadratic_remainders htau).2⟩

theorem Solution.planar_equations {tau : ℝ} (sol : Solution tau) (htau : 0 ≤ tau)
    (x : RadialLaplacian.Plane) :
    -Laplacian.laplacian (fun y : RadialLaplacian.Plane => sol.z ‖y‖) x=Real.exp (sol.w ‖x‖) ∧
    -Laplacian.laplacian (fun y : RadialLaplacian.Plane => sol.w ‖y‖) x=tau*Real.exp (sol.z ‖x‖) := by
  have hz := sol.equation_z.radial_laplacian sol.initial_dz (sol.source_quadratic_remainders htau).1 x
  have hw := sol.equation_w.radial_laplacian sol.initial_dw (sol.source_quadratic_remainders htau).2 x
  constructor <;> linarith

end EndpointRadial

#print axioms EndpointRadial.Solution.source_quadratic_remainders
#print axioms EndpointRadial.Solution.planar_contDiff_two
#print axioms EndpointRadial.Solution.planar_equations
