import DiskPowerTail
import RadialFlux
import Mathlib.MeasureTheory.Constructions.HaarToSphere

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE

/-- The exact two-dimensional polar formula for a real radial integrand. -/
theorem disk_integral_norm_Ioo (f : ℝ → ℝ) (r : ℝ) :
    (∫ x in Metric.ball (0:Plane) r, f ‖x‖) =
      2*Real.pi*(∫ t in Ioo 0 r, t*f t) := by
  have hid : (Metric.ball (0:Plane) r).indicator (fun x => f ‖x‖) =
      fun x => (Iio r).indicator f ‖x‖ := by
    ext x
    simp only [Set.indicator,Metric.mem_ball,dist_zero_right,mem_Iio]
  rw [←integral_indicator Metric.isOpen_ball.measurableSet,hid]
  rw [integral_fun_norm_addHaar (volume : Measure Plane)]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hdim,disk_ball_area (by norm_num : (0:ℝ)≤1)]
  norm_num only [Nat.reduceSub,pow_one,one_pow,mul_one,nsmul_eq_mul,smul_eq_mul]
  rw [←mul_assoc]
  congr 1
  have hfun : (fun t : ℝ => t*(Iio r).indicator f t) = (Iio r).indicator (fun t => t*f t) := by
    ext t
    by_cases ht : t < r <;> simp [Set.indicator,ht]
  rw [hfun,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  rw [show Iio r ∩ Ioi (0:ℝ) = Ioo 0 r from by ext t; simp [and_comm]]

theorem disk_integral_norm (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in Metric.ball (0:Plane) r, f ‖x‖) = 2*Real.pi*(∫ t in 0..r, t*f t) := by
  rw [disk_integral_norm_Ioo,intervalIntegral.integral_of_le hr]
  congr 1
  exact integral_Ioc_eq_integral_Ioo.symm

theorem disk_integral_radial {w : Plane → ℝ} (hrad : RadialOnDisk w)
    {e : Plane} (he : ‖e‖=1) (F : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ x in Metric.ball (0:Plane) r, F (w x)) =
      2*Real.pi*radialMass (fun t => F (rayProfile w e t)) r := by
  calc
    _ = ∫ x in Metric.ball (0:Plane) r, F (rayProfile w e ‖x‖) := by
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro x hx
      change F (w x) = F (rayProfile w e ‖x‖)
      rw [radial_eq_rayProfile hrad he (Metric.ball_subset_ball hr1 hx)]
    _ = _ := disk_integral_norm (fun t => F (rayProfile w e t)) hr

end PlanarPDE

#print axioms PlanarPDE.disk_integral_norm
#print axioms PlanarPDE.disk_integral_radial
