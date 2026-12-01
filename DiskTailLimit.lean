import DiskPowerTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE

theorem disk_normalized_power_tail_tendsto_u {p q a : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 ≤ p n) (ha : ∀ n, 0 < a n) (haTop : Tendsto a atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (∫ x in Metric.ball (0:Plane) 1 \ Metric.ball 0 ε, ((s n).u x)^(a n)) /
      (∫ x in Metric.ball (0:Plane) 1, ((s n).u x)^(a n))) atTop (𝓝 0) := by
  by_cases hε1 : ε < 1
  · have hr := diskTailRatio_range hε hε1
    have hpow : Tendsto (fun n => (diskTailRatio ε)^(a n)) atTop (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one (diskTailRatio ε) (by linarith) hr.2).comp haTop
    have hbound : Tendsto (fun n => 4/ε^2*(diskTailRatio ε)^(a n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpow.const_mul (4/ε^2)
    apply squeeze_zero (fun n => ?_) (fun n => ((s n).disk_power_tail_u (hp n) (ha n) hε hε1 (hru n) (hrv n)).2) hbound
    apply div_nonneg _ ((s n).disk_power_tail_u (hp n) (ha n) hε hε1 (hru n) (hrv n)).1.le
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)] with x hx
    exact Real.rpow_nonneg ((s n).positive_u x hx.1).le _
  · have hempty : Metric.ball (0:Plane) 1 \ Metric.ball 0 ε = ∅ :=
      sdiff_eq_empty.mpr (Metric.ball_subset_ball (le_of_not_gt hε1))
    simpa only [hempty,setIntegral_empty,zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

theorem disk_normalized_power_tail_tendsto_v {p q a : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hq : ∀ n, 0 ≤ q n) (ha : ∀ n, 0 < a n) (haTop : Tendsto a atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (∫ x in Metric.ball (0:Plane) 1 \ Metric.ball 0 ε, ((s n).v x)^(a n)) /
      (∫ x in Metric.ball (0:Plane) 1, ((s n).v x)^(a n))) atTop (𝓝 0) :=
  disk_normalized_power_tail_tendsto_u (fun n => (s n).exchange) hq ha haTop hrv hru hε

end PlanarPDE

#print axioms PlanarPDE.disk_normalized_power_tail_tendsto_u
#print axioms PlanarPDE.disk_normalized_power_tail_tendsto_v
