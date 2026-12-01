import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RadialShooting.LargeRatioCorrector

theorem negative_volterra_logarithmic_upper
    {w f : ℝ → ℝ}
    (hfi : IntegrableOn (fun t => t * f t) (Ioi 0))
    (hji : IntegrableOn (fun t => t * Real.log t * f t) (Ioi 0))
    (hfn : ∀ t > 0, 0 ≤ f t)
    (hvolterra :
      ∀ r > 0,
        w r = w 0 - (∫ t in 0..r, t * Real.log (r / t) * f t))
    {r : ℝ} (hr : 0 < r) :
    w r + (∫ t in Ioi (0 : ℝ), t * f t) * Real.log r ≤
      w 0 + (∫ t in Ioi (0 : ℝ), t * Real.log t * f t) := by
  have hFi : IntervalIntegrable (fun t => t * f t) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact hfi.mono_set (fun t ht => ht.1)
  have hJi :
      IntervalIntegrable (fun t => t * Real.log t * f t) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact hji.mono_set (fun t ht => ht.1)
  have hFt := hfi.mono_set (Ioi_subset_Ioi hr.le)
  have hJt := hji.mono_set (Ioi_subset_Ioi hr.le)
  have hFeq :
      (∫ t in Ioi 0, t * f t) =
        (∫ t in 0..r, t * f t) + (∫ t in Ioi r, t * f t) :=
    (intervalIntegral.integral_interval_add_Ioi hfi hFt).symm
  have hJeq :
      (∫ t in Ioi 0, t * Real.log t * f t) =
        (∫ t in 0..r, t * Real.log t * f t) +
          (∫ t in Ioi r, t * Real.log t * f t) :=
    (intervalIntegral.integral_interval_add_Ioi hji hJt).symm
  have hkernel :
      (∫ t in 0..r, t * Real.log (r / t) * f t) =
        Real.log r * (∫ t in 0..r, t * f t) -
          (∫ t in 0..r, t * Real.log t * f t) := by
    calc
      _ = (∫ t in 0..r,
          (Real.log r * (t * f t) - t * Real.log t * f t)) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hr.le
        intro t ht
        dsimp only
        rw [Real.log_div hr.ne' ht.1.ne']
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (hFi.const_mul _) hJi,
          intervalIntegral.integral_const_mul]
  have htail :
      Real.log r * (∫ t in Ioi r, t * f t) ≤
        (∫ t in Ioi r, t * Real.log t * f t) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hFt.const_mul _) hJt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans hr ht
    calc
      Real.log r * (t * f t) ≤ Real.log t * (t * f t) :=
        mul_le_mul_of_nonneg_right
          (Real.log_le_log hr ht.le)
          (mul_nonneg htpos.le (hfn t htpos))
      _ = t * Real.log t * f t := by
        ring
  rw [hvolterra r hr, hkernel, hFeq, hJeq]
  nlinarith [htail]

end RadialShooting.LargeRatioCorrector
