import RadialCompactSourceTail
import RadialVolterraFarField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace RadialShooting

theorem RegularEquation.tail_value_integral_identity {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw (fun r => -f r))
    (hc : ContinuousOn f (Ici 0))
    (hi : IntegrableOn (fun t => t * f t) (Ioi 0))
    (hj : IntegrableOn (fun t => t * Real.log t * f t) (Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    w r + (∫ t in Ioi 0, t * f t) * Real.log r -
        (w 0 + ∫ t in Ioi 0, t * Real.log t * f t) =
      -(∫ t in Ioi r, t * Real.log (t / r) * f t) := by
  have hFt := hi.mono_set (Ioi_subset_Ioi hr.le)
  have hJt := hj.mono_set (Ioi_subset_Ioi hr.le)
  have hFst :
      IntegrableOn (fun t => Real.log r * (t * f t)) (Ioi r) :=
    hFt.const_mul (Real.log r)
  have htail :
      IntegrableOn (fun t => t * Real.log (t / r) * f t) (Ioi r) := by
    apply (hJt.sub hFst).congr_fun _ measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := hr.trans ht
    simp only [Pi.sub_apply]
    rw [Real.log_div ht0.ne' hr.ne']
    ring
  have he :
      (∫ t in Ioi r, t * Real.log (t / r) * f t) =
        (∫ t in Ioi r, t * Real.log t * f t) -
          Real.log r * (∫ t in Ioi r, t * f t) := by
    calc
      (∫ t in Ioi r, t * Real.log (t / r) * f t) =
          ∫ t in Ioi r,
            t * Real.log t * f t - Real.log r * (t * f t) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := hr.trans ht
        rw [Real.log_div ht0.ne' hr.ne']
        ring
      _ = (∫ t in Ioi r, t * Real.log t * f t) -
          ∫ t in Ioi r, Real.log r * (t * f t) :=
        integral_sub hJt hFst
      _ = (∫ t in Ioi r, t * Real.log t * f t) -
          Real.log r * (∫ t in Ioi r, t * f t) := by
        rw [integral_const_mul]
  have hFeq :
      (∫ t in Ioi 0, t * f t) =
        (∫ t in 0..r, t * f t) + ∫ t in Ioi r, t * f t :=
    (intervalIntegral.integral_interval_add_Ioi hi hFt).symm
  have hJeq :
      (∫ t in Ioi 0, t * Real.log t * f t) =
        (∫ t in 0..r, t * Real.log t * f t) +
          ∫ t in Ioi r, t * Real.log t * f t :=
    (intervalIntegral.integral_interval_add_Ioi hj hJt).symm
  have hv := h.volterra hr
  rw [← potential_volterra (f := fun t => -f t) hc.neg hr,
    radialPotential] at hv
  simp only [mul_neg, intervalIntegral.integral_neg] at hv
  rw [hFeq, hJeq, he]
  nlinarith [hv]

theorem RegularEquation.tail_derivative_integral_identity {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw (fun r => -f r))
    (hi : IntegrableOn (fun t => t * f t) (Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    r * deriv w r + (∫ t in Ioi 0, t * f t) =
      ∫ t in Ioi r, t * f t := by
  have hFt := hi.mono_set (Ioi_subset_Ioi hr.le)
  have hFeq :
      (∫ t in Ioi 0, t * f t) =
        (∫ t in 0..r, t * f t) + ∫ t in Ioi r, t * f t :=
    (intervalIntegral.integral_interval_add_Ioi hi hFt).symm
  have hf := h.flux hr.le
  change r * dw r = ∫ t in 0..r, t * (-f t) at hf
  simp only [mul_neg, intervalIntegral.integral_neg] at hf
  have hs := h.slope_eq_deriv hr.le
  rw [hFeq]
  nlinarith [hf, hs]

end RadialShooting

#print axioms RadialShooting.RegularEquation.tail_value_integral_identity
#print axioms RadialShooting.RegularEquation.tail_derivative_integral_identity
