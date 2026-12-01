import RadialParameterLogBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialShooting

/-- A nonintegrable continuous nonnegative source has actual radial flux
above every finite level at some positive radius. -/
theorem radial_mass_unbounded {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hf : ∀ r ≥ 0, 0 ≤ f r)
    (hi : ¬IntegrableOn (fun r => r*f r) (Ioi 0)) (M : ℝ) :
    ∃ R > 0, M < radialMass f R := by
  by_contra hh
  push Not at hh
  have hfc : ContinuousOn (fun r => r*f r) (Ici 0) := continuousOn_id.mul hc
  apply hi
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded M 0 (b:=fun r : ℝ => r)
    (l:=atTop) (fun r => ?_) tendsto_id
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have he : (∫ t in 0..r, ‖t*f t‖) = radialMass f r := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hr.le] at ht
      change ‖t*f t‖ = t*f t
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 (hf t ht.1))]
    rw [he]
    exact hh r hr
  · exact (hfc.mono (fun t ht => ht.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self

end RadialShooting

#print axioms RadialShooting.radial_mass_unbounded
