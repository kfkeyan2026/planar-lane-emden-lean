import LinearDiskDivergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RadialPower.ProjectedLinear

open DifferentialGeometry.Analysis

theorem disk_center_green_formula {u : ℂ → ℝ} (hc : HasCompactSupport u)
    (hu : ContDiff ℝ 2 u) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z => Real.log ‖z‖ * (-Laplacian.laplacian u z))
        (Metric.closedBall (0 : ℂ) R) ∧
    (2 * Real.pi) * u 0 =
      (∫ θ in -Real.pi..Real.pi, u (Complex.polarCoord.symm (R, θ))) +
      Real.log R * (∫ z in Metric.closedBall (0 : ℂ) R, -Laplacian.laplacian u z) -
      (∫ z in Metric.closedBall (0 : ℂ) R,
        Real.log ‖z‖ * (-Laplacian.laplacian u z)) := by
  have hi := integrable_log_norm_mul_laplacian hc hu
  have hset : {z : ℂ | ‖z‖ ≤ R} = Metric.closedBall (0 : ℂ) R := by
    ext z
    simp
  constructor
  · have hni : IntegrableOn
        (fun z => -(Real.log ‖z‖ * Laplacian.laplacian u z))
        (Metric.closedBall (0 : ℂ) R) := by
      change IntegrableOn (-(fun z => Real.log ‖z‖ * Laplacian.laplacian u z)) _
      exact hi.integrableOn.neg
    simpa only [mul_neg] using hni
  · have hlim := (tendsto_integral_annulus_zero (R := R) hi.integrableOn).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
    have hout :=
      (tendsto_const_nhds
        (x := ∫ θ in -Real.pi..Real.pi,
          greenRadialFlux (fun z : ℂ => Real.log ‖z‖) u R θ)).sub
        (tendsto_integral_greenRadialFlux_log_zero hu)
    have hgreen : Tendsto
        (fun r : ℝ => ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
          Real.log ‖z‖ * Laplacian.laplacian u z)
        (𝓝[>] 0)
        (𝓝 ((∫ θ in -Real.pi..Real.pi,
          greenRadialFlux (fun z : ℂ => Real.log ‖z‖) u R θ) -
          (-((2 * Real.pi) * u 0)))) := by
      apply hout.congr'
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hR).filter_mono inf_le_left] with r hr hrR
      exact (integral_log_laplacian_annulus hr hrR.le
        (fun _ _ => hu.contDiffAt)).symm
    have he := tendsto_nhds_unique hlim hgreen
    rw [hset] at he
    have hp : Continuous (fun θ : ℝ => Complex.polarCoord.symm (R, θ)) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    have heunit : Continuous (fun θ : ℝ => Complex.polarCoord.symm (1, θ)) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    have hd : Continuous (fun θ : ℝ =>
        fderiv ℝ u (Complex.polarCoord.symm (R, θ))
          (Complex.polarCoord.symm (1, θ))) :=
      ((hu.continuous_fderiv (by norm_num)).comp hp).clm_apply heunit
    have hfout :
        (∫ θ in -Real.pi..Real.pi,
          greenRadialFlux (fun z : ℂ => Real.log ‖z‖) u R θ) =
        Real.log R * (∫ z in Metric.closedBall (0 : ℂ) R,
          Laplacian.laplacian u z) -
        (∫ θ in -Real.pi..Real.pi, u (Complex.polarCoord.symm (R, θ))) := by
      simp_rw [greenRadialFlux_log u hR]
      rw [intervalIntegral.integral_sub
        (f := fun θ : ℝ =>
          R * Real.log R *
            fderiv ℝ u (Complex.polarCoord.symm (R, θ))
              (Complex.polarCoord.symm (1, θ)))
        (g := fun θ : ℝ => u (Complex.polarCoord.symm (R, θ)))
        ((continuous_const.mul hd).intervalIntegrable _ _)
        ((hu.continuous.comp hp).intervalIntegrable _ _)]
      rw [intervalIntegral.integral_const_mul,
        integral_laplacian_closedBall hu hR,
        intervalIntegral.integral_const_mul]
      ring
    rw [hfout] at he
    simp_rw [mul_neg]
    rw [integral_neg, integral_neg]
    linarith

end RadialPower.ProjectedLinear
