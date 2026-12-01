import ReducedLogPoleGradient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem circleStressFlux_logPole_eq {ξ : E} {R₀ R cu cv : ℝ}
    (hR : 0<R) (hRR₀ : R<R₀) {hu hv : E→ℝ}
    (hhu : ContDiffOn ℝ 1 hu (Metric.ball ξ R₀))
    (hhv : ContDiffOn ℝ 1 hv (Metric.ball ξ R₀)) :
    circleStressFlux ξ R (DeGiorgi.smoothGradField (logPolePotential ξ cu hu))
      (DeGiorgi.smoothGradField (logPolePotential ξ cv hv)) =
      circlePoleFlux R cu cv (fun θ=>DeGiorgi.smoothGradField hu (ξ+R • circleNormal θ))
        (fun θ=>DeGiorgi.smoothGradField hv (ξ+R • circleNormal θ)) := by
  have hx (θ : ℝ) : ξ+R • circleNormal θ∈Metric.ball ξ R₀ := by
    rw [Metric.mem_ball,circlePoint_dist ξ hR.le]
    exact hRR₀
  have hdu (θ : ℝ) : DifferentiableAt ℝ hu (ξ+R • circleNormal θ) :=
    ((hhu _ (hx θ)).contDiffAt (Metric.isOpen_ball.mem_nhds (hx θ))).differentiableAt (by norm_num)
  have hdv (θ : ℝ) : DifferentiableAt ℝ hv (ξ+R • circleNormal θ) :=
    ((hhv _ (hx θ)).contDiffAt (Metric.isOpen_ball.mem_nhds (hx θ))).differentiableAt (by norm_num)
  unfold circleStressFlux circlePoleFlux
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [smoothGrad_logPolePotential_circle (c:=cu) hR (hdu θ),
    smoothGrad_logPolePotential_circle (c:=cv) hR (hdv θ)]

/-- The literal manuscript pole-stress formula for two scalar logarithmic
potentials, derived from their actual classical gradients and local C1
regular parts. The two singular coefficients are independent. -/
theorem actual_log_pole_stress_tendsto {ξ : E} {R₀ cu cv : ℝ} (hR₀ : 0<R₀)
    {hu hv : E→ℝ} (hhu : ContDiffOn ℝ 1 hu (Metric.ball ξ R₀))
    (hhv : ContDiffOn ℝ 1 hv (Metric.ball ξ R₀)) :
    Tendsto (fun R=>circleStressFlux ξ R
      (DeGiorgi.smoothGradField (logPolePotential ξ cu hu))
      (DeGiorgi.smoothGradField (logPolePotential ξ cv hv)))
      (𝓝[>] (0:ℝ))
      (𝓝 ((-cu) • DeGiorgi.smoothGradField hv ξ+(-cv) • DeGiorgi.smoothGradField hu ξ)) := by
  have ht := circlePoleFlux_tendsto (cu:=cu) (cv:=cv) hR₀
    (smoothGradField_continuousOn Metric.isOpen_ball hhu)
    (smoothGradField_continuousOn Metric.isOpen_ball hhv)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀)] with R hR hRR₀
  exact (circleStressFlux_logPole_eq hR hRR₀ hhu hhv).symm

end RadialPower.ReducedEquations
