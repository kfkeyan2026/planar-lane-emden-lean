import ReducedHarmonicStressFlux
import PlaneLogBarrier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem logPolePotential_contDiffAt {ξ x : E} {c : ℝ} {h : E → ℝ}
    (hx : x≠ξ) (hh : ContDiffAt ℝ 2 h x) :
    ContDiffAt ℝ 2 (logPolePotential ξ c h) x :=
  (contDiffAt_const.mul (PlaneLiouville.log_norm_C2 hx)).add hh

theorem laplacian_logPolePotential {ξ x : E} {c : ℝ} {h : E → ℝ}
    (hx : x≠ξ) (hh : ContDiffAt ℝ 2 h x) :
    Laplacian.laplacian (logPolePotential ξ c h) x=Laplacian.laplacian h x := by
  have hlog := PlaneLiouville.log_norm_C2 hx
  have hd := ((contDiffAt_const (c := -c/(2*Real.pi))).mul hlog).laplacian_add hh
  change Laplacian.laplacian (logPolePotential ξ c h) x=
    Laplacian.laplacian (fun y => (-c/(2*Real.pi))*Real.log ‖y-ξ‖) x+
      Laplacian.laplacian h x at hd
  have hs : Laplacian.laplacian (fun y => (-c/(2*Real.pi))*Real.log ‖y-ξ‖) x=
      (-c/(2*Real.pi))*Laplacian.laplacian (fun y => Real.log ‖y-ξ‖) x :=
    laplacian_smul (-c/(2*Real.pi)) hlog
  rw [hd,hs,PlaneLiouville.laplacian_log_norm hx]
  simp only [mul_zero,zero_add]

/-- The genuine stress flux of logarithmic poles with harmonic regular
parts on a fixed circle. Annulus divergence supplies radius independence,
and the actual shrinking-circle limit determines the exact value. -/
theorem actual_log_pole_stress_fixed_radius {ξ : E} {R₀ R cu cv : ℝ}
    (hR : 0 < R) (hRR₀ : R < R₀) {hu hv : E → ℝ}
    (hhu : ContDiffOn ℝ 2 hu (ball ξ R₀))
    (hhv : ContDiffOn ℝ 2 hv (ball ξ R₀))
    (hlu : ∀ x∈ball ξ R₀,Laplacian.laplacian hu x=0)
    (hlv : ∀ x∈ball ξ R₀,Laplacian.laplacian hv x=0) :
    circleStressFlux ξ R (DeGiorgi.smoothGradField (logPolePotential ξ cu hu))
      (DeGiorgi.smoothGradField (logPolePotential ξ cv hv))=
      (-cu) • DeGiorgi.smoothGradField hv ξ+(-cv) • DeGiorgi.smoothGradField hu ξ := by
  have ht := actual_log_pole_stress_tendsto (cu := cu) (cv := cv) (hR.trans hRR₀)
    (hhu.of_le (by norm_num)) (hhv.of_le (by norm_num))
  have he : (fun r => circleStressFlux ξ r
      (DeGiorgi.smoothGradField (logPolePotential ξ cu hu))
      (DeGiorgi.smoothGradField (logPolePotential ξ cv hv))) =ᶠ[𝓝[>] (0:ℝ)]
        (fun _ => circleStressFlux ξ R
          (DeGiorgi.smoothGradField (logPolePotential ξ cu hu))
          (DeGiorgi.smoothGradField (logPolePotential ξ cv hv))) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr hrR
    change 0 < r at hr
    change r < R at hrR
    have hmem (x : E) (hx : ‖x-ξ‖∈Icc r R) : x∈ball ξ R₀ := by
      exact mem_ball.mpr (by simpa only [dist_eq_norm] using hx.2.trans_lt hRR₀)
    have hne (x : E) (hx : ‖x-ξ‖∈Icc r R) : x≠ξ := by
      intro heq
      subst x
      simp only [sub_self,norm_zero] at hx
      linarith [hx.1]
    have hu2 (x : E) (hx : ‖x-ξ‖∈Icc r R) : ContDiffAt ℝ 2 hu x :=
      (hhu x (hmem x hx)).contDiffAt (isOpen_ball.mem_nhds (hmem x hx))
    have hv2 (x : E) (hx : ‖x-ξ‖∈Icc r R) : ContDiffAt ℝ 2 hv x :=
      (hhv x (hmem x hx)).contDiffAt (isOpen_ball.mem_nhds (hmem x hx))
    exact (harmonic_circleStressFlux_eq hr hrR.le
      (fun x hx => logPolePotential_contDiffAt (hne x hx) (hu2 x hx))
      (fun x hx => logPolePotential_contDiffAt (hne x hx) (hv2 x hx))
      (fun x hx => (laplacian_logPolePotential (hne x hx) (hu2 x hx)).trans (hlu x (hmem x hx)))
      (fun x hx => (laplacian_logPolePotential (hne x hx) (hv2 x hx)).trans (hlv x (hmem x hx)))).symm
  exact tendsto_nhds_unique tendsto_const_nhds (ht.congr' he)

end RadialPower.ReducedEquations
