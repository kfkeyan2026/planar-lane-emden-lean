import LinearDiskCenterGreen
import LinearLocalC2Extension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace RadialPower.ProjectedLinear

/-- The center Green formula for the actual locally C2 solution and its
literal negative Laplacian, without any global regularity assumption. -/
theorem local_disk_center_green_formula {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {u f : ℂ→ℝ} (hu : ContDiffOn ℝ 2 u Ω) {R : ℝ} (hR : 0<R)
    (hD : Metric.closedBall (0:ℂ) R⊆Ω)
    (hpde : ∀z∈Metric.closedBall (0:ℂ) R,-Laplacian.laplacian u z=f z) :
    IntegrableOn f (Metric.closedBall (0:ℂ) R) ∧
    IntegrableOn (fun z=>Real.log ‖z‖*f z) (Metric.closedBall (0:ℂ) R) ∧
    (2*Real.pi)*u 0=(∫θ in -Real.pi..Real.pi,u (Complex.polarCoord.symm (R,θ)))+
      Real.log R*(∫z in Metric.closedBall (0:ℂ) R,f z)-
      (∫z in Metric.closedBall (0:ℂ) R,Real.log ‖z‖*f z) := by
  obtain ⟨U,hU,hUc,hEq⟩ := exists_C2_eq_near_closedBall_of_open hR.le hΩ hu hD
  have hval (z : ℂ) (hz : z∈Metric.closedBall (0:ℂ) R) : U z=u z := (hEq z hz).eq_of_nhds
  have hpu (z : ℂ) (hz : z∈Metric.closedBall (0:ℂ) R) : -Laplacian.laplacian U z=f z := by
    rw [(laplacian_congr_nhds (hEq z hz)).eq_of_nhds]
    exact hpde z hz
  have hAE : (fun z=>-Laplacian.laplacian U z)=ᵐ[volume.restrict (Metric.closedBall (0:ℂ) R)] f := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact hpu z hz
  have hLAE : (fun z=>Real.log ‖z‖*(-Laplacian.laplacian U z))=ᵐ[volume.restrict (Metric.closedBall (0:ℂ) R)]
      (fun z=>Real.log ‖z‖*f z) := hAE.mono (fun _ hz=>congrArg (fun a=>_ * a) hz)
  have hFI : IntegrableOn (fun z=>-Laplacian.laplacian U z) (Metric.closedBall (0:ℂ) R) :=
    (DifferentialGeometry.Analysis.continuous_laplacian_complex hU).neg.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  obtain ⟨hLog,hFormula⟩ := disk_center_green_formula hUc hU hR
  refine ⟨hFI.congr hAE,hLog.congr hLAE,?_⟩
  have hzero : (0:ℂ)∈Metric.closedBall (0:ℂ) R := Metric.mem_closedBall_self hR.le
  have hcircle : (∫θ in -Real.pi..Real.pi,U (Complex.polarCoord.symm (R,θ)))=
      ∫θ in -Real.pi..Real.pi,u (Complex.polarCoord.symm (R,θ)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hval _ (by simp [Complex.polarCoord_symm_apply,abs_of_pos hR])
  rw [hval 0 hzero,hcircle,integral_congr_ae hAE,integral_congr_ae hLAE] at hFormula
  exact hFormula

end RadialPower.ProjectedLinear
