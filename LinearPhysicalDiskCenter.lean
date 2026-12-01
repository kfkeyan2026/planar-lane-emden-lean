import LinearLocalDiskCenter
import LinearPhysicalDiskIntegrable
import LinearPhysicalDiskGreen
import LinearDiskMeasure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual physical disk center representation, with its true L1
source and logarithmic source. The chart has Jacobian exactly one. -/
theorem physical_disk_center_green_formula {Ω : Set Plane} (hΩ : IsOpen Ω)
    {u f : Plane→ℝ} (hu : ContDiffOn ℝ 2 u Ω) {ξ : Plane} {R : ℝ} (hR : 0<R)
    (hD : Metric.closedBall ξ R⊆Ω)
    (hpde : ∀x∈Metric.closedBall ξ R,-Laplacian.laplacian u x=f x) :
    IntegrableOn f (Metric.ball ξ R) ∧
    IntegrableOn (fun x=>Real.log ‖x-ξ‖*f x) (Metric.ball ξ R) ∧
    (2*Real.pi)*u ξ=(∫θ in -Real.pi..Real.pi,u (physicalCircle ξ R θ))+
      Real.log R*(∫x in Metric.ball ξ R,f x)-
      (∫x in Metric.ball ξ R,Real.log ‖x-ξ‖*f x) := by
  let Ωc := physicalComplexChart ξ ⁻¹' Ω
  have hΩc : IsOpen Ωc := hΩ.preimage (physicalComplexChart_continuous ξ)
  have hc : ContDiff ℝ 2 (physicalComplexChart ξ) :=
    contDiff_const.add complexPlaneIsometry.toContinuousLinearEquiv.contDiff
  have huc : ContDiffOn ℝ 2 (fun z=>u (physicalComplexChart ξ z)) Ωc :=
    hu.comp hc.contDiffOn (fun _ hz=>hz)
  have hDc : Metric.closedBall (0:ℂ) R⊆Ωc := fun z hz=>hD ((physicalComplexChart_ball z).mpr hz)
  have hpc : ∀z∈Metric.closedBall (0:ℂ) R,
      -Laplacian.laplacian (fun w=>u (physicalComplexChart ξ w)) z=f (physicalComplexChart ξ z) := by
    intro z hz
    rw [laplacian_physicalComplexChart]
    exact hpde _ ((physicalComplexChart_ball z).mpr hz)
  obtain ⟨hF,hLog,hFormula⟩ := local_disk_center_green_formula hΩc huc hR hDc hpc
  have hn (z : ℂ) : ‖physicalComplexChart ξ z-ξ‖=‖z‖ := by
    simp [physicalComplexChart,complexPlaneIsometry.norm_map]
  have hLog' : IntegrableOn (fun z=>Real.log ‖physicalComplexChart ξ z-ξ‖*f (physicalComplexChart ξ z))
      (Metric.closedBall (0:ℂ) R) := by simpa only [hn] using hLog
  have hFI := (integrable_physicalComplexChart f ξ R).mpr hF
  have hLI := (integrable_physicalComplexChart (fun x=>Real.log ‖x-ξ‖*f x) ξ R).mpr hLog'
  rw [IntegrableOn,physical_ball_restrict_eq] at hFI hLI
  refine ⟨hFI,hLI,?_⟩
  have hInt := integral_physicalComplexChart f ξ R
  have hLogInt := integral_physicalComplexChart (fun x=>Real.log ‖x-ξ‖*f x) ξ R
  simp only [hn] at hLogInt
  rw [←hInt,←hLogInt,physical_ball_restrict_eq] at hFormula
  simpa only [physicalComplexChart,map_zero,add_zero,physicalCircle] using hFormula

end RadialPower.ProjectedLinear
