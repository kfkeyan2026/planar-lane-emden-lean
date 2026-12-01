import ProjectionCompactSecondOrder
import ProjectionPhysicalSourceSmooth
import ProjectionEuclideanGraphCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity

theorem graph_cutoff_classical_source_memW12 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {η f : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hf : ContDiff ℝ 1 f) :
    DeGiorgi.MemW1p 2 (fun x => η x*f (euclideanGraphLift χ x)) Ω :=
  (compactC1SobolevWitness hΩ (hη.mul (hf.comp (euclideanGraphLift_contDiff hχ))) hc.mul_right).memW1p

theorem graph_cutoff_classical_source_memW2 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) {η f : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) (hf : ContDiff ℝ 2 f) :
    MemW2 (fun x => η x*f (euclideanGraphLift χ x)) Ω :=
  compactC2_memW2 hΩ (hη.mul (hf.comp (euclideanGraphLift_contDiff hχ))) hc.mul_right

theorem actual_physical_graph_cutoff_sources_memW2 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    {p q s : ℝ} (a : PowerSolution p q s) (hp : 2 < p) (hq : 2 < q)
    (L : ℝ) (ξ : EuclideanPlane) :
    let U := fun x : EuclideanPlane => (ProjectionCell.amplitudeU p q L/q)*
      (q+a.u ((Real.exp (-L))⁻¹*‖x-ξ‖))
    let V := fun x : EuclideanPlane => (ProjectionCell.amplitudeV p q L/p)*
      (p+a.v ((Real.exp (-L))⁻¹*‖x-ξ‖))
    MemW2 (fun x => η x*(max (V (euclideanGraphLift χ x)) 0)^p) Ω ∧
      MemW2 (fun x => η x*(max (U (euclideanGraphLift χ x)) 0)^q) Ω := by
  obtain ⟨hf,hg⟩ := ProjectionCell.actual_defined_physical_sources_C2 a hp hq L ξ
  exact ⟨graph_cutoff_classical_source_memW2 hΩ hχ hη hc hf,
    graph_cutoff_classical_source_memW2 hΩ hχ hη hc hg⟩

end RadialPower.ProjectionBoundaryGeometry
