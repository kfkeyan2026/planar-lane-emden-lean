import ProjectionClassicalZeroExtension
import ProjectionHalfPlaneMorrey

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Genuine H01 plus higher integrability of the same actual weak gradient
forces every continuous representative to have pointwise zero flat-boundary
values. The continuous zero extension is constructed by the proved Morrey
theorem; it is not an extra trace or extension hypothesis. -/
theorem h01_continuous_representative_zero_boundary
    {f u : V → ℝ} (h0 : DeGiorgi.MemH01 f UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
    {p : ℝ} (hp : 2 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict UpperHalfPlane))
    (hG : ∀ j, MemLp (fun x => w.weakGrad x j) (ENNReal.ofReal p)
      (volume.restrict UpperHalfPlane))
    {c : V} {R : ℝ} (hR : 0 < R) (hu : Continuous u)
    (huf : u =ᵐ[volume.restrict (ball c (R/4) ∩ UpperHalfPlane)] f) :
    EqOn u (fun _ => 0) (ball c (R/4) ∩ {x : V | x 1 = 0}) := by
  have hΩ : IsOpen UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  let wz := upgradedZeroExtensionWitness hΩ h0 w hf hG
  let wb := DeGiorgi.MemW1pWitness.restrict isOpen_ball (subset_univ (ball c R)) wz
  obtain ⟨_,_,_,_,hrep⟩ :=
    DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey.morrey_representative_of_W1pWitness_uniform
      (d := 2) hp (x₀ := c) hR
  obtain ⟨v,hv,hva,_,_⟩ := hrep wb
  exact boundary_zero_of_continuous_zeroExtension_representative isOpen_ball hu hv huf hva

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
