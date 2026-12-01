import LinearPhysicalDiskChart

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- True L1 equivalence, in addition to equality of the total integrals,
for the unit-Jacobian complex chart of a physical disk. -/
theorem integrable_physicalComplexChart (f : Plane → ℝ) (ξ : Plane) (R : ℝ) :
    IntegrableOn f (Metric.closedBall ξ R) ↔
      IntegrableOn (fun z=>f (physicalComplexChart ξ z)) (Metric.closedBall (0:ℂ) R) := by
  let H : ℂ ≃ₜ Plane := complexPlaneIsometry.toHomeomorph.trans (Homeomorph.addLeft ξ)
  have hm : MeasurePreserving H volume volume :=
    (measurePreserving_add_left volume ξ).comp complexPlaneIsometry.measurePreserving
  have he : H ⁻¹' Metric.closedBall ξ R=Metric.closedBall (0:ℂ) R := by
    ext z
    exact physicalComplexChart_ball z
  have hh := (hm.restrict_preimage_emb H.measurableEmbedding (Metric.closedBall ξ R)).integrable_comp_emb
    (g:=f) H.measurableEmbedding
  rw [he] at hh
  exact hh.symm

end RadialPower.ProjectedLinear
