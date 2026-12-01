import LinearPlaneKernelClassification
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped Topology
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def complexPlaneIsometry : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

def physicalComplexChart (ξ : Plane) (z : ℂ) : Plane := ξ+complexPlaneIsometry z

theorem physicalComplexChart_continuous (ξ : Plane) : Continuous (physicalComplexChart ξ) :=
  continuous_const.add complexPlaneIsometry.continuous

theorem physicalComplexChart_ball {ξ : Plane} {R : ℝ} (z : ℂ) :
    physicalComplexChart ξ z∈Metric.closedBall ξ R ↔ z∈Metric.closedBall (0 : ℂ) R := by
  simp [physicalComplexChart,Metric.mem_closedBall,dist_eq_norm,complexPlaneIsometry.norm_map]

/-- The chart transports the literal physical-ball integral with unit Jacobian. -/
theorem integral_physicalComplexChart (f : Plane → ℝ) (ξ : Plane) (R : ℝ) :
    (∫ x in Metric.closedBall ξ R, f x) =
      ∫ z in Metric.closedBall (0 : ℂ) R, f (physicalComplexChart ξ z) := by
  let H : ℂ ≃ₜ Plane := complexPlaneIsometry.toHomeomorph.trans (Homeomorph.addLeft ξ)
  have hm : MeasurePreserving H volume volume :=
    (measurePreserving_add_left volume ξ).comp complexPlaneIsometry.measurePreserving
  have he : H ⁻¹' Metric.closedBall ξ R=Metric.closedBall (0 : ℂ) R := by
    ext z
    exact physicalComplexChart_ball z
  have hh := hm.setIntegral_preimage_emb H.measurableEmbedding f (Metric.closedBall ξ R)
  rw [he] at hh
  exact hh.symm

theorem laplacian_physicalComplexChart (f : Plane → ℝ) (ξ : Plane) (z : ℂ) :
    Laplacian.laplacian (fun q => f (physicalComplexChart ξ q)) z =
      Laplacian.laplacian f (physicalComplexChart ξ z) := by
  have hh := complexPlaneIsometry.laplacian_comp (fun x : Plane => f (ξ+x)) z
  change Laplacian.laplacian ((fun x : Plane => f (ξ+x)) ∘ complexPlaneIsometry) z = _
  rw [hh]
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_comp_add_left]
  rfl

theorem fderiv_physicalComplexChart {f : Plane → ℝ} {ξ : Plane} {z : ℂ}
    (hf : DifferentiableAt ℝ f (physicalComplexChart ξ z)) (w : ℂ) :
    fderiv ℝ (fun q => f (physicalComplexChart ξ q)) z w =
      fderiv ℝ f (physicalComplexChart ξ z) (complexPlaneIsometry w) := by
  have hc : HasFDerivAt (physicalComplexChart ξ)
      complexPlaneIsometry.toContinuousLinearEquiv.toContinuousLinearMap z := by
    change HasFDerivAt (fun q : ℂ => ξ+complexPlaneIsometry q) _ z
    exact complexPlaneIsometry.toContinuousLinearEquiv.hasFDerivAt.const_add ξ
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L w) (hf.hasFDerivAt.comp z hc).fderiv

end RadialPower.ProjectedLinear
