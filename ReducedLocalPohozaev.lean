import ReducedPhysicalDivergence
import ReducedNonlinearStress

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine local cross-Pohozaev identity for the common projected source.
The boundary integral is derived from the actual C2 equations on the disk. -/
theorem local_cross_pohozaev {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v W : E → ℝ} {ξ : E} {R : ℝ} (hR : 0 < R)
    (hu : ∀ x∈Metric.closedBall ξ R,ContDiffAt ℝ 2 u x)
    (hv : ∀ x∈Metric.closedBall ξ R,ContDiffAt ℝ 2 v x)
    (hpu : ∀ x∈Metric.closedBall ξ R,
      -Laplacian.laplacian u x = (max (v x) 0)^p+W x)
    (hpv : ∀ x∈Metric.closedBall ξ R,
      -Laplacian.laplacian v x = (max (u x) 0)^q+W x) (i : Fin 2) :
    (∫ θ in -Real.pi..Real.pi,R *
      (nonlinearStress p q u v i 0 (physicalCircle ξ R θ)*Real.cos θ+
        nonlinearStress p q u v i 1 (physicalCircle ξ R θ)*Real.sin θ)) =
      -(∫ x in Metric.closedBall ξ R,
        W x*(coordinatePartial u i x+coordinatePartial v i x)) := by
  rw [← physical_disk_divergence hR
    (fun x hx => nonlinearStress_contDiffAt hp hq (hu x hx) (hv x hx) i 0)
    (fun x hx => nonlinearStress_contDiffAt hp hq (hu x hx) (hv x hx) i 1)]
  calc
    (∫ x in Metric.closedBall ξ R,
      fderiv ℝ (nonlinearStress p q u v i 0) x (EuclideanSpace.single 0 1)+
        fderiv ℝ (nonlinearStress p q u v i 1) x (EuclideanSpace.single 1 1)) =
      ∫ x in Metric.closedBall ξ R,
        -(W x*(coordinatePartial u i x+coordinatePartial v i x)) := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      simpa only [Fin.sum_univ_two,coordinatePartial,neg_mul] using
        nonlinearStress_divergence hp hq (hu x hx) (hv x hx) (hpu x hx) (hpv x hx) i
    _ = _ := integral_neg _

end RadialPower.ReducedEquations
