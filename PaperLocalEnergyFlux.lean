import ReducedPhysicalDivergence
import ReducedStressDivergence
import PaperGreenPairInterior

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open RadialPower.ReducedEquations
open scoped Topology ContDiff
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

def energyDifferenceFlux (u v : E → ℝ) (j : Fin 2) (x : E) :=
  v x*coordinatePartial u j x-u x*coordinatePartial v j x

theorem energyDifferenceFlux_C1 {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (j : Fin 2) :
    ContDiffAt ℝ 1 (energyDifferenceFlux u v j) x :=
  ((hv.of_le (by norm_num)).mul (coordinatePartial_contDiffAt hu j)).sub
    ((hu.of_le (by norm_num)).mul (coordinatePartial_contDiffAt hv j))

theorem energyDifferenceFlux_divergence {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    (∑ j : Fin 2, coordinatePartial (energyDifferenceFlux u v j) j x)=
      v x*Laplacian.laplacian u x-u x*Laplacian.laplacian v x := by
  have hdu := hu.differentiableAt (by norm_num)
  have hdv := hv.differentiableAt (by norm_num)
  have hju (j : Fin 2) := (coordinatePartial_contDiffAt hu j).differentiableAt one_ne_zero
  have hjv (j : Fin 2) := (coordinatePartial_contDiffAt hv j).differentiableAt one_ne_zero
  have hj (j : Fin 2) : coordinatePartial (energyDifferenceFlux u v j) j x=
      v x*coordinatePartial (coordinatePartial u j) j x-
        u x*coordinatePartial (coordinatePartial v j) j x := by
    change (fderiv ℝ (v * coordinatePartial u j-u * coordinatePartial v j) x)
      (EuclideanSpace.single j 1)= _
    rw [fderiv_sub (hdv.mul (hju j)) (hdu.mul (hjv j)),
      fderiv_mul hdv (hju j),fderiv_mul hdu (hjv j)]
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,coordinatePartial]
    ring
  simp_rw [hj]
  rw [RadialPower.ProjectionWeak.laplacian_eq_coordinate_sum hu,
    RadialPower.ProjectionWeak.laplacian_eq_coordinate_sum hv]
  simp only [Fin.sum_univ_two]
  let A (j : Fin 2) := coordinatePartial (coordinatePartial u j) j x
  let B (j : Fin 2) := coordinatePartial (coordinatePartial v j) j x
  change (v x*A 0-u x*B 0)+(v x*A 1-u x*B 1)=
    v x*(A 0+A 1)-u x*(B 0+B 1)
  ring

/-- The unnormalized local energy difference is the genuine circle Green
flux. Only interior regularity on the enclosed closed disk is used. -/
theorem solution_local_energy_flux (D : Domain) {p q : ℝ} (Z : Solution D p q)
    {a : E} {r : ℝ} (hr : 0 < r) (hball : closedBall a r ⊆ D.region) :
    (∫ x in closedBall a r, (Z.u x)^(q+1)-(Z.v x)^(p+1))=
      ∫ θ in -Real.pi..Real.pi, r*
        (energyDifferenceFlux Z.u Z.v 0 (RadialPower.ProjectedLinear.physicalCircle a r θ)*Real.cos θ+
         energyDifferenceFlux Z.u Z.v 1 (RadialPower.ProjectedLinear.physicalCircle a r θ)*Real.sin θ) := by
  have he (x : E) (hx : x ∈ closedBall a r) :
      (∑ j : Fin 2, coordinatePartial (energyDifferenceFlux Z.u Z.v j) j x)=
        (Z.u x)^(q+1)-(Z.v x)^(p+1) := by
    rw [energyDifferenceFlux_divergence (Z.smooth_u x (hball hx)) (Z.smooth_v x (hball hx))]
    have hu := Z.equation_u x (hball hx)
    have hv := Z.equation_v x (hball hx)
    rw [show Laplacian.laplacian Z.u x= -(Z.v x)^p by linarith,
      show Laplacian.laplacian Z.v x= -(Z.u x)^q by linarith,
      Real.rpow_add_one ((Z.positive_u x (hball hx)).ne'),
      Real.rpow_add_one ((Z.positive_v x (hball hx)).ne')]
    ring
  rw [←setIntegral_congr_fun measurableSet_closedBall he]
  simp only [Fin.sum_univ_two,coordinatePartial]
  exact physical_disk_divergence hr
    (fun x hx => energyDifferenceFlux_C1 (Z.smooth_u x (hball hx)) (Z.smooth_v x (hball hx)) 0)
    (fun x hx => energyDifferenceFlux_C1 (Z.smooth_u x (hball hx)) (Z.smooth_v x (hball hx)) 1)

end PlanarArxiv.Concentration
