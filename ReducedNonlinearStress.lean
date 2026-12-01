import ReducedStressDivergence
import NonlinearPhysicalSecondDerivative
import LinearProjectedPotentialC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

def nonlinearEnergy (p q : ℝ) (u v : E → ℝ) (x : E) : ℝ :=
  (max (u x) 0)^(q+1)/(q+1)+(max (v x) 0)^(p+1)/(p+1)

def nonlinearStress (p q : ℝ) (u v : E → ℝ) (i j : Fin 2) (x : E) : ℝ :=
  coordinateCrossStress u v i j x + if i=j then nonlinearEnergy p q u v x else 0

theorem positive_power_primitive_hasDerivAt {p : ℝ} (hp : 0 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^(p+1)/(p+1)) ((max s 0)^p) s := by
  have hd := (Residual.positive_part_power_hasDerivAt (p := p+1) (by linarith) s).div_const (p+1)
  have heq : (p+1)*(max s 0)^(p+1-1)/(p+1) = (max s 0)^p := by
    rw [add_sub_cancel_right]
    field_simp [ne_of_gt (show 0 < p+1 by linarith)]
  rw [heq] at hd
  exact hd

theorem nonlinearEnergy_contDiffAt {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (nonlinearEnergy p q u v) x :=
  (((ProjectedLinear.max_rpow_contDiff_one (p := q+1) (by linarith)).contDiffAt.comp x hu).div_const _).add
    (((ProjectedLinear.max_rpow_contDiff_one (p := p+1) (by linarith)).contDiffAt.comp x hv).div_const _)

theorem nonlinearEnergy_coordinatePartial {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (i : Fin 2) :
    coordinatePartial (nonlinearEnergy p q u v) i x =
      (max (u x) 0)^q*coordinatePartial u i x+
        (max (v x) 0)^p*coordinatePartial v i x := by
  have hd := ((positive_power_primitive_hasDerivAt hq (u x)).comp_hasFDerivAt x hu.hasFDerivAt).add
    ((positive_power_primitive_hasDerivAt hp (v x)).comp_hasFDerivAt x hv.hasFDerivAt)
  unfold coordinatePartial nonlinearEnergy
  erw [hd.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]

theorem coordinateCrossStress_contDiffAt {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (i j : Fin 2) :
    ContDiffAt ℝ 1 (coordinateCrossStress u v i j) x := by
  have hdu := coordinatePartial_contDiffAt hu
  have hdv := coordinatePartial_contDiffAt hv
  have hs : ContDiffAt ℝ 1 (fun y =>
      if i=j then ∑ k : Fin 2,coordinatePartial u k y*coordinatePartial v k y else 0) x := by
    by_cases h : i=j
    · simp only [h,ite_true]
      exact ContDiffAt.sum (fun k _ => (hdu k).mul (hdv k))
    · simp only [h,ite_false]
      exact contDiffAt_const
  exact ((hdu i).mul (hdv j) |>.add ((hdv i).mul (hdu j))).sub hs

theorem nonlinearStress_contDiffAt {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (i j : Fin 2) : ContDiffAt ℝ 1 (nonlinearStress p q u v i j) x := by
  have he := nonlinearEnergy_contDiffAt hp hq (hu.of_le (by norm_num)) (hv.of_le (by norm_num))
  have hd : ContDiffAt ℝ 1 (fun y => if i=j then nonlinearEnergy p q u v y else 0) x := by
    by_cases hij : i=j <;> simp only [hij,ite_true,ite_false]
    · exact he
    · exact contDiffAt_const
  exact (coordinateCrossStress_contDiffAt hu hv i j).add hd

/-- The genuine nonlinear cross-stress divergence with the one common
projected source. Positive-part powers and their zero thresholds are retained. -/
theorem nonlinearStress_divergence {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    {W : ℝ} (hpu : -Laplacian.laplacian u x = (max (v x) 0)^p+W)
    (hpv : -Laplacian.laplacian v x = (max (u x) 0)^q+W) (i : Fin 2) :
    (∑ j : Fin 2,coordinatePartial (nonlinearStress p q u v i j) j x) =
      -W*(coordinatePartial u i x+coordinatePartial v i x) := by
  have he := nonlinearEnergy_contDiffAt hp hq (hu.of_le (by norm_num)) (hv.of_le (by norm_num))
  have hj (j : Fin 2) : coordinatePartial (nonlinearStress p q u v i j) j x =
      coordinatePartial (coordinateCrossStress u v i j) j x +
        if i=j then coordinatePartial (nonlinearEnergy p q u v) j x else 0 := by
    have hs := (coordinateCrossStress_contDiffAt hu hv i j).differentiableAt (by norm_num)
    have hed := he.differentiableAt (by norm_num)
    unfold nonlinearStress coordinatePartial
    by_cases hij : i=j
    · simp only [hij,ite_true]
      simpa only [hij, _root_.add_apply] using congrArg
        (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) (fderiv_fun_add hs hed)
    · simp only [hij,ite_false,add_zero]
  simp_rw [hj]
  rw [Finset.sum_add_distrib,coordinateCrossStress_divergence hu hv]
  simp only [Fin.sum_univ_two]
  have hs : (if i=0 then coordinatePartial (nonlinearEnergy p q u v) 0 x else 0) +
      (if i=1 then coordinatePartial (nonlinearEnergy p q u v) 1 x else 0) =
      coordinatePartial (nonlinearEnergy p q u v) i x := by
    fin_cases i <;> simp
  rw [hs]
  rw [nonlinearEnergy_coordinatePartial hp hq
    (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))]
  rw [show Laplacian.laplacian u x = -((max (v x) 0)^p+W) by linarith,
    show Laplacian.laplacian v x = -((max (u x) 0)^q+W) by linarith]
  ring

end RadialPower.ReducedEquations
