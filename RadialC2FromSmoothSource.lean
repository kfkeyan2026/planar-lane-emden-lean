import RadialC2Extension
import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting
open DifferentialGeometry.Integral

theorem massAverage_eq_radialIntegral {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    massAverage f r=radialIntegral 1 f r := by
  by_cases hz : r=0
  · subst r
    rw [massAverage_zero,radialIntegral_zero]
    norm_num [smul_eq_mul]; ring
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    rw [massAverage_pos hrp]
    have h := pow_smul_radialIntegral_smul 1 f (1:ℝ) r
    simp only [smul_eq_mul,mul_one] at h
    apply (div_eq_iff (pow_ne_zero 2 hz)).mpr
    dsimp only [radialMass]
    simpa only [pow_one] using h.symm.trans (mul_comm _ _)

theorem massAverage_radial_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → ℝ) (x : E) :
    massAverage f ‖x‖=radialIntegral 1 (fun y : E => f ‖y‖) x := by
  rw [massAverage_eq_radialIntegral (norm_nonneg x)]
  dsimp only [radialIntegral]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
  simp only [smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem RegularEquation.radial_contDiff_two_of_source_C1 {w dw f : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hd0 : dw 0=0)
    (hf : ContDiff ℝ 1 (fun x : E => f ‖x‖)) :
    ContDiff ℝ 2 (fun x : E => w ‖x‖) := by
  have ha : ContDiff ℝ 1 (fun x : E => massAverage f ‖x‖) := by
    have hi : ContDiffOn ℝ 1 (radialIntegral 1 (fun x : E => f ‖x‖)) univ :=
      contDiffOn_radialIntegral (1:ℕ∞) 1 isOpen_univ (starConvex_univ 0) hf.contDiffOn
    have hi' : ContDiff ℝ 1 (radialIntegral 1 (fun x : E => f ‖x‖)) := contDiffOn_univ.mp hi
    have heq : (fun x : E => massAverage f ‖x‖)=radialIntegral 1 (fun x : E => f ‖x‖) :=
      funext (massAverage_radial_eq_integral f)
    rw [heq]
    exact hi'
  exact contDiff_succ_iff_hasFDerivAt.mpr
    ⟨fun x => massAverage f ‖x‖ • innerSL ℝ x,
      ha.smul (innerSL ℝ).contDiff,eqn.radial_hasFDerivAt_massAverage hd0⟩

theorem RegularEquation.radial_laplacian_of_source_C1 {w dw f : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hd0 : dw 0=0)
    (hf : ContDiff ℝ 1 (fun x : RadialLaplacian.Plane => f ‖x‖))
    (x : RadialLaplacian.Plane) :
    Laplacian.laplacian (fun y : RadialLaplacian.Plane => w ‖y‖) x=f ‖x‖ := by
  have hC := eqn.radial_contDiff_two_of_source_C1 hd0 hf
  have he : fderiv ℝ (fun y : RadialLaplacian.Plane => w ‖y‖) =
      fun y => massAverage f ‖y‖ • innerSL ℝ y :=
    funext (fun y => (eqn.radial_hasFDerivAt_massAverage hd0 y).fderiv)
  by_cases hx : x=0
  · subst x
    have ha : ContDiff ℝ 1 (fun y : RadialLaplacian.Plane => massAverage f ‖y‖) := by
      have hi : ContDiffOn ℝ 1 (radialIntegral 1 (fun y : RadialLaplacian.Plane => f ‖y‖)) univ :=
        contDiffOn_radialIntegral (1:ℕ∞) 1 isOpen_univ (starConvex_univ 0) hf.contDiffOn
      have hi' : ContDiff ℝ 1 (radialIntegral 1 (fun y : RadialLaplacian.Plane => f ‖y‖)) := contDiffOn_univ.mp hi
      have heq : (fun y : RadialLaplacian.Plane => massAverage f ‖y‖)=
          radialIntegral 1 (fun y : RadialLaplacian.Plane => f ‖y‖) :=
        funext (massAverage_radial_eq_integral f)
      rw [heq]
      exact hi'
    have hdA := (ha.differentiable (by norm_num) (0 : RadialLaplacian.Plane)).hasFDerivAt
    have hd := (hdA.smul ((innerSL ℝ (E:=RadialLaplacian.Plane)).hasFDerivAt
      (x := (0 : RadialLaplacian.Plane)))).fderiv
    change fderiv ℝ (fun y : RadialLaplacian.Plane => massAverage f ‖y‖ • innerSL ℝ y) 0 = _ at hd
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [he,hd]
    simp only [norm_zero,massAverage_zero,map_zero,ContinuousLinearMap.smulRight_zero,add_zero,Fin.sum_univ_two]
    simp only [smul_apply,smul_eq_mul,EuclideanSpace.basisFun_apply]
    change f 0/2 * @inner ℝ RadialLaplacian.Plane _ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)+
      f 0/2 * @inner ℝ RadialLaplacian.Plane _ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)=f 0
    norm_num
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let e : RadialLaplacian.Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have hne : ‖e‖=1 := by simp [e]
    have hc := hC.contDiffAt.comp ‖x‖ (contDiffAt_id.smul_const e)
    have hw : ContDiffAt ℝ 2 w ‖x‖ := by
      apply hc.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with t ht
      change w t=w ‖t • e‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0<t from ht),hne,mul_one]
    rw [RadialLaplacian.laplacian_radial hx hw]
    exact eqn.classical_equation hr

end RadialShooting

#print axioms RadialShooting.massAverage_eq_radialIntegral
#print axioms RadialShooting.massAverage_radial_eq_integral
#print axioms RadialShooting.RegularEquation.radial_contDiff_two_of_source_C1
#print axioms RadialShooting.RegularEquation.radial_laplacian_of_source_C1
