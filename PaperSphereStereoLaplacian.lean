import PaperSphereStereoCoordinates
import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem stereoDenom_fderiv (x v:E) :
    fderiv ℝ stereoDenom x v=2*⟪x,v⟫_ℝ := by
  have hq:HasFDerivAt stereoDenom ((2:ℝ) • innerSL ℝ x) x:=by
    convert! ((hasFDerivAt_id x).norm_sq).const_add 1 using 1
    ext w
    simp [id_eq,ContinuousLinearMap.comp_id]
  rw [hq.fderiv]
  simp only [_root_.smul_apply,smul_eq_mul,innerSL_apply_apply]

theorem stereoRecip_gradient (x:E) :
    gradient stereoRecip x=(-2/(stereoDenom x)^2) • x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,stereoRecip_fderiv,inner_smul_left]
  simp only [RCLike.conj_to_real]
  ring

theorem stereoDenom_laplacian (x:E) : Laplacian.laplacian stereoDenom x=4 := by
  have h:ContDiffAt ℝ 2 (fun y:E=>‖y‖^2) x:=(contDiff_norm_sq ℝ).contDiffAt
  have hh:=(contDiffAt_const (c:=(1:ℝ))).laplacian_add h
  change Laplacian.laplacian stereoDenom x=_ at hh
  rw [hh,laplacian_const,Pi.zero_apply,laplacian_norm_sq]
  norm_num

theorem reciprocal_second_derivative {r:ℝ} (hr:r≠0) :
    deriv (deriv (fun t:ℝ=>t⁻¹)) r=2/r^3 := by
  rw [deriv_inv']
  have hh:=(((hasDerivAt_id' r).pow 2).inv (pow_ne_zero 2 hr)).neg
  convert! hh.deriv using 1
  simp only [Pi.pow_apply]
  field_simp [hr]
  ring

theorem stereoRecip_laplacian (x:E) :
    Laplacian.laplacian stereoRecip x=4*(‖x‖^2-1)/(stereoDenom x)^3 := by
  have hs:ContDiffAt ℝ 2 stereoDenom x:=stereoDenom_smooth.contDiffAt.of_le (by norm_num)
  have hi:ContDiffAt ℝ 2 (fun t:ℝ=>t⁻¹) (stereoDenom x):=
    contDiffAt_id.inv (stereoDenom_pos x).ne'
  have hc:=RadialLaplacian.laplacian_scalar_comp (EuclideanSpace.basisFun (Fin 2) ℝ) hs hi
  change Laplacian.laplacian stereoRecip x=_ at hc
  have he:∑i:Fin 2,(fderiv ℝ stereoDenom x (EuclideanSpace.basisFun (Fin 2) ℝ i))^2=4*‖x‖^2:=by
    simp_rw [stereoDenom_fderiv,mul_pow]
    rw [←Finset.mul_sum,(EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_left]
    norm_num
  rw [hc,he,stereoDenom_laplacian,deriv_inv,reciprocal_second_derivative (stereoDenom_pos x).ne']
  field_simp [(stereoDenom_pos x).ne']
  dsimp only [stereoDenom]
  ring

theorem linear_coordinate_laplacian (i:Fin 2) (x:E) :
    Laplacian.laplacian (fun y:E=>y i) x=0 := by
  have hd:fderiv ℝ (fun y:E=>y i)=fun _=>(EuclideanSpace.proj i:E→L[ℝ]ℝ):=by
    funext y
    exact (EuclideanSpace.proj (𝕜:=ℝ) i).fderiv
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply,hd,fderiv_fun_const,Pi.zero_apply,
    _root_.zero_apply,Finset.sum_const_zero]

theorem stereoRecip_mul_coordinate_laplacian (i:Fin 2) (x:E) :
    Laplacian.laplacian (fun y:E=>stereoRecip y*y i) x=
      -8*x i/(stereoDenom x)^3 := by
  have ht:ContDiffAt ℝ 2 stereoRecip x:=stereoRecip_smooth.contDiffAt.of_le (by norm_num)
  have hp':ContDiff ℝ 2 (fun y:E=>y i):=(EuclideanSpace.proj (𝕜:=ℝ) i : E→L[ℝ]ℝ).contDiff
  have hp:ContDiffAt ℝ 2 (fun y:E=>y i) x:=hp'.contDiffAt
  have hh:=ht.laplacian_fun_smul hp
  change Laplacian.laplacian (fun y:E=>stereoRecip y*y i) x=_ at hh
  rw [hh,linear_coordinate_laplacian,stereoRecip_gradient,stereoRecip_laplacian]
  change stereoRecip x*0+2*(fderiv ℝ (EuclideanSpace.proj i) x
    ((-2/(stereoDenom x)^2) • x))+(4*(‖x‖^2-1)/(stereoDenom x)^3)*x i=_
  rw [(EuclideanSpace.proj (𝕜:=ℝ) i).fderiv]
  simp only [map_smul,smul_eq_mul,PiLp.proj_apply,mul_zero,zero_add]
  field_simp [(stereoDenom_pos x).ne']
  dsimp only [stereoDenom]
  ring

/-- The actual scalar coordinate functions satisfy the first spherical
eigen-equation after stereographic pullback, with conformal density 4/d². -/
theorem stereoCoordinate_laplacian (i:Fin 3) (x:E) :
    Laplacian.laplacian (stereoCoordinate i) x=
      -2*(4/(stereoDenom x)^2)*stereoCoordinate i x := by
  have ht:ContDiffAt ℝ 2 stereoRecip x:=stereoRecip_smooth.contDiffAt.of_le (by norm_num)
  have hmul(j:Fin 2):ContDiffAt ℝ 2 (fun y:E=>stereoRecip y*y j) x:=by
    have hp:ContDiff ℝ 2 (fun y:E=>y j):=(EuclideanSpace.proj (𝕜:=ℝ) j : E→L[ℝ]ℝ).contDiff
    exact ht.mul hp.contDiffAt
  fin_cases i
  · change Laplacian.laplacian (stereoCoordinate 0) x= -2*(4/(stereoDenom x)^2)*stereoCoordinate 0 x
    have he:stereoCoordinate 0=(fun y:E=>2*(stereoRecip y*y 0)):=by funext y; dsimp [stereoCoordinate]; ring
    rw [he]
    have hh:=laplacian_smul (2:ℝ) (hmul 0)
    change Laplacian.laplacian (fun y:E=>2*(stereoRecip y*y 0)) x=2*Laplacian.laplacian (fun y:E=>stereoRecip y*y 0) x at hh
    rw [hh,stereoRecip_mul_coordinate_laplacian]
    dsimp only [stereoRecip]
    field_simp [(stereoDenom_pos x).ne']
    ring
  · change Laplacian.laplacian (stereoCoordinate 1) x= -2*(4/(stereoDenom x)^2)*stereoCoordinate 1 x
    have he:stereoCoordinate 1=(fun y:E=>2*(stereoRecip y*y 1)):=by funext y; dsimp [stereoCoordinate]; ring
    rw [he]
    have hh:=laplacian_smul (2:ℝ) (hmul 1)
    change Laplacian.laplacian (fun y:E=>2*(stereoRecip y*y 1)) x=2*Laplacian.laplacian (fun y:E=>stereoRecip y*y 1) x at hh
    rw [hh,stereoRecip_mul_coordinate_laplacian]
    dsimp only [stereoRecip]
    field_simp [(stereoDenom_pos x).ne']
    ring
  · change Laplacian.laplacian (fun y:E=>1-2*stereoRecip y) x=
      -2*(4/(stereoDenom x)^2)*(1-2*stereoRecip x)
    have hh:=(contDiffAt_const (c:=(1:ℝ))).laplacian_sub ((contDiffAt_const (c:=(2:ℝ))).mul ht)
    change Laplacian.laplacian (fun y:E=>1-2*stereoRecip y) x=_ at hh
    have hm:=laplacian_smul (2:ℝ) ht
    change Laplacian.laplacian (fun y:E=>2*stereoRecip y) x=2*Laplacian.laplacian stereoRecip x at hm
    rw [hh,laplacian_const,Pi.zero_apply,hm,stereoRecip_laplacian]
    dsimp only [stereoRecip]
    field_simp [(stereoDenom_pos x).ne']
    dsimp only [stereoDenom]
    ring

end PlanarArxiv.MorseSphere
