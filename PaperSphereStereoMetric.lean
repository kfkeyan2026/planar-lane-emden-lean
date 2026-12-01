import PaperSphereStereoLaplacian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem stereoCoordinate_gradient_inner (i j:Fin 3) (x:E) :
    ⟪gradient (stereoCoordinate i) x,gradient (stereoCoordinate j) x⟫_ℝ=
      (4/(stereoDenom x)^2)*((if i=j then 1 else 0)-stereoCoordinate i x*stereoCoordinate j x) := by
  rw [←(EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner]
  simp only [inner_gradient_left,inner_gradient_right,RCLike.conj_to_real,
    stereoCoordinate_fderiv,EuclideanSpace.inner_basisFun_real,Fin.sum_univ_two]
  have hx:‖x‖^2=(x 0)^2+(x 1)^2:=by
    simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq x
  fin_cases i <;> fin_cases j <;>
    simp [stereoCoordinate,EuclideanSpace.basisFun_apply,stereoRecip,stereoDenom,hx]
  all_goals
    field_simp
    ring

theorem stereoCoordinate_gradient_norm_sq (i:Fin 3) (x:E) :
    ‖gradient (stereoCoordinate i) x‖^2=
      (4/(stereoDenom x)^2)*(1-(stereoCoordinate i x)^2) := by
  simpa [real_inner_self_eq_norm_sq,pow_two] using
    stereoCoordinate_gradient_inner i i x

end PlanarArxiv.MorseSphere
