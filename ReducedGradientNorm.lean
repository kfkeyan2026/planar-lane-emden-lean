import ReducedLogPoleGradient
import GeometricGreenCentered

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem smoothGradField_eq_gradient (f:E→ℝ) (x:E) :
    DeGiorgi.smoothGradField f x=gradient f x := by
  ext i
  have he:=inner_gradient_left (𝕜:=ℝ) (f:=f) (x:=x) (y:=EuclideanSpace.single i 1)
  change fderiv ℝ f x (EuclideanSpace.single i 1)=(gradient f x) i
  simpa only [EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul] using he.symm

theorem smoothGradField_norm_eq_fderiv (f:E→ℝ) (x:E) :
    ‖DeGiorgi.smoothGradField f x‖=‖fderiv ℝ f x‖ := by
  rw [smoothGradField_eq_gradient]
  exact Geometric.geometric_gradient_norm_eq f x

theorem smoothGradField_sub_norm_eq_fderiv (f g:E→ℝ) (x:E) :
    ‖DeGiorgi.smoothGradField f x-DeGiorgi.smoothGradField g x‖=
      ‖fderiv ℝ f x-fderiv ℝ g x‖ := by
  rw [smoothGradField_eq_gradient,smoothGradField_eq_gradient]
  have hn:‖(InnerProductSpace.toDual ℝ E) (gradient f x-gradient g x)‖=
      ‖gradient f x-gradient g x‖ := (InnerProductSpace.toDual ℝ E).norm_map _
  rw [map_sub,toDual_gradient,toDual_gradient] at hn
  exact hn.symm

end RadialPower.ReducedEquations
