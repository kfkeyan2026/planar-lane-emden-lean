import PaperAnnulusGreenIsometry
import ReducedVectorPohozaev
import ReducedGradientNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ComplexConjugate
namespace PlanarArxiv.AnnularGreen
open RadialPower.ReducedEquations PlanarPDE.AnnulusNonuniqueness
local notation "E" => PlanarPDE.Plane
private abbrev J:=Complex.orthonormalBasisOneI.repr

theorem normal_complex (t:ℝ):J.symm (circleNormal t)=(Circle.exp t:ℂ):=by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply,circleNormal_zero,circleNormal_one,Circle.coe_exp,
    Complex.exp_mul_I]
  simp

theorem normal_isometry_angle (e:E≃ₗᵢ[ℝ]E):
    ∃a:ℝ,(∀t,e (circleNormal t)=circleNormal (t+a)) ∨ (∀t,e (circleNormal t)=circleNormal (-t+a)):=by
  let L:ℂ≃ₗᵢ[ℝ]ℂ:=(J.trans e).trans J.symm
  obtain ⟨c,hc⟩:=linear_isometry_complex L
  obtain ⟨a,rfl⟩:=Circle.exp_surjective c
  refine ⟨a,?_⟩
  have h (t:ℝ):J.symm (e (circleNormal t))=L (Circle.exp t):=by
    rw [←normal_complex]
    simp only [L,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  rcases hc with hc|hc
  · left
    intro t
    apply J.symm.injective
    rw [h,hc,rotation_apply,normal_complex,Circle.exp_add,Circle.coe_mul,mul_comm]
  · right
    intro t
    apply J.symm.injective
    rw [h,hc,LinearIsometryEquiv.trans_apply,Complex.conjLIE_apply,rotation_apply,normal_complex,
      Circle.exp_add,Circle.coe_mul,mul_comm]
    rw [Circle.exp_neg,Circle.coe_inv_eq_conj]

theorem circle_direction_integral_isometry (e:E≃ₗᵢ[ℝ]E) (f:E→E):
    (∫t in -Real.pi..Real.pi,f (e (circleNormal t)))=
      ∫t in -Real.pi..Real.pi,f (circleNormal t):=by
  let F:=fun t=>f (circleNormal t)
  have hper:Function.Periodic F (2*Real.pi):=by
    intro t
    simp only [F,circleNormal,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have shift (a:ℝ):(∫t in -Real.pi..Real.pi,F (t+a))=∫t in -Real.pi..Real.pi,F t:=by
    rw [intervalIntegral.integral_comp_add_right]
    convert hper.intervalIntegral_add_eq (-Real.pi+a) (-Real.pi) using 2 <;> ring
  obtain ⟨a,h|h⟩:=normal_isometry_angle e
  · simp_rw [h]
    exact shift a
  · simp_rw [h]
    change (∫t in -Real.pi..Real.pi,(fun s=>F (s+a)) (-t))=_
    rw [intervalIntegral.integral_comp_neg (fun s=>F (s+a)),neg_neg]
    exact shift a

theorem gradient_at_symmetry (e:E≃ₗᵢ[ℝ]E) (u v:E→ℝ) {x:E}
    (hv:DifferentiableAt ℝ v (e x)) (hu:v∘e=ᶠ[𝓝 x]u):
    DeGiorgi.smoothGradField v (e x)=e (DeGiorgi.smoothGradField u x):=by
  rw [smoothGradField_eq_gradient,smoothGradField_eq_gradient]
  apply ext_inner_right ℝ
  intro y
  obtain ⟨w,rfl⟩:=e.surjective y
  rw [e.inner_map_map,inner_gradient_left,inner_gradient_left]
  have hd:=((hv.hasFDerivAt.comp x e.toContinuousLinearEquiv.hasFDerivAt).congr_of_eventuallyEq hu.symm).fderiv
  rw [hd]
  rfl

end PlanarArxiv.AnnularGreen
