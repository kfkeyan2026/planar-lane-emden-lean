import RadialC2Extension
import RadialMassAverageBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def massHessian (f : ℝ → ℝ) (x : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  (radialDerivative (massAverageSlope f) x).smulRight (innerSL ℝ x) +
    massAverage f ‖x‖ • ((innerSL ℝ (E:=E)).restrictScalars ℝ)

theorem massHessian_difference_bound {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {H R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hb : ∀ t ∈ Icc 0 R, |f t-g t| ≤ H) {x : E} (hx : ‖x‖ ≤ R) :
    ‖massHessian f x-massHessian g x‖ ≤ 5*H/2 := by
  have he : massHessian f x-massHessian g x =
      (radialDerivative (fun r => massAverageSlope f r-massAverageSlope g r) x).smulRight (innerSL ℝ x) +
      (massAverage f ‖x‖-massAverage g ‖x‖) • ((innerSL ℝ (E:=E)).restrictScalars ℝ) := by
    ext u v
    simp only [massHessian,radialDerivative,add_apply,sub_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    ring
  rw [he]
  have htri := norm_add_le
    ((radialDerivative (fun r => massAverageSlope f r-massAverageSlope g r) x).smulRight (innerSL ℝ x))
    ((massAverage f ‖x‖-massAverage g ‖x‖) • ((innerSL ℝ (E:=E)).restrictScalars ℝ))
  have hrad := radialDerivative_norm_le
    (E:=E) (fun r => massAverageSlope f r-massAverageSlope g r) x
  have hfirst : ‖(radialDerivative (fun r => massAverageSlope f r-massAverageSlope g r) x).smulRight
      (innerSL ℝ x)‖ ≤ 2*H := by
    rw [ContinuousLinearMap.norm_smulRight_apply,innerSL_apply_norm]
    exact (mul_le_mul_of_nonneg_right hrad (norm_nonneg x)).trans
      (massAverageSlope_difference_bound hf hg hH hR ⟨norm_nonneg x,hx⟩ hb)
  have hsecond : ‖(massAverage f ‖x‖-massAverage g ‖x‖) •
      ((innerSL ℝ (E:=E)).restrictScalars ℝ)‖ ≤ H/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖(massAverage f ‖x‖-massAverage g ‖x‖) • innerSL ℝ u‖ ≤ (H/2)*‖u‖
    rw [norm_smul,Real.norm_eq_abs,innerSL_apply_norm]
    exact mul_le_mul_of_nonneg_right
      (massAverage_difference_bound hf hg hR ⟨norm_nonneg x,hx⟩ hb) (norm_nonneg u)
  linarith

theorem RegularEquation.planar_gradient_difference_bound
    {w dw f v dv g : ℝ → ℝ} (a : RegularEquation w dw f) (b : RegularEquation v dv g)
    (ha0 : dw 0=0) (hb0 : dv 0=0)
    {H R : ℝ} (hR : 0 ≤ R) (hb : ∀ t ∈ Icc 0 R, |f t-g t| ≤ H)
    {x : E} (hx : ‖x‖ ≤ R) :
    ‖fderiv ℝ (fun y : E => w ‖y‖) x-fderiv ℝ (fun y : E => v ‖y‖) x‖ ≤ (H/2)*‖x‖ := by
  rw [(a.radial_hasFDerivAt_massAverage ha0 x).fderiv,
    (b.radial_hasFDerivAt_massAverage hb0 x).fderiv,←sub_smul,
    norm_smul,Real.norm_eq_abs,innerSL_apply_norm]
  exact mul_le_mul_of_nonneg_right
    (massAverage_difference_bound a.continuous_source b.continuous_source hR ⟨norm_nonneg x,hx⟩ hb)
    (norm_nonneg x)

theorem RegularEquation.planar_hessian_difference_bound
    {w dw f v dv g : ℝ → ℝ} (a : RegularEquation w dw f) (b : RegularEquation v dv g)
    (ha0 : dw 0=0) (hb0 : dv 0=0)
    {M N : ℝ} (hf : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) (hg : ∀ t ≥ 0, |g t-g 0| ≤ N*t^2)
    {H R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hb : ∀ t ∈ Icc 0 R, |f t-g t| ≤ H)
    {x : E} (hx : ‖x‖ ≤ R) :
    ‖fderiv ℝ (fderiv ℝ (fun y : E => w ‖y‖)) x-
      fderiv ℝ (fderiv ℝ (fun y : E => v ‖y‖)) x‖ ≤ 5*H/2 := by
  rw [a.radial_hessian ha0 hf,b.radial_hessian hb0 hg]
  exact massHessian_difference_bound a.continuous_source b.continuous_source hH hR hb hx

end RadialShooting

#print axioms RadialShooting.massHessian_difference_bound
#print axioms RadialShooting.RegularEquation.planar_gradient_difference_bound
#print axioms RadialShooting.RegularEquation.planar_hessian_difference_bound


