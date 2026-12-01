import NonlinearSpatialLocalSecondChain
import NonlinearSpatialIncrementAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.Residual.Spatial

/-- Quantitative second-derivative increment for an actual C3 scalar
nonlinearity. Every term is an actual derivative, and the coefficient
increments are proved on the entire perturbation interval. -/
theorem scalar_composition_second_increment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ→ℝ} {u w : E→ℝ}
    (x : E) (hF : ContDiff ℝ 3 F)
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x)
    (v z : E) {R K₁ K₂ K₃ : ℝ}
    (hR : 0≤R) (hK₂ : 0≤K₂)
    (h₁ : |deriv F (u x+w x)|≤K₁)
    (h₂ : ∀t,|t|≤R→|deriv (deriv F) (u x+t)|≤K₂)
    (h₃ : ∀t,|t|≤R→|deriv (deriv (deriv F)) (u x+t)|≤K₃)
    (hsmall : |w x|≤R) :
    |iteratedFDeriv ℝ 2 (fun y => F (u y+w y)-F (u y)) x ![v,z]| ≤
      K₁*|iteratedFDeriv ℝ 2 w x ![v,z]|+
      K₂*|w x| * |iteratedFDeriv ℝ 2 u x ![v,z]|+
      K₂*(|fderiv ℝ u x v| * |fderiv ℝ w x z|+
        |fderiv ℝ w x v| * |fderiv ℝ u x z|+
        |fderiv ℝ w x v| * |fderiv ℝ w x z|)+
      K₃*|w x| * |fderiv ℝ u x v| * |fderiv ℝ u x z| := by
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hadd := hu.add hw
  have hFc : ContDiffAt ℝ 2 (fun y => F (u y+w y)) x := hF₂.contDiffAt.comp x hadd
  have hFu : ContDiffAt ℝ 2 (fun y => F (u y)) x := hF₂.contDiffAt.comp x hu
  rw [fun_iteratedFDeriv_sub_apply hFc hFu]
  simp only [sub_apply]
  rw [scalar_composition_second_direction_at hF₂ hadd,
    scalar_composition_second_direction_at hF₂ hu]
  rw [fun_iteratedFDeriv_add_apply hu hw]
  rw [fderiv_fun_add (hu.differentiableAt (by norm_num))
    (hw.differentiableAt (by norm_num))]
  simp only [add_apply]
  obtain ⟨hda,hdb⟩ := scalar_derivative_increment_bounds hF hR h₂ h₃ hsmall
  exact second_chain_increment_algebra hK₂
    h₁ hda (h₂ (w x) hsmall) hdb

end RadialPower.Residual.Spatial
