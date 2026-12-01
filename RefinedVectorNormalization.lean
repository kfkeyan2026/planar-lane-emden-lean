import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RadialPower.ReducedEquations

/-- An actual C1 scalar normalization preserves separate value and full
derivative bounds, including the derivative of the reciprocal coefficient. -/
theorem normalizing_scalar_preserves_vector_error
    {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g:X→Y} {b:X→ℝ} {x:X} {B δ₀ δ₁:ℝ}
    (hf:ContDiffAt ℝ 1 f x) (hg:ContDiffAt ℝ 1 g x) (hb:ContDiffAt ℝ 1 b x)
    (hB:0≤B) (hbv:|b x|≤B) (hbd:‖fderiv ℝ b x‖≤B)
    (hev:‖f x-g x‖≤δ₀) (hed:‖fderiv ℝ f x-fderiv ℝ g x‖≤δ₁) :
    let e:=fun y=>b y • (f y-g y)
    ContDiffAt ℝ 1 e x ∧ ‖e x‖≤B*δ₀ ∧ ‖fderiv ℝ e x‖≤B*(δ₀+δ₁) := by
  intro e
  have hfD:=hf.differentiableAt (by norm_num)
  have hgD:=hg.differentiableAt (by norm_num)
  have hbD:=hb.differentiableAt (by norm_num)
  have heD:=hbD.hasFDerivAt.smul (hfD.hasFDerivAt.sub hgD.hasFDerivAt)
  change HasFDerivAt e _ x at heD
  refine ⟨hb.smul (hf.sub hg),?_,?_⟩
  · change ‖b x • (f x-g x)‖≤_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hbv hev (norm_nonneg _) hB
  · rw [heD.fderiv]
    have h₀:‖(fderiv ℝ b x).smulRight (f x-g x)‖≤B*δ₀:=by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul hbd hev (norm_nonneg _) hB
    have h₁:‖b x • (fderiv ℝ f x-fderiv ℝ g x)‖≤B*δ₁:=by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hbv hed (norm_nonneg _) hB
    calc
      _ ≤ B*δ₁+B*δ₀:=(norm_add_le _ _).trans (add_le_add h₁ h₀)
      _ = _:=by ring

end RadialPower.ReducedEquations
