import NonlinearSpatialSecondIncrement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.Residual.Spatial

/-- The first derivative increment is the genuine derivative, with the
coefficient change controlled along the complete perturbation segment. -/
theorem scalar_composition_first_increment_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ} {u w : E → ℝ} (x : E) (hF : ContDiff ℝ 2 F)
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x)
    {R K₁ K₂ : ℝ} (hR : 0 ≤ R)
    (h₁ : |deriv F (u x+w x)| ≤ K₁)
    (h₂ : ∀t, |t| ≤ R → |deriv (deriv F) (u x+t)| ≤ K₂)
    (hsmall : |w x| ≤ R) :
    ‖fderiv ℝ (fun y => F (u y+w y)-F (u y)) x‖ ≤
      K₁*‖fderiv ℝ w x‖+K₂*|w x| *‖fderiv ℝ u x‖ := by
  have hFd : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hda := bounded_shift_difference hR (hFd.differentiable (by norm_num)) h₂ hsmall
  have hA := ((hF.differentiable (by norm_num)) (u x+w x)).hasDerivAt.comp_hasFDerivAt
    x (hu.hasFDerivAt.add hw.hasFDerivAt)
  have hB := ((hF.differentiable (by norm_num)) (u x)).hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt
  have hd : fderiv ℝ (fun y => F (u y+w y)-F (u y)) x =
      deriv F (u x+w x) • fderiv ℝ w x+
        (deriv F (u x+w x)-deriv F (u x)) • fderiv ℝ u x := by
    change fderiv ℝ (F ∘ (u+w)-F ∘ u) x = _
    rw [(hA.sub hB).fderiv]
    module
  rw [hd]
  calc
    _ ≤ ‖deriv F (u x+w x) • fderiv ℝ w x‖+
        ‖(deriv F (u x+w x)-deriv F (u x)) • fderiv ℝ u x‖ := norm_add_le _ _
    _ = |deriv F (u x+w x)| *‖fderiv ℝ w x‖+
        |deriv F (u x+w x)-deriv F (u x)| *‖fderiv ℝ u x‖ := by
      simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hda (norm_nonneg _))

end RadialPower.Residual.Spatial
