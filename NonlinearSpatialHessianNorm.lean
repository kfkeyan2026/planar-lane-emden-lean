import NonlinearSpatialSecondIncrement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.Residual.Spatial

/-- Operator-norm control of the genuine second derivative of a nonlinear
increment. The right side is linear in the actual Hessian of the small
correction and contains only lower-order products otherwise. -/
theorem scalar_composition_second_increment_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ→ℝ} {u w : E→ℝ}
    (x : E) (hF : ContDiff ℝ 3 F)
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x)
    {R K₁ K₂ K₃ : ℝ}
    (hR : 0≤R) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂) (hK₃ : 0≤K₃)
    (h₁ : |deriv F (u x+w x)|≤K₁)
    (h₂ : ∀t,|t|≤R→|deriv (deriv F) (u x+t)|≤K₂)
    (h₃ : ∀t,|t|≤R→|deriv (deriv (deriv F)) (u x+t)|≤K₃)
    (hsmall : |w x|≤R) :
    ‖iteratedFDeriv ℝ 2 (fun y => F (u y+w y)-F (u y)) x‖ ≤
      K₁*‖iteratedFDeriv ℝ 2 w x‖+
      K₂*|w x| * ‖iteratedFDeriv ℝ 2 u x‖+
      K₂*(2*‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖+‖fderiv ℝ w x‖^2)+
      K₃*|w x| * ‖fderiv ℝ u x‖^2 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hv : v=![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  have hu₂ : |iteratedFDeriv ℝ 2 u x ![v 0,v 1]|≤
      ‖iteratedFDeriv ℝ 2 u x‖ * ‖v 0‖ * ‖v 1‖ := by
    simpa [Fin.prod_univ_two,mul_assoc] using
      (iteratedFDeriv ℝ 2 u x).le_opNorm ![v 0,v 1]
  have hw₂ : |iteratedFDeriv ℝ 2 w x ![v 0,v 1]|≤
      ‖iteratedFDeriv ℝ 2 w x‖ * ‖v 0‖ * ‖v 1‖ := by
    simpa [Fin.prod_univ_two,mul_assoc] using
      (iteratedFDeriv ℝ 2 w x).le_opNorm ![v 0,v 1]
  have hu₀ : |fderiv ℝ u x (v 0)|≤‖fderiv ℝ u x‖ * ‖v 0‖ :=
    (fderiv ℝ u x).le_opNorm (v 0)
  have hu₁ : |fderiv ℝ u x (v 1)|≤‖fderiv ℝ u x‖ * ‖v 1‖ :=
    (fderiv ℝ u x).le_opNorm (v 1)
  have hw₀ : |fderiv ℝ w x (v 0)|≤‖fderiv ℝ w x‖ * ‖v 0‖ :=
    (fderiv ℝ w x).le_opNorm (v 0)
  have hw₁ : |fderiv ℝ w x (v 1)|≤‖fderiv ℝ w x‖ * ‖v 1‖ :=
    (fderiv ℝ w x).le_opNorm (v 1)
  rw [hv,Real.norm_eq_abs,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  refine (scalar_composition_second_increment x hF hu hw (v 0) (v 1)
    hR hK₂ h₁ h₂ h₃ hsmall).trans ?_
  calc
    _ ≤ K₁*(‖iteratedFDeriv ℝ 2 w x‖ * ‖v 0‖ * ‖v 1‖)+
        K₂*|w x| * (‖iteratedFDeriv ℝ 2 u x‖ * ‖v 0‖ * ‖v 1‖)+
        K₂*((‖fderiv ℝ u x‖ * ‖v 0‖)*(‖fderiv ℝ w x‖ * ‖v 1‖)+
          (‖fderiv ℝ w x‖ * ‖v 0‖)*(‖fderiv ℝ u x‖ * ‖v 1‖)+
          (‖fderiv ℝ w x‖ * ‖v 0‖)*(‖fderiv ℝ w x‖ * ‖v 1‖))+
        K₃*|w x| * (‖fderiv ℝ u x‖ * ‖v 0‖)*(‖fderiv ℝ u x‖ * ‖v 1‖) := by
      gcongr
    _ = _ := by ring

end RadialPower.Residual.Spatial
