import NonlinearScalarTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.Residual.Spatial

/-- The second chain-rule increment, without any derivative placeholders
being interpreted as regularity assumptions. The calculus instantiation
uses genuine first and second derivatives in the next module. -/
theorem second_chain_increment_algebra
    {a a₀ b b₀ h k s t u v K₁ K₂ K₃ e : ℝ}
    (hK₂ : 0≤K₂)
    (ha : |a|≤K₁) (ha₀ : |a-a₀|≤K₂*e)
    (hb : |b|≤K₂) (hb₀ : |b-b₀|≤K₃*e) :
    |a*(h+k)+b*(s+u)*(t+v)-(a₀*h+b₀*s*t)| ≤
      K₁*|k|+K₂*e*|h|+
        K₂*(|s| * |v|+|u| * |t|+|u| * |v|)+K₃*e*|s| * |t| := by
  have hid : a*(h+k)+b*(s+u)*(t+v)-(a₀*h+b₀*s*t) =
      a*k+(a-a₀)*h+b*(s*v+u*t+u*v)+(b-b₀)*s*t := by ring
  rw [hid]
  calc
    _ ≤ |a*k|+|(a-a₀)*h|+|b*(s*v+u*t+u*v)|+|(b-b₀)*s*t| := by
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ K₁*|k|+K₂*e*|h|+
        K₂*(|s| * |v|+|u| * |t|+|u| * |v|)+K₃*e*|s| * |t| := by
      simp only [abs_mul]
      have hadd : |s*v+u*t+u*v|≤|s| * |v|+|u| * |t|+|u| * |v| := by
        simpa only [abs_mul] using
          (abs_add_le (s*v+u*t) (u*v)).trans (add_le_add (abs_add_le (s*v) (u*t)) le_rfl)
      gcongr

/-- A true C3 scalar nonlinearity controls changes in its first two
actual derivatives across every admissible perturbation segment. -/
theorem scalar_derivative_increment_bounds
    {F : ℝ→ℝ} (hF : ContDiff ℝ 3 F) {z R K₂ K₃ e : ℝ}
    (hR : 0≤R)
    (h₂ : ∀t,|t|≤R→|deriv (deriv F) (z+t)|≤K₂)
    (h₃ : ∀t,|t|≤R→|deriv (deriv (deriv F)) (z+t)|≤K₃)
    (he : |e|≤R) :
    |deriv F (z+e)-deriv F z|≤K₂*|e| ∧
      |deriv (deriv F) (z+e)-deriv (deriv F) z|≤K₃*|e| := by
  have hd : Differentiable ℝ (deriv F) := by
    simpa only [iteratedDeriv_one] using hF.differentiable_iteratedDeriv 1 (by norm_num)
  have hdd : Differentiable ℝ (deriv (deriv F)) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      hF.differentiable_iteratedDeriv 2 (by norm_num)
  exact ⟨bounded_shift_difference hR hd h₂ he,
    bounded_shift_difference hR hdd h₃ he⟩

end RadialPower.Residual.Spatial
