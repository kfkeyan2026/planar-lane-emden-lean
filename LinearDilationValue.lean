import LinearDilationRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

noncomputable section

open Filter
open scoped Topology ContDiff

namespace RadialPower.ProjectedLinear

local notation "Plane" => RadialLaplacian.Plane

private lemma value_translated_log_differentiable
    (ξ x : Plane) (hx : x ≠ ξ) :
    DifferentiableAt ℝ (fun y : Plane => Real.log ‖y - ξ‖) x := by
  have hn : DifferentiableAt ℝ (fun y : Plane => ‖y‖) (x - ξ) :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr hx) :
      ContDiffAt ℝ 2 (fun y : Plane => ‖y‖) (x - ξ)).differentiableAt
        (by norm_num)
  exact (hn.comp x (differentiableAt_id.sub_const ξ)).log
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

theorem dilation_remainder_value_identity {U F : Plane → ℝ} {ξ x : Plane}
    {α c z b : ℝ} (hx : x ≠ ξ) (hF : DifferentiableAt ℝ F x)
    (he : U =ᶠ[𝓝 x] (fun y => z - b * Real.log ‖y - ξ‖ + F y)) :
    c * (α * U x + fderiv ℝ U x (x - ξ)) + c * b =
      c * (α * U x + fderiv ℝ F x (x - ξ)) := by
  have hL := value_translated_log_differentiable ξ x hx
  have hd :
      HasFDerivAt
        (fun y : Plane => z - b * Real.log ‖y - ξ‖ + F y)
        (0 - b • fderiv ℝ (fun y : Plane => Real.log ‖y - ξ‖) x +
          fderiv ℝ F x) x :=
    ((hasFDerivAt_const z x).sub
      (hL.hasFDerivAt.const_mul b)).add hF.hasFDerivAt
  have hEuler :
      fderiv ℝ U x (x - ξ) = -b + fderiv ℝ F x (x - ξ) := by
    rw [he.fderiv_eq, hd.fderiv]
    simp [smul_apply, euler_translated_log ξ x hx]
  rw [hEuler]
  ring

theorem dilation_remainder_value_bound {U F : Plane → ℝ} {ξ x : Plane}
    {α c z b R : ℝ} (hc : 0 ≤ c) (hR : ‖x - ξ‖ ≤ R) (hx : x ≠ ξ)
    (hF : DifferentiableAt ℝ F x)
    (he : U =ᶠ[𝓝 x] (fun y => z - b * Real.log ‖y - ξ‖ + F y)) :
    |c * (α * U x + fderiv ℝ U x (x - ξ)) + c * b| ≤
      c * (|α| * |U x| + R * ‖fderiv ℝ F x‖) := by
  rw [dilation_remainder_value_identity hx hF he,
    abs_mul, abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    |α * U x + fderiv ℝ F x (x - ξ)| ≤
        |α * U x| + |fderiv ℝ F x (x - ξ)| :=
      abs_add_le _ _
    _ = |α| * |U x| + ‖fderiv ℝ F x (x - ξ)‖ := by
      rw [abs_mul, Real.norm_eq_abs]
    _ ≤ |α| * |U x| + ‖fderiv ℝ F x‖ * ‖x - ξ‖ :=
      add_le_add le_rfl ((fderiv ℝ F x).le_opNorm (x - ξ))
    _ ≤ |α| * |U x| + ‖fderiv ℝ F x‖ * R :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
    _ = |α| * |U x| + R * ‖fderiv ℝ F x‖ := by
      ring

end RadialPower.ProjectedLinear
