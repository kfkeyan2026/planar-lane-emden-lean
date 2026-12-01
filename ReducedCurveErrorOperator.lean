import ReducedMovingGradientC1
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.ReducedC1

variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Bounds on genuine derivatives along every unit direction control the
operator norm of the difference of the Fréchet derivatives. -/
theorem operator_error_of_unit_curve_derivatives
    (F G : X → Y) (x : X) (a δ : ℝ)
    (hδ : 0 ≤ δ)
    (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x)
    (hcurves : ∀ v : X, ‖v‖ ≤ 1 →
      ∃ d : Y,
        HasDerivAt (fun t : ℝ => a • F (x + t • v) - G (x + t • v)) d 0 ∧
          ‖d‖ ≤ δ) :
    ‖a • fderiv ℝ F x - fderiv ℝ G x‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hδ
  intro v hv
  obtain ⟨d, hd, hbound⟩ := hcurves v hv.le
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hF.hasFDerivAt
  have hG0 : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hG.hasFDerivAt
  have hFcurve :
      HasDerivAt (fun t : ℝ => F (x + t • v)) (fderiv ℝ F x v) 0 := by
    simpa only [Function.comp_def] using
      hF0.comp_hasDerivAt 0 hline
  have hGcurve :
      HasDerivAt (fun t : ℝ => G (x + t • v)) (fderiv ℝ G x v) 0 := by
    simpa only [Function.comp_def] using
      hG0.comp_hasDerivAt 0 hline
  have herror :
      HasDerivAt
        (fun t : ℝ => a • F (x + t • v) - G (x + t • v))
        (a • (fderiv ℝ F x v) - fderiv ℝ G x v) 0 :=
    (hFcurve.const_smul a).sub hGcurve
  have hunique :
      a • (fderiv ℝ F x v) - fderiv ℝ G x v = d :=
    herror.unique hd
  change ‖a • (fderiv ℝ F x v) - fderiv ℝ G x v‖ ≤ δ
  rw [hunique]
  exact hbound

/-- Joint C1 regularity identifies the true configuration derivative.
Unit curve derivative bounds then control its full operator norm. -/
theorem moving_operator_error_of_unit_curves
    (F G : X × ℝ → Y) (x : X) (θ a δ : ℝ)
    (hδ : 0 ≤ δ)
    (hFjoint : ContDiffAt ℝ 1 F (x, θ))
    (hGjoint : ContDiffAt ℝ 1 G (x, θ))
    (hcurves : ∀ v : X, ‖v‖ ≤ 1 →
      ∃ d : Y,
        HasDerivAt
          (fun t : ℝ => a • F (x + t • v, θ) - G (x + t • v, θ))
          d 0 ∧ ‖d‖ ≤ δ) :
    ‖a • movingParameterDerivative F (x, θ) -
      movingParameterDerivative G (x, θ)‖ ≤ δ := by
  have hline :
      HasFDerivAt (fun β : X => (β, θ))
        (ContinuousLinearMap.inl ℝ X ℝ) x := by
    simpa only [
      ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add
    ] using
      ((ContinuousLinearMap.inl ℝ X ℝ).hasFDerivAt (x := x)).add_const
        ((0 : X), θ)
  have hFpartial :
      HasFDerivAt (fun β : X => F (β, θ))
        (movingParameterDerivative F (x, θ)) x := by
    simpa only [movingParameterDerivative, Function.comp_def] using
      ((hFjoint.differentiableAt (by norm_num)).hasFDerivAt).comp x hline
  have hGpartial :
      HasFDerivAt (fun β : X => G (β, θ))
        (movingParameterDerivative G (x, θ)) x := by
    simpa only [movingParameterDerivative, Function.comp_def] using
      ((hGjoint.differentiableAt (by norm_num)).hasFDerivAt).comp x hline
  have hbound :=
    operator_error_of_unit_curve_derivatives
      (fun β : X => F (β, θ)) (fun β : X => G (β, θ))
      x a δ hδ hFpartial.differentiableAt hGpartial.differentiableAt hcurves
  simpa only [hFpartial.fderiv, hGpartial.fderiv] using hbound

end RadialPower.ReducedC1
