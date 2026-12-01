import Mathlib

/- The dominated difference-quotient argument follows mathlib's
Analysis/Calculus/ParametricIntegral.lean, adapted to nhdsWithin.
It assumes genuine integrability of the supplied derivative, so it does not
deduce a full operator bound from one-sided differentiability. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.SignedGreen

theorem hasFDerivWithinAt_integral_of_integrable_lipschitz
    {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure α) {s : Set H} {x₀ : H} (hx₀ : x₀ ∈ s)
    (F : H → α → ℝ) (D : α → H →L[ℝ] ℝ)
    (hF : ∀ x ∈ s, Integrable (F x) μ) (hD : Integrable D μ)
    (bound : α → ℝ) (hb : Integrable bound μ)
    (hlip : ∀ᵐ a ∂μ, ∀ x ∈ s,
      ‖F x a - F x₀ a‖ ≤ bound a * ‖x-x₀‖)
    (hdiff : ∀ᵐ a ∂μ, HasFDerivWithinAt (fun x => F x a) (D a) s x₀) :
    HasFDerivWithinAt (fun x => ∫ a, F x a ∂μ) (∫ a, D a ∂μ) s x₀ := by
  have nneg (x : H) : 0 ≤ ‖x-x₀‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have heq : ∀ᶠ x in 𝓝[s] x₀,
      ‖x-x₀‖⁻¹ * ‖((∫ a, F x a ∂μ) - ∫ a, F x₀ a ∂μ) -
        (∫ a, D a ∂μ) (x-x₀)‖ =
      ‖∫ a, ‖x-x₀‖⁻¹ • (F x a - F x₀ a - D a (x-x₀)) ∂μ‖ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← norm_smul_of_nonneg (nneg x), integral_smul,
      integral_sub (f := fun a => F x a - F x₀ a) ((hF x hx).sub (hF x₀ hx₀)) (hD.apply_continuousLinearMap _),
      integral_sub (hF x hx) (hF x₀ hx₀), ContinuousLinearMap.integral_apply hD]
  rw [hasFDerivWithinAt_iff_tendsto,tendsto_congr' heq,
    ← tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun x => ∫ a, ‖x-x₀‖⁻¹ •
      (F x a - F x₀ a - D a (x-x₀)) ∂μ) (𝓝[s] x₀)
      (𝓝 (∫ _a : α, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun a => |bound a| + ‖D a‖)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      convert
        (((hF x hx).aestronglyMeasurable.sub (hF x₀ hx₀).aestronglyMeasurable).sub
          (hD.aestronglyMeasurable.apply_continuousLinearMap (x-x₀))).const_smul (‖x-x₀‖⁻¹) using 1
      ext a
      rfl
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [hlip] with a ha
      have hl := (ha x hx).trans (mul_le_mul_of_nonneg_right
        (le_abs_self (bound a)) (norm_nonneg (x-x₀)))
      calc
        ‖‖x-x₀‖⁻¹ • (F x a - F x₀ a - D a (x-x₀))‖
            = ‖x-x₀‖⁻¹ * ‖F x a - F x₀ a - D a (x-x₀)‖ :=
          norm_smul_of_nonneg (nneg x) _
        _ ≤ ‖x-x₀‖⁻¹ * (‖F x a - F x₀ a‖ + ‖D a (x-x₀)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (nneg x)
        _ ≤ ‖x-x₀‖⁻¹ * (|bound a| * ‖x-x₀‖ + ‖D a‖ * ‖x-x₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hl ((D a).le_opNorm _)) (nneg x)
        _ ≤ |bound a| + ‖D a‖ := by
          rw [← add_mul, ← div_eq_inv_mul]
          apply div_le_of_le_mul₀ <;> first | rfl | positivity
    · exact hb.norm.add hD.norm
    · filter_upwards [hdiff] with a ha
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_smul_of_nonneg (nneg _)] using
        (hasFDerivWithinAt_iff_tendsto.mp ha)
  simpa only [integral_zero] using ht

end RadialPower.SignedGreen
