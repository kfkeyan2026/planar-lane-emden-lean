import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace RadialPower.ProjectedLinear

open Complex MeasureTheory Filter
open scoped Topology Interval

theorem upper_half_integral_eq_zero
    {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | 0 ≤ z.im})
    (hint : Integrable (fun x : ℝ => F (x : ℂ)))
    {M : ℝ} (_hM : 0 ≤ M)
    (hdecay : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ^ 2 * ‖F z‖ ≤ M) :
    (∫ x : ℝ, F (x : ℂ)) = 0 := by
  have hedge {R : ℝ} (hR : 0 < R) {z : ℂ}
      (hzim : 0 ≤ z.im) (hz : R ≤ ‖z‖) :
      ‖F z‖ ≤ M / R ^ 2 := by
    have hsquare : R ^ 2 ≤ ‖z‖ ^ 2 := by
      nlinarith [norm_nonneg z]
    have hproduct : R ^ 2 * ‖F z‖ ≤ M :=
      (mul_le_mul_of_nonneg_right hsquare (norm_nonneg (F z))).trans
        (hdecay z hzim)
    apply (le_div_iff₀ (by positivity : 0 < R ^ 2)).2
    nlinarith [hproduct]

  have hbottom (R : ℝ) (hR : 0 < R) :
      ‖∫ x : ℝ in -R..R, F (x : ℂ)‖ ≤ 4 * M / R := by
    have hrect :
        DifferentiableOn ℂ F
          ([[(-R : ℂ).re, ((R : ℂ) + (R : ℂ) * I).re]] ×ℂ
            [[(-R : ℂ).im, ((R : ℂ) + (R : ℂ) * I).im]]) := by
      apply hF.differentiableOn.mono
      intro z hz
      change
        z.re ∈ Set.uIcc (-R : ℂ).re ((R : ℂ) + (R : ℂ) * I).re ∧
          z.im ∈ Set.uIcc (-R : ℂ).im ((R : ℂ) + (R : ℂ) * I).im at hz
      have him : z.im ∈ Set.uIcc 0 R := by
        simpa using hz.2
      rw [Set.uIcc_of_le hR.le] at him
      exact him.1

    have hboundary :
        (∫ x : ℝ in -R..R, F (x : ℂ)) -
            (∫ x : ℝ in -R..R, F ((x : ℂ) + (R : ℂ) * I)) +
            I • (∫ y : ℝ in 0..R, F ((R : ℂ) + (y : ℂ) * I)) -
            I • (∫ y : ℝ in 0..R, F ((-R : ℂ) + (y : ℂ) * I)) = 0 := by
      simpa using
        Complex.integral_boundary_rect_eq_zero_of_differentiableOn
          F (-R : ℂ) ((R : ℂ) + (R : ℂ) * I) hrect

    have htop :
        ‖∫ x : ℝ in -R..R, F ((x : ℂ) + (R : ℂ) * I)‖ ≤
          (M / R ^ 2) * (2 * R) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -R) (b := R) (C := M / R ^ 2)
        (f := fun x : ℝ => F ((x : ℂ) + (R : ℂ) * I)) (by
          intro x hx
          apply hedge hR
          · simpa using hR.le
          · have hi :=
              Complex.abs_im_le_norm ((x : ℂ) + (R : ℂ) * I)
            simpa [abs_of_pos hR] using hi)
      have habs : |R - -R| = 2 * R := by
        rw [abs_of_nonneg (by linarith)]
        ring
      rw [habs] at h
      exact h

    have hright :
        ‖∫ y : ℝ in 0..R, F ((R : ℂ) + (y : ℂ) * I)‖ ≤
          (M / R ^ 2) * R := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := R) (C := M / R ^ 2)
        (f := fun y : ℝ => F ((R : ℂ) + (y : ℂ) * I)) (by
          intro y hy
          rw [Set.uIoc_of_le hR.le] at hy
          apply hedge hR
          · simpa using hy.1.le
          · have hre :=
              Complex.abs_re_le_norm ((R : ℂ) + (y : ℂ) * I)
            simpa [abs_of_pos hR] using hre)
      simpa [abs_of_pos hR] using h

    have hleft :
        ‖∫ y : ℝ in 0..R, F ((-R : ℂ) + (y : ℂ) * I)‖ ≤
          (M / R ^ 2) * R := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := R) (C := M / R ^ 2)
        (f := fun y : ℝ => F ((-R : ℂ) + (y : ℂ) * I)) (by
          intro y hy
          rw [Set.uIoc_of_le hR.le] at hy
          apply hedge hR
          · simpa using hy.1.le
          · have hre :=
              Complex.abs_re_le_norm ((-R : ℂ) + (y : ℂ) * I)
            simpa [abs_of_pos hR] using hre)
      simpa [abs_of_pos hR] using h

    have hidentity :
        (∫ x : ℝ in -R..R, F (x : ℂ)) =
          (∫ x : ℝ in -R..R, F ((x : ℂ) + (R : ℂ) * I)) -
            I • (∫ y : ℝ in 0..R, F ((R : ℂ) + (y : ℂ) * I)) +
            I • (∫ y : ℝ in 0..R, F ((-R : ℂ) + (y : ℂ) * I)) := by
      linear_combination hboundary

    have hright' :
        ‖I • (∫ y : ℝ in 0..R, F ((R : ℂ) + (y : ℂ) * I))‖ ≤
          (M / R ^ 2) * R := by
      simpa only [norm_smul, Complex.norm_I, one_mul] using hright
    have hleft' :
        ‖I • (∫ y : ℝ in 0..R, F ((-R : ℂ) + (y : ℂ) * I))‖ ≤
          (M / R ^ 2) * R := by
      simpa only [norm_smul, Complex.norm_I, one_mul] using hleft

    rw [hidentity]
    calc
      ‖(∫ x : ℝ in -R..R, F ((x : ℂ) + (R : ℂ) * I)) -
          I • (∫ y : ℝ in 0..R, F ((R : ℂ) + (y : ℂ) * I)) +
          I • (∫ y : ℝ in 0..R, F ((-R : ℂ) + (y : ℂ) * I))‖
          ≤
          (‖∫ x : ℝ in -R..R, F ((x : ℂ) + (R : ℂ) * I)‖ +
            ‖I • (∫ y : ℝ in 0..R, F ((R : ℂ) + (y : ℂ) * I))‖) +
            ‖I • (∫ y : ℝ in 0..R, F ((-R : ℂ) + (y : ℂ) * I))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (M / R ^ 2) * (2 * R) +
          (M / R ^ 2) * R + (M / R ^ 2) * R :=
        add_le_add (add_le_add htop hright') hleft'
      _ = 4 * M / R := by
        field_simp
        ring

  have hline :
      Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, F (x : ℂ))
        atTop (𝓝 (∫ x : ℝ, F (x : ℂ))) :=
    intervalIntegral_tendsto_integral hint
      tendsto_neg_atTop_atBot tendsto_id

  have hbound :
      Tendsto (fun R : ℝ => 4 * M / R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.const_mul (4 * M))

  have hzero :
      Tendsto (fun R : ℝ => ‖∫ x : ℝ in -R..R, F (x : ℂ)‖)
        atTop (𝓝 0) := by
    apply squeeze_zero'
      (Filter.Eventually.of_forall (fun R => norm_nonneg _))
      _ hbound
    exact Filter.eventually_atTop.2
      ⟨1, fun R hR => hbottom R (by linarith)⟩

  have hnorm : ‖∫ x : ℝ, F (x : ℂ)‖ = 0 :=
    tendsto_nhds_unique hline.norm hzero
  exact norm_eq_zero.mp hnorm

end RadialPower.ProjectedLinear
