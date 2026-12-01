import LinearCircleConjugateEven
import LinearUpperHalfIntegralZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.ProjectedLinear

/-- Genuine even-exponent conjugate estimates on the real line for decaying
upper-half-plane analytic data. The constant depends only on the exponent;
the vanishing complex integral is derived from Cauchy-Goursat and decay. -/
theorem realLine_im_even_pow_uniform (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ),
      AnalyticOnNhd ℂ F {z : ℂ | 0 ≤ z.im} →
      Integrable (fun x : ℝ => ‖F (x : ℂ)‖ ^ (2*n)) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : ℂ, 0 ≤ z.im → ‖z‖^2 * ‖F z‖^(2*n) ≤ M) →
      (∫ x : ℝ, (F (x : ℂ)).im ^ (2*n)) ≤
        C*(∫ x : ℝ, (F (x : ℂ)).re ^ (2*n)) := by
  obtain ⟨C,hC,hpoint⟩ := complex_even_power_coercivity n hn
  refine ⟨C,hC,?_⟩
  intro F hF hint M hM hdecay
  have hc : Continuous (fun x : ℝ => F (x : ℂ)) :=
    hF.continuousOn.comp_continuous Complex.continuous_ofReal (fun x => by simp)
  have hpow : Integrable (fun x : ℝ => F (x : ℂ)^(2*n)) :=
    hint.mono' (hc.pow _).aestronglyMeasurable
      (Eventually.of_forall (fun x => by simp only [norm_pow]; exact le_rfl))
  have hzero : (∫ x : ℝ, F (x : ℂ)^(2*n)) = 0 :=
    upper_half_integral_eq_zero (F := fun z => F z^(2*n)) (hF.pow _) hpow hM (by
      intro z hz
      simpa only [norm_pow] using hdecay z hz)
  have hA : Integrable (fun x : ℝ => (F (x : ℂ)).re^(2*n)) := by
    apply hint.mono' ((Complex.continuous_re.comp hc).pow _).aestronglyMeasurable
    filter_upwards [] with x
    change ‖(F (x : ℂ)).re^(2*n)‖ ≤ ‖F (x : ℂ)‖^(2*n)
    simp only [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hB : Integrable (fun x : ℝ => (F (x : ℂ)).im^(2*n)) := by
    apply hint.mono' ((Complex.continuous_im.comp hc).pow _).aestronglyMeasurable
    filter_upwards [] with x
    change ‖(F (x : ℂ)).im^(2*n)‖ ≤ ‖F (x : ℂ)‖^(2*n)
    simp only [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _
  have hP : Integrable (fun x : ℝ => (F (x : ℂ)^(2*n)).re) := by
    apply hint.mono' (Complex.continuous_re.comp (hc.pow _)).aestronglyMeasurable
    filter_upwards [] with x
    change ‖(F (x : ℂ)^(2*n)).re‖ ≤ ‖F (x : ℂ)‖^(2*n)
    simpa only [Real.norm_eq_abs,norm_pow] using Complex.abs_re_le_norm (F (x : ℂ)^(2*n))
  have hre : (∫ x : ℝ, (F (x : ℂ)^(2*n)).re) = 0 := by
    have hh := Complex.reCLM.integral_comp_comm hpow
    change (∫ x : ℝ, (F (x : ℂ)^(2*n)).re) = (∫ x : ℝ, F (x : ℂ)^(2*n)).re at hh
    simpa only [hzero,Complex.zero_re] using hh
  have hb := integral_mono hB ((hA.const_mul C).add (hP.const_mul (2*(-1:ℝ)^n)))
    (fun x => hpoint (F (x : ℂ)))
  simp only [Pi.add_def] at hb
  rw [integral_add (hA.const_mul C) (hP.const_mul (2*(-1:ℝ)^n)),
    integral_const_mul,integral_const_mul,hre,mul_zero,add_zero] at hb
  exact hb

end RadialPower.ProjectedLinear
