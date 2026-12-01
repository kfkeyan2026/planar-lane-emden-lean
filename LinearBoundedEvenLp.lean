import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace RadialPower.ProjectedLinear

open MeasureTheory Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X]

/-- A quantitative estimate valid without any finite-measure hypothesis. -/
theorem bounded_eLpNorm_even_le
    (μ : Measure X) (f : X → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    eLpNorm f (↑(2 * n) : ℝ≥0∞) μ ≤
      (ENNReal.ofReal (C + 1) ^ (2 * n - 2) *
        eLpNorm f 2 μ ^ (2 : ℝ)) ^ (1 / (↑(2 * n) : ℝ)) := by
  have hp : 0 < 2 * n := by omega
  have hr : 0 ≤ 1 / (↑(2 * n) : ℝ) := by positivity
  have hsplit : 2 * n - 2 + 2 = 2 * n := by omega
  have hint :
      (∫⁻ x, ‖f x‖ₑ ^ (2 * n) ∂μ) ≤
        ENNReal.ofReal (C + 1) ^ (2 * n - 2) *
          (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) := by
    calc
      (∫⁻ x, ‖f x‖ₑ ^ (2 * n) ∂μ) ≤
          ∫⁻ x, ENNReal.ofReal (C + 1) ^ (2 * n - 2) *
            ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hbound] with x hx
        have hx' : ‖f x‖ₑ ≤ ENNReal.ofReal (C + 1) := by
          rw [← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          linarith
        calc
          ‖f x‖ₑ ^ (2 * n) =
              ‖f x‖ₑ ^ (2 * n - 2) * ‖f x‖ₑ ^ (2 : ℕ) := by
            rw [← pow_add, hsplit]
          _ ≤ ENNReal.ofReal (C + 1) ^ (2 * n - 2) *
              ‖f x‖ₑ ^ (2 : ℕ) :=
            mul_le_mul (pow_le_pow_left' hx' (2 * n - 2)) le_rfl
              (by positivity) (by positivity)
      _ = ENNReal.ofReal (C + 1) ^ (2 * n - 2) *
          (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
  have htwo :
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) =
        eLpNorm f 2 μ ^ (2 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    simpa using
      (lintegral_rpow_enorm_eq_rpow_eLpNorm'
        (f := f) (μ := μ) (q := (2 : ℝ)) (by norm_num))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by exact_mod_cast hp.ne') (ENNReal.natCast_ne_top _)]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow
  · simpa only [htwo] using hint
  · exact hr

/-- Uniformly bounded errors converging in L² converge in every L^{2n}. -/
theorem tendsto_eLpNorm_even_of_bounded
    (μ : Measure X) (u : ℕ → X → ℝ)
    (n : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ k, ∀ᵐ x ∂μ, ‖u k x‖ ≤ C)
    (ht : Tendsto (fun k => eLpNorm (u k) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (u k) (↑(2 * n) : ℝ≥0∞) μ)
      atTop (𝓝 0) := by
  have hp : 0 < 2 * n := by omega
  have hr : 0 < 1 / (↑(2 * n) : ℝ) := by positivity
  let A : ℝ≥0∞ := ENNReal.ofReal (C + 1) ^ (2 * n - 2)
  have hA : A ≠ ∞ := by
    dsimp [A]
    finiteness
  have hcont :
      Continuous (fun t : ℝ≥0∞ =>
        (A * t ^ (2 : ℝ)) ^ (1 / (↑(2 * n) : ℝ))) := by
    fun_prop (disch := finiteness)
  have hu :
      Tendsto
        (fun k =>
          (A * eLpNorm (u k) 2 μ ^ (2 : ℝ)) ^
            (1 / (↑(2 * n) : ℝ)))
        atTop (𝓝 0) := by
    have h := hcont.continuousAt.tendsto.comp ht
    simpa only [Function.comp_def,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_zero, ENNReal.zero_rpow_of_pos hr] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hu
    (fun _ => zero_le)
    (fun k => by
      simpa only [A] using
        bounded_eLpNorm_even_le μ (u k) n hn C hC (hbound k))

end RadialPower.ProjectedLinear
