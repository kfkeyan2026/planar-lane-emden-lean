import LinearAngularSignIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory
namespace RadialPower.ProjectedLinear

private theorem sign_pos_mul (a b : ℝ) (ha : 0 < a) : Real.sign (a*b) = Real.sign b := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
  · simp [hb]
  · rw [Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]

theorem angular_dot_sign_eq_phase (z : ℂ) (hz : z ≠ 0) (θ : ℝ) :
    Real.sign (z.re*Real.cos θ+z.im*Real.sin θ) =
      Real.sign (Real.cos (θ-z.arg)) := by
  have h : z.re*Real.cos θ+z.im*Real.sin θ = ‖z‖*Real.cos (θ-z.arg) := by
    rw [Real.cos_sub]
    calc
      _ = (‖z‖*Real.cos z.arg)*Real.cos θ+(‖z‖*Real.sin z.arg)*Real.sin θ := by
        rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      _ = _ := by ring
  rw [h, sign_pos_mul _ _ (norm_pos_iff.mpr hz)]

theorem angular_direction_integrable (z : ℂ) :
    IntervalIntegrable (fun θ => Real.cos θ * Real.sign (z.re*Real.cos θ+z.im*Real.sin θ))
      volume 0 (2*Real.pi) ∧
    IntervalIntegrable (fun θ => Real.sin θ * Real.sign (z.re*Real.cos θ+z.im*Real.sin θ))
      volume 0 (2*Real.pi) := by
  by_cases hz : z = 0
  · simp [hz]
  · simpa only [angular_dot_sign_eq_phase z hz] using
      And.intro (intervalIntegrable_cos_sign z.arg) (intervalIntegrable_sin_sign z.arg)

/-- Genuine signed angular average, including the zero frequency. -/
theorem angular_direction_integrals (z : ℂ) :
    (∫ θ in (0:ℝ)..2*Real.pi, Real.cos θ * Real.sign (z.re*Real.cos θ+z.im*Real.sin θ)) =
      4*z.re/‖z‖ ∧
    (∫ θ in (0:ℝ)..2*Real.pi, Real.sin θ * Real.sign (z.re*Real.cos θ+z.im*Real.sin θ)) =
      4*z.im/‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [angular_dot_sign_eq_phase z hz]
    rw [integral_cos_sign, integral_sin_sign, Complex.cos_arg hz, Complex.sin_arg]
    constructor <;> ring

/-- The accepted conjugation rotates the original vertical slice direction into
(-sin theta,cos theta), so the first weight has the required minus sign. -/
theorem rotated_vertical_direction_integrals (ξ : ℝ × ℝ) :
    (∫ θ in (0:ℝ)..2*Real.pi, (-Real.sin θ) * Real.sign (-ξ.1*Real.sin θ+ξ.2*Real.cos θ)) =
      4*ξ.1/‖(⟨ξ.1,ξ.2⟩ : ℂ)‖ ∧
    (∫ θ in (0:ℝ)..2*Real.pi, Real.cos θ * Real.sign (-ξ.1*Real.sin θ+ξ.2*Real.cos θ)) =
      4*ξ.2/‖(⟨ξ.1,ξ.2⟩ : ℂ)‖ := by
  let z : ℂ := ⟨ξ.2,-ξ.1⟩
  have hn : ‖z‖ = ‖(⟨ξ.1,ξ.2⟩ : ℂ)‖ := by
    have he : z = -Complex.I*(⟨ξ.1,ξ.2⟩ : ℂ) := by
      apply Complex.ext <;> simp [z]
    rw [he, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h := angular_direction_integrals z
  have he : (fun θ => (-Real.sin θ) * Real.sign (-ξ.1*Real.sin θ+ξ.2*Real.cos θ)) =
      fun θ => -(Real.sin θ * Real.sign (z.re*Real.cos θ+z.im*Real.sin θ)) := by
    funext θ
    simp only [z, add_comm, neg_mul]
  constructor
  · rw [he, intervalIntegral.integral_neg, h.2, hn]
    simp only [z]
    ring
  · simpa only [z, hn, add_comm] using h.1

end RadialPower.ProjectedLinear
