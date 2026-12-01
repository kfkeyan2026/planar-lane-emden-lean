import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.Residual

open MeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def decayMass (a : ℝ) : ℝ :=
  ∫ x : Plane, (1 + ‖x‖) ^ (-a)

theorem integrable_decay (a : ℝ) (ha : 2 < a) :
    Integrable (fun x : Plane => (1 + ‖x‖) ^ (-a)) := by
  apply integrable_one_add_norm
  simpa using ha

theorem decayMass_nonneg (a : ℝ) : 0 ≤ decayMass a := by
  unfold decayMass
  apply integral_nonneg
  intro x
  exact Real.rpow_nonneg (by positivity) _

private theorem scaled_decay_eq (a δ : ℝ) (hδ : 0 < δ) (y : Plane) :
    (1 + ‖y‖ / δ) ^ (-a) =
      (1 + ‖δ⁻¹ • y‖) ^ (-a) := by
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos hδ,
    div_eq_mul_inv, mul_comm]

theorem integrable_scaled_decay (a δ : ℝ) (ξ : Plane)
    (ha : 2 < a) (hδ : 0 < δ) :
    Integrable
      (fun x : Plane => (1 / δ ^ 2) * (1 + ‖x - ξ‖ / δ) ^ (-a)) := by
  have hs :
      Integrable (fun y : Plane => (1 + ‖δ⁻¹ • y‖) ^ (-a)) :=
    (integrable_decay a ha).comp_smul (inv_ne_zero hδ.ne')
  have ht := hs.comp_sub_right ξ
  have hc := ht.const_mul (1 / δ ^ 2)
  exact hc.congr (Filter.Eventually.of_forall fun x => by
    dsimp only
    exact congrArg (fun t : ℝ => (1 / δ ^ 2) * t)
      (scaled_decay_eq a δ hδ (x - ξ)).symm)

theorem integral_scaled_decay (a δ : ℝ) (ξ : Plane)
    (ha : 2 < a) (hδ : 0 < δ) :
    (∫ x : Plane, (1 / δ ^ 2) * (1 + ‖x - ξ‖ / δ) ^ (-a)) =
      decayMass a := by
  have _hi := integrable_scaled_decay a δ ξ ha hδ
  have hscale :
      (∫ y : Plane, (1 + ‖δ⁻¹ • y‖) ^ (-a)) =
        δ ^ 2 * decayMass a := by
    simpa [decayMass, smul_eq_mul] using
      (Measure.integral_comp_inv_smul_of_nonneg
        (μ := (volume : Measure Plane))
        (fun y : Plane => (1 + ‖y‖) ^ (-a)) hδ.le)
  calc
    (∫ x : Plane, (1 / δ ^ 2) * (1 + ‖x - ξ‖ / δ) ^ (-a)) =
        ∫ x : Plane, (1 / δ ^ 2) * (1 + ‖δ⁻¹ • (x - ξ)‖) ^ (-a) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            dsimp only
            exact congrArg (fun t : ℝ => (1 / δ ^ 2) * t)
              (scaled_decay_eq a δ hδ (x - ξ))
    _ = (1 / δ ^ 2) *
        (∫ x : Plane, (1 + ‖δ⁻¹ • (x - ξ)‖) ^ (-a)) := by
          rw [integral_const_mul]
    _ = (1 / δ ^ 2) *
        (∫ y : Plane, (1 + ‖δ⁻¹ • y‖) ^ (-a)) := by
          exact congrArg (fun t : ℝ => (1 / δ ^ 2) * t)
            (integral_sub_right_eq_self
              (μ := (volume : Measure Plane))
              (fun y : Plane => (1 + ‖δ⁻¹ • y‖) ^ (-a)) ξ)
    _ = (1 / δ ^ 2) * (δ ^ 2 * decayMass a) := by
          rw [hscale]
    _ = decayMass a := by
          field_simp

end RadialPower.Residual
