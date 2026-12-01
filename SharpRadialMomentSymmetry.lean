import LinearTranslationGramMatrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set MeasureTheory

namespace RadialPower.SharpInverse

open LinearInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem radial_coordinate_moment (a : ℝ → ℝ) (i j : Fin 2) :
    (∫ x : E, a ‖x‖ * x i * x j) =
      if i = j then (∫ x : E, a ‖x‖ * (x 0)^2) else 0 := by
  have h01 : (∫ x : E, a ‖x‖ * x 0 * x 1) = 0 := by
    have he := MeasureTheory.integral_comp gramCoordinateReflection
      (fun x : E => a ‖x‖ * x 0 * x 1)
    have ho (x : E) :
        a ‖gramCoordinateReflection x‖ *
            (gramCoordinateReflection x) 0 *
            (gramCoordinateReflection x) 1 =
          -(a ‖x‖ * x 0 * x 1) := by
      simp only [gramCoordinateReflection.norm_map,
        (gramCoordinateReflection_values x).1,
        (gramCoordinateReflection_values x).2]
      ring
    simp_rw [ho] at he
    rw [integral_neg] at he
    linarith
  have h00 :
      (∫ x : E, a ‖x‖ * x 0 * x 0) =
        (∫ x : E, a ‖x‖ * (x 0)^2) := by
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have h11 :
      (∫ x : E, a ‖x‖ * x 1 * x 1) =
        (∫ x : E, a ‖x‖ * (x 0)^2) := by
    have he := MeasureTheory.integral_comp gramCoordinateSwap
      (fun x : E => a ‖x‖ * x 0 * x 0)
    have ho (x : E) :
        a ‖gramCoordinateSwap x‖ *
            (gramCoordinateSwap x) 0 *
            (gramCoordinateSwap x) 0 =
          a ‖x‖ * x 1 * x 1 := by
      simp only [gramCoordinateSwap.norm_map,
        (gramCoordinateSwap_values x).1]
    simp_rw [ho] at he
    exact he.trans h00
  fin_cases i <;> fin_cases j
  · simp only [ite_true]
    exact h00
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.zero_ne_one, ite_false]
    exact h01
  · change (∫ x : E, a ‖x‖ * x 1 * x 0) = 0
    calc
      (∫ x : E, a ‖x‖ * x 1 * x 0) =
          (∫ x : E, a ‖x‖ * x 0 * x 1) := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = 0 := h01
  · simp only [ite_true]
    exact h11

end RadialPower.SharpInverse
