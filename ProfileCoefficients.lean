import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Algebraic consequences appearing in planar_LE_20261011.tex.
The Pohozaev mass identity and the mass ratio are explicit hypotheses.
This file does not prove that any PDE profile has these properties.
Source labels: eq:ab-intro, eq:constants-intro, eq:finite-scaling-exponents,
and the dilation elimination within prop:linear-inverse.
-/

namespace PlanarCoefficients

theorem masses_from_ratio {a b k : ℝ} (hb : 0 < b) (hk : 0 < k)
    (hmass : a * b = 2 * (a + b)) (hratio : a / b = k) :
    a = 2 * (1 + k) ∧ b = 2 * (1 + k⁻¹) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hab : a = k * b := (div_eq_iff hb0).mp hratio
  have hprod : b * (k * b - 2 * (k + 1)) = 0 := by
    nlinarith [hmass]
  have hlin : k * b = 2 * (k + 1) := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact False.elim (hb0 h)
    · linarith
  constructor
  · linarith
  · apply (mul_left_cancel₀ hk0)
    calc
      k * b = 2 * (k + 1) := hlin
      _ = k * (2 * (1 + k⁻¹)) := by field_simp

theorem selected_masses_gt_two {k : ℝ} (hk : 0 < k) :
    2 < 2 * (1 + k) ∧ 2 < 2 * (1 + k⁻¹) := by
  have hi : 0 < k⁻¹ := inv_pos.mpr hk
  constructor <;> linarith

theorem selected_scale {k : ℝ} (hk : 0 < k) :
    1 / (2 * (1 + k⁻¹)) = k / (2 * (1 + k)) := by
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hs : 1 + k ≠ 0 := ne_of_gt (by linarith : 0 < 1 + k)
  field_simp [hk0, hs]
  ring

theorem peak_product {k : ℝ} (hk : 0 < k) :
    Real.exp (1 / (1 + k)) * Real.exp (k / (1 + k)) = Real.exp 1 := by
  rw [← Real.exp_add]
  congr 1
  have hs : 1 + k ≠ 0 := ne_of_gt (by linarith : 0 < 1 + k)
  field_simp

theorem finite_scaling_identities {p q : ℝ} (h : p * q ≠ 1) :
    2 * (p + 1) / (p * q - 1) + 2 = p * (2 * (q + 1) / (p * q - 1)) ∧
    2 * (q + 1) / (p * q - 1) + 2 = q * (2 * (p + 1) / (p * q - 1)) := by
  have hd : p * q - 1 ≠ 0 := sub_ne_zero.mpr h
  have hd' : q * p - 1 ≠ 0 := by simpa [mul_comm] using hd
  constructor <;> field_simp [hd, hd'] <;> ring

theorem dilation_coefficient_positive {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hmass : a * b = 2 * (a + b)) :
    0 < a * b - a - b := by
  linarith

end PlanarCoefficients

#print axioms PlanarCoefficients.masses_from_ratio
#print axioms PlanarCoefficients.selected_masses_gt_two
#print axioms PlanarCoefficients.selected_scale
#print axioms PlanarCoefficients.peak_product
#print axioms PlanarCoefficients.finite_scaling_identities
#print axioms PlanarCoefficients.dilation_coefficient_positive
