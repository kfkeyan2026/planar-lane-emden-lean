import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace RadialPower.ReversePohozaev

noncomputable def normalizedPrimitive (p q A B u v : ℝ) : ℝ :=
  p / (p + 1) * (v / B) * (q / A * v ^ p) +
    q / (q + 1) * (u / A) * (p / B * u ^ q)

theorem normalized_primitive_identity {p q A B u v : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hA : 0 < A) (hB : 0 < B)
    (hu : 0 < u) (hv : 0 < v) :
    normalizedPrimitive p q A B u v =
      p * q / (A * B) *
        (u ^ (q + 1) / (q + 1) + v ^ (p + 1) / (p + 1)) := by
  have hp1 : p + 1 ≠ 0 := ne_of_gt (by linarith)
  have hq1 : q + 1 ≠ 0 := ne_of_gt (by linarith)
  unfold normalizedPrimitive
  rw [Real.rpow_add hu, Real.rpow_add hv,
    Real.rpow_one, Real.rpow_one]
  field_simp [hp1, hq1, ne_of_gt hA, ne_of_gt hB]
  ring

theorem normalized_primitive_nonneg_bound {p q A B u v e : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hA : 0 < A) (hB : 0 < B)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (_he : 0 ≤ e)
    (huBound : u / A ≤ 1 + e) (hvBound : v / B ≤ 1 + e) :
    0 ≤ normalizedPrimitive p q A B u v ∧
      normalizedPrimitive p q A B u v ≤
        (1 + e) * (q / A * v ^ p + p / B * u ^ q) := by
  have hp1 : 0 < p + 1 := by linarith
  have hq1 : 0 < q + 1 := by linarith
  have hpRatio : p / (p + 1) ≤ 1 := by
    apply (div_le_iff₀ hp1).2
    linarith
  have hqRatio : q / (q + 1) ≤ 1 := by
    apply (div_le_iff₀ hq1).2
    linarith
  have huRatio : 0 ≤ u / A := div_nonneg hu (le_of_lt hA)
  have hvRatio : 0 ≤ v / B := div_nonneg hv (le_of_lt hB)
  have hvDensity : 0 ≤ q / A * v ^ p := by positivity
  have huDensity : 0 ≤ p / B * u ^ q := by positivity
  have hvCoefficient : p / (p + 1) * (v / B) ≤ 1 + e := by
    calc
      p / (p + 1) * (v / B) ≤ 1 * (v / B) :=
        mul_le_mul_of_nonneg_right hpRatio hvRatio
      _ = v / B := one_mul _
      _ ≤ 1 + e := hvBound
  have huCoefficient : q / (q + 1) * (u / A) ≤ 1 + e := by
    calc
      q / (q + 1) * (u / A) ≤ 1 * (u / A) :=
        mul_le_mul_of_nonneg_right hqRatio huRatio
      _ = u / A := one_mul _
      _ ≤ 1 + e := huBound
  constructor
  · unfold normalizedPrimitive
    positivity
  · unfold normalizedPrimitive
    simpa only [mul_add] using
      add_le_add
        (mul_le_mul_of_nonneg_right hvCoefficient hvDensity)
        (mul_le_mul_of_nonneg_right huCoefficient huDensity)

end RadialPower.ReversePohozaev
