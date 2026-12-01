import Mathlib

noncomputable section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace RadialPower.TubeModulation

theorem column_scaled_entry_error
    {ι : Type*} [DecidableEq ι]
    (A : ι → ι → ℝ) (δ₀ δ : ι → ℝ)
    {p g e R q G : ℝ}
    (hp : 0 < p) (hδ₀ : ∀ ν, 0 < δ₀ ν) (hδ : ∀ μ, 0 < δ μ)
    (he : 0 ≤ e) (hq : 0 ≤ q) (hG : 0 ≤ G)
    (habs : |g| ≤ G)
    (hratio : ∀ μ ν, δ₀ ν / δ μ ≤ R)
    (hclose : ∀ μ, |δ₀ μ / δ μ - 1| ≤ q)
    (hA : ∀ μ ν, |p * δ μ * A μ ν + (if μ = ν then g else 0)| ≤ e) :
    ∀ μ ν, |p * δ₀ ν * A μ ν + (if μ = ν then g else 0)| ≤ R * e + q * G := by
  intro μ ν
  have hprod : p * δ μ ≠ 0 :=
    mul_ne_zero (ne_of_gt hp) (ne_of_gt (hδ μ))
  have hδne : δ μ ≠ 0 := by
    intro hz
    apply hprod
    rw [hz, mul_zero]
  let r : ℝ := δ₀ ν / δ μ
  let D : ℝ := if μ = ν then g else 0
  have hr : 0 ≤ r :=
    div_nonneg (le_of_lt (hδ₀ ν)) (le_of_lt (hδ μ))
  have hrR : r ≤ R := hratio μ ν
  have hfirst : |r * (p * δ μ * A μ ν + D)| ≤ R * e := by
    calc
      |r * (p * δ μ * A μ ν + D)|
          = r * |p * δ μ * A μ ν + D| := by
              rw [abs_mul, abs_of_nonneg hr]
      _ ≤ r * e := mul_le_mul_of_nonneg_left (hA μ ν) hr
      _ ≤ R * e := mul_le_mul_of_nonneg_right hrR he
  have hsecond : |(1 - r) * D| ≤ q * G := by
    by_cases h : μ = ν
    · subst ν
      have hrc : |1 - r| ≤ q := by
        change |1 - δ₀ μ / δ μ| ≤ q
        rw [abs_sub_comm]
        exact hclose μ
      calc
        |(1 - r) * D| = |1 - r| * |g| := by
          simp only [abs_mul, D, if_pos rfl]
        _ ≤ q * G := mul_le_mul hrc habs (abs_nonneg g) hq
    · simpa only [D, if_neg h, mul_zero, abs_zero] using
        (mul_nonneg hq hG)
  have hscale :
      p * δ₀ ν * A μ ν + (if μ = ν then g else 0) =
        r * (p * δ μ * A μ ν + D) + (1 - r) * D := by
    dsimp [r, D]
    field_simp [hδne]; ring
  rw [hscale]
  exact le_trans (abs_add_le _ _) (add_le_add hfirst hsecond)

end RadialPower.TubeModulation
