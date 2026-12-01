import Mathlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace RadialPower.ProjectedLinear

theorem weighted_mass_decay {p H e b W : ℕ → ℝ} {C M D : ℝ}
    (hp : ∀ n, 0 < p n)
    (hbound : ∀ n, |W n| ≤ C * (H n + M * e n) + D * b n / p n)
    (hH : Tendsto (fun n => p n * H n) atTop (𝓝 0))
    (he : Tendsto (fun n => p n * e n) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => p n * W n) atTop (𝓝 0) := by
  have hmajor :
      ∀ n, ‖p n * W n‖ ≤
        C * (p n * H n + M * (p n * e n)) + D * b n := by
    intro n
    calc
      ‖p n * W n‖ = p n * |W n| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp n)]
      _ ≤ p n * (C * (H n + M * e n) + D * b n / p n) :=
        mul_le_mul_of_nonneg_left (hbound n) (le_of_lt (hp n))
      _ = C * (p n * H n + M * (p n * e n)) + D * b n := by
        field_simp [ne_of_gt (hp n)]
  have hlim :
      Tendsto
        (fun n => C * (p n * H n + M * (p n * e n)) + D * b n)
        atTop (𝓝 0) := by
    simpa using ((hH.add (he.const_mul M)).const_mul C).add (hb.const_mul D)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg (p n * W n)) hmajor hlim

end RadialPower.ProjectedLinear
