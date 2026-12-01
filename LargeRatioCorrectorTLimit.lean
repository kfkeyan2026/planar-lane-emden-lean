import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 10000000

noncomputable section

open Filter
open scoped Topology

namespace RadialShooting.LargeRatioCorrector

theorem matching_shape_limit_from_normalized_rows
    {b D Lam T J : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : Tendsto b atTop (𝓝 2))
    (hD : Tendsto D atTop (𝓝 c))
    (hL : Tendsto (fun k => Lam k/k) atTop (𝓝 (1/2)))
    (hJ : Tendsto (fun k => J k/k) atTop (𝓝 0))
    (hid : ∀ᶠ k : ℝ in atTop,
      b k * Lam k + (D k/b k)*T k=J k) :
    Tendsto (fun k => T k/k) atTop (𝓝 (-2/c)) := by
  have hbne : ∀ᶠ k : ℝ in atTop, b k ≠ 0 :=
    hb.eventually (eventually_ne_nhds (by norm_num))
  have hDne : ∀ᶠ k : ℝ in atTop, D k ≠ 0 :=
    hD.eventually (eventually_ne_nhds hc.ne')
  have hval :
      (2 / c) * (0 - 2 * (1 / 2 : ℝ)) = -2 / c := by
    ring
  have hlim :
      Tendsto
        (fun k => (b k / D k) * (J k / k - b k * (Lam k / k)))
        atTop (𝓝 (-2 / c)) := by
    rw [← hval]
    exact (hb.div hD hc.ne').mul (hJ.sub (hb.mul hL))
  apply hlim.congr'
  filter_upwards [hbne, hDne, eventually_ge_atTop (1 : ℝ), hid]
    with k hbk hDk hk hrow
  have hkne : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
  symm
  linear_combination
    (norm := (field_simp [hbk, hDk, hkne]; ring))
    (b k / (D k * k)) * hrow

end RadialShooting.LargeRatioCorrector
