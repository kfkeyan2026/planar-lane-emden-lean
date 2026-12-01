import MatchingInterval
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace RadialPower

/-- Explicit weight and small-error exponents from any strictly positive mass
margin. Their constraints are proved, rather than required as new data. -/
theorem construction_exponents_valid {m : ℝ} (hm : 2 < m) :
    let σ := min 1 ((m - 2) / 4)
    let η := min (1 / 2 : ℝ) ((m - 2 - σ) / 2)
    2 + σ < m ∧ 0 < σ ∧ σ ≤ 2 ∧
      0 < η ∧ η < 1 ∧ η ≤ m - 2 - σ := by
  dsimp only
  let σ := min 1 ((m - 2) / 4)
  let η := min (1 / 2 : ℝ) ((m - 2 - σ) / 2)
  change 2 + σ < m ∧ 0 < σ ∧ σ ≤ 2 ∧
    0 < η ∧ η < 1 ∧ η ≤ m - 2 - σ
  have hσ : 0 < σ := lt_min (by norm_num) (by linarith)
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσm : σ ≤ (m - 2) / 4 := min_le_right _ _
  have hmargin : 0 < m - 2 - σ := by linarith
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hηhalf : η ≤ (1 / 2 : ℝ) := min_le_left _ _
  have hηm : η ≤ (m - 2 - σ) / 2 := min_le_right _ _
  exact ⟨by linarith, hσ, by linarith, hη, by linarith, by linarith⟩

/-- Every positive compact ratio interval supplies all matching and decay
parameters needed by the construction. No shooting interval or auxiliary
exponent is an assumption of this selection theorem. -/
theorem construction_parameter_selection {k₀ k₁ : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) :
    ∃ m l u σ η : ℝ,
      ExpansionParameterInterval k₀ k₁ m l u ∧
      2 < m ∧ 2 + σ < m ∧ 0 < σ ∧ σ ≤ 2 ∧
      0 < η ∧ η < 1 ∧ η ≤ m - 2 - σ := by
  obtain ⟨m, l, u, hm, hJ⟩ := Matching.matching_parameter_interval_exists hk₀ hk
  refine ⟨m, l, u, min 1 ((m - 2) / 4),
    min (1 / 2 : ℝ) ((m - 2 - min 1 ((m - 2) / 4)) / 2), hJ, hm, ?_⟩
  exact construction_exponents_valid hm

end RadialPower
