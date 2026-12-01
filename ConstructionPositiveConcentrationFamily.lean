import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false

noncomputable section
open Set

namespace RadialPower.CenterSelection
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Positive concentrating solutions without any matching, cutoff, or
auxiliary exponent in the type. All statements concern the same functions
and the same moving centers. -/
structure PositiveConcentrationFamily {N : ℕ} (Ω : Set E)
    (k₀ k₁ : ℝ) (ξstar : Fin N → E) where
  P : ℝ
  hP : 0 < P
  U : ℝ → Icc k₀ k₁ → E → ℝ
  V : ℝ → Icc k₀ k₁ → E → ℝ
  centers : ℝ → Icc k₀ k₁ → Fin N → E
  regularity : ∀ p, P ≤ p → ∀ κ,
    ContDiffOn ℝ 2 (U p κ) Ω ∧ ContDiffOn ℝ 2 (V p κ) Ω ∧
      ContinuousOn (U p κ) (closure Ω) ∧ ContinuousOn (V p κ) (closure Ω)
  positive : ∀ p, P ≤ p → ∀ κ, ∀ x ∈ Ω, 0 < U p κ x ∧ 0 < V p κ x
  zeroBC : ∀ p, P ≤ p → ∀ κ, ∀ x ∈ frontier Ω, U p κ x = 0 ∧ V p κ x = 0
  equations : ∀ p, P ≤ p → ∀ κ, ∀ x ∈ Ω,
    -Laplacian.laplacian (U p κ) x = (V p κ x) ^ p ∧
      -Laplacian.laplacian (V p κ) x = (U p κ x) ^ ((κ : ℝ) * p)
  centers_inside : ∀ p, P ≤ p → ∀ κ, ∀ i, centers p κ i ∈ Ω
  centers_tendsto : ∀ ε > 0, ∃ Pε : ℝ, P ≤ Pε ∧
    ∀ p, Pε ≤ p → ∀ κ, ‖centers p κ - ξstar‖ < ε
  center_lower : ∃ b : ℝ, 0 < b ∧
    ∀ p, P ≤ p → ∀ κ, ∀ i, b ≤ U p κ (centers p κ i)
  exterior_decay : ∀ r > 0, ∃ Pr C : ℝ, P ≤ Pr ∧ 0 < C ∧
    ∀ p, Pr ≤ p → ∀ κ, ∀ x ∈ closure Ω,
      (∀ i, r ≤ ‖x - centers p κ i‖) → |U p κ x| ≤ C / p

end RadialPower.CenterSelection
