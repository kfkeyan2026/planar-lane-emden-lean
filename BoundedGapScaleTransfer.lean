import BoundedGapLeadingRates
import BoundedGapRadialRegularity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open RadialShooting
namespace RadialPower.BoundedGap
open Matching ProjectionCell ProjectedLinear

/-- Exact exponential-scale representation under the actual matching and
radial errors. Its hypotheses are discharged by the chosen family. -/
theorem signed_gap_scale_transfer {p θ Θ Φ ell L Cf Cr : ℝ}
    (hp : 0 < p) (hΘ : 0 ≤ Θ) (hθ : |θ| ≤ Θ) (hlarge : 2 * Θ ≤ p)
    (hmatch : |ell - (2 * Real.pi * Φ + radialLambda (1 + θ / p))| ≤ Cf / p)
    (hrad : |radialLambda (1 + θ / p) - L| ≤ Cr * Θ / p) :
    ∃ e : ℝ, |e| ≤ (Cf + Cr * Θ + Θ ^ 2 / 8) / p ∧
      Real.exp (-(p * concentrationRate (1 + θ / p) + ell)) =
        Real.exp (-p / 4) * Real.exp (-2 * Real.pi * Φ - L - θ / 8 + e) := by
  let κ := 1 + θ / p
  let e := -(p * concentrationRate κ - p / 4 - θ / 8) -
    (ell - (2 * Real.pi * Φ + L))
  have hrates := signed_gap_leading_rates hp hΘ hθ hlarge
  have hell : |ell - (2 * Real.pi * Φ + L)| ≤ (Cf + Cr * Θ) / p := by
    calc
      |ell - (2 * Real.pi * Φ + L)| =
          |(ell - (2 * Real.pi * Φ + radialLambda κ)) + (radialLambda κ - L)| := by
            congr 1
            ring
      _ ≤ |ell - (2 * Real.pi * Φ + radialLambda κ)| + |radialLambda κ - L| :=
        abs_add_le _ _
      _ ≤ Cf / p + Cr * Θ / p := add_le_add hmatch hrad
      _ = _ := by ring
  refine ⟨e, ?_, ?_⟩
  · calc
      |e| ≤ |p * concentrationRate κ - p / 4 - θ / 8| +
          |ell - (2 * Real.pi * Φ + L)| := by
            simpa only [e, sub_eq_add_neg, abs_neg] using
              abs_add_le (-(p * concentrationRate κ - p / 4 - θ / 8))
                (-(ell - (2 * Real.pi * Φ + L)))
      _ ≤ Θ ^ 2 / (8 * p) + (Cf + Cr * Θ) / p :=
        add_le_add hrates.2.2.1 hell
      _ = (Cf + Cr * Θ + Θ ^ 2 / 8) / p := by ring
  · rw [← Real.exp_add]
    congr 1
    dsimp [e, κ]
    ring

end RadialPower.BoundedGap
