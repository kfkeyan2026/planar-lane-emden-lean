import LinearPhysicalGramDomain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set MeasureTheory Metric
noncomputable section
namespace RadialPower.LinearInverse

theorem disjoint_cutoff_product_zero {χ : ℝ → ℝ} {R : ℝ}
    (hcut : ∀ r, R ≤ r → χ r = 0) {ξ ζ : GramPlane}
    (hdis : Disjoint (ball ξ R) (ball ζ R)) (x : GramPlane) :
    χ ‖x-ξ‖ * χ ‖x-ζ‖ = 0 := by
  by_cases hx : x ∈ ball ξ R
  · have hz : x ∉ ball ζ R := fun hz => Set.disjoint_left.mp hdis hx hz
    have hr : R ≤ ‖x-ζ‖ := le_of_not_gt (by simpa only [mem_ball,dist_eq_norm] using hz)
    rw [hcut _ hr,mul_zero]
  · have hr : R ≤ ‖x-ξ‖ := le_of_not_gt (by simpa only [mem_ball,dist_eq_norm] using hx)
    rw [hcut _ hr,zero_mul]

/-- This applies to the literal physical Q at one center and any actual
translation test at the other. Their two cutoff factors force zero. -/
theorem disjoint_physical_weight_test_zero {χ : ℝ → ℝ} {R : ℝ}
    (hcut : ∀ r, R ≤ r → χ r = 0) {ξ ζ : GramPlane}
    (hdis : Disjoint (ball ξ R) (ball ζ R)) (δ : ℝ) (i : Fin 2)
    (T : GramPlane → ℝ) (x : GramPlane) :
    (χ ‖x-ξ‖ * δ⁻¹^2 * Real.exp (RadialShooting.equalProfile ‖δ⁻¹ • (x-ξ)‖) *
      ((δ⁻¹ • (x-ξ)) i/(8+‖δ⁻¹ • (x-ξ)‖^2))) * (χ ‖x-ζ‖ * T x) = 0 := by
  have hh := disjoint_cutoff_product_zero hcut hdis x
  calc
    _ = (χ ‖x-ξ‖*χ ‖x-ζ‖) *
        (δ⁻¹^2 * Real.exp (RadialShooting.equalProfile ‖δ⁻¹ • (x-ξ)‖) *
          ((δ⁻¹ • (x-ξ)) i/(8+‖δ⁻¹ • (x-ξ)‖^2)) * T x) := by ring
    _ = 0 := by rw [hh,zero_mul]

theorem disjoint_physical_weight_test_integral {χ : ℝ → ℝ} {R : ℝ}
    (hcut : ∀ r, R ≤ r → χ r = 0) {ξ ζ : GramPlane}
    (hdis : Disjoint (ball ξ R) (ball ζ R)) (δ : ℝ) (i : Fin 2)
    (T : GramPlane → ℝ) (Ω : Set GramPlane) :
    (∫ x in Ω, (χ ‖x-ξ‖ * δ⁻¹^2 * Real.exp (RadialShooting.equalProfile ‖δ⁻¹ • (x-ξ)‖) *
      ((δ⁻¹ • (x-ξ)) i/(8+‖δ⁻¹ • (x-ξ)‖^2))) * (χ ‖x-ζ‖ * T x)) = 0 := by
  simp only [disjoint_physical_weight_test_zero hcut hdis δ i T,integral_zero]

end RadialPower.LinearInverse
