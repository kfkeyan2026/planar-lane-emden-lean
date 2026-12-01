import ConstructionOriginalQuantifiers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
open Matching ProjectionCell ProjectedLinear

/-- The ratio of the harmonic-mean exponent to the first exponent. -/
def endpointExponentRatio (κ : ℝ) : ℝ := 2*κ/(1+κ)

/-- The manuscript's harmonic-mean exponent when q = κp. -/
def endpointExponent (p κ : ℝ) : ℝ := endpointExponentRatio κ*p

theorem endpointExponentRatio_bounds {κ : ℝ} (hκ : 0 < κ) :
    0 < endpointExponentRatio κ ∧ endpointExponentRatio κ ≤ 2 := by
  unfold endpointExponentRatio
  have hd : 0 < 1+κ := by positivity
  exact ⟨by positivity, (div_le_iff₀ hd).mpr (by linarith)⟩

theorem endpointExponent_eq {p κ : ℝ} (hp : 0 < p) (hκ : 0 < κ) :
    endpointExponent p κ = 2*p*(κ*p)/(p+κ*p) := by
  unfold endpointExponent endpointExponentRatio
  have hd : p+κ*p ≠ 0 := ne_of_gt (by positivity)
  field_simp

theorem endpointExponent_eq_four_rate (p κ : ℝ) :
    endpointExponent p κ = 4*p*concentrationRate κ := by
  unfold endpointExponent endpointExponentRatio concentrationRate
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem endpointExponentRatio_radialB {κ : ℝ} (hκ : 0 < κ) :
    endpointExponentRatio κ*radialB κ = 4 := by
  rw [(canonical_masses_closed_form hκ).2]
  unfold endpointExponentRatio
  field_simp
  ring

theorem endpoint_outer_normalization {κ : ℝ} (hκ : 0 < κ) :
    endpointExponentRatio κ*canonicalOuterCoefficientU κ =
      8*Real.pi*Real.exp (1/(1+κ)) ∧
    endpointExponentRatio κ*canonicalOuterCoefficientV κ =
      8*Real.pi*Real.exp (κ/(1+κ)) := by
  have h := endpointExponentRatio_radialB hκ
  constructor
  · unfold canonicalOuterCoefficientU
    calc
      _ = 2*Real.pi*(endpointExponentRatio κ*radialB κ)*
          Real.exp (1/(1+κ)) := by ring
      _ = _ := by rw [h]; ring
  · unfold canonicalOuterCoefficientV
    calc
      _ = 2*Real.pi*(endpointExponentRatio κ*radialB κ)*
          Real.exp (κ/(1+κ)) := by ring
      _ = _ := by rw [h]; ring

theorem endpoint_scale_error {p κ ell : ℝ} (hp : 0 < p) (hκ : 0 < κ) :
    |Real.log (1/Real.exp (-(p*concentrationRate κ+ell)))/endpointExponent p κ-1/4|
      = |ell|/endpointExponent p κ := by
  have hE : 0 < endpointExponent p κ :=
    mul_pos (endpointExponentRatio_bounds hκ).1 hp
  rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hcalc : (p*concentrationRate κ+ell)/endpointExponent p κ-1/4 =
      ell/endpointExponent p κ := by
    rw [endpointExponent_eq_four_rate]
    have hrate : 0 < concentrationRate κ := by unfold concentrationRate; positivity
    field_simp
    ring
  rw [hcalc, abs_div, abs_of_pos hE]

end RadialPower.ReducedEquations
