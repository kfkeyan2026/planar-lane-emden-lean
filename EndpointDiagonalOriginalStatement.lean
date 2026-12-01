import EndpointExhaustionOriginalStatement
import EndpointDiagonalFamily
import EndpointDiagonalConsequences
import EndpointDiagonalOuterConsequences

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace
namespace RadialPower.ReducedEquations
open Matching Geometric MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The explicit endpoint conclusions for the same prescribed-ratio datum.
The supply itself retains positivity, the original PDE, actual maxima and
scales, all three exhaustion limits and both prescribed exponent bounds. -/
def OriginalEndpointDiagonalConclusions {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x} {ξstar : Fin N → E}
    {κ lowerP lowerQ : ℕ → ℝ}
    (F : EndpointDiagonalSupply hΩ hb hg ξstar κ lowerP lowerQ) : Prop :=
  (∀ n, endpointExponent (F.p n) (κ n) =
    2*F.p n*(κ n*F.p n)/(F.p n+κ n*F.p n)) ∧
  Tendsto (fun n => endpointExponent (F.p n) (κ n)) atTop atTop ∧
  (Tendsto κ atTop atTop →
    (∀ i, Tendsto (fun n => (F.data n).U ((F.data n).peakU i)) atTop (𝓝 1) ∧
      Tendsto (fun n => (F.data n).V ((F.data n).peakV i)) atTop (𝓝 (Real.exp 1))) ∧
    ∀ r > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      EndpointFixedOuterAccuracy hΩ hb hg (F.data n) ξstar 1 (Real.exp 1) r ε) ∧
  (Tendsto κ atTop (𝓝 0) →
    (∀ i, Tendsto (fun n => (F.data n).U ((F.data n).peakU i)) atTop (𝓝 (Real.exp 1)) ∧
      Tendsto (fun n => (F.data n).V ((F.data n).peakV i)) atTop (𝓝 1)) ∧
    ∀ r > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      EndpointFixedOuterAccuracy hΩ hb hg (F.data n) ξstar (Real.exp 1) 1 r ε) ∧
  Tendsto (fun n => endpointExponent (F.p n) (κ n) *
    (∫ x in Ω, ⟪DeGiorgi.smoothGradField (F.data n).U x,
      DeGiorgi.smoothGradField (F.data n).V x⟫_ℝ)) atTop
    (𝓝 (8*Real.pi*Real.exp 1*(N : ℝ))) ∧
  Tendsto (fun n => endpointExponent (F.p n) (κ n) *
    (∫ x in Ω, (F.data n).V x^(F.p n+1))) atTop
    (𝓝 (8*Real.pi*Real.exp 1*(N : ℝ))) ∧
  Tendsto (fun n => endpointExponent (F.p n) (κ n) *
    (∫ x in Ω, (F.data n).U x^(κ n*F.p n+1))) atTop
    (𝓝 (8*Real.pi*Real.exp 1*(N : ℝ)))

/-- Original prescribed-ratio corollary. Exponent sizes are chosen after
the positive ratio sequence and both arbitrary lower bounds. -/
theorem original_endpoint_diagonal {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hconn : IsPreconnected Ω)
    {ξstar : Fin N → E} (had : ξstar ∈ admissibleConfigurations N Ω)
    (L : (Fin N → E) ≃L[ℝ] (Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar = 0)
    (κ lowerP lowerQ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) :
    ∃ F : EndpointDiagonalSupply hΩ hb hg ξstar κ lowerP lowerQ,
      OriginalEndpointDiagonalConclusions F := by
  obtain ⟨A⟩ := original_endpoint_exhaustion hΩ hb hg hconn had L hHess hcrit
  obtain ⟨F⟩ := A.prescribed_diagonal κ lowerP lowerQ hκ
  have hstar : ∀ i, ξstar i ∈ Ω := had.1
  refine ⟨F, F.harmonic_exponent_identity, F.harmonic_exponent_tendsto, ?_, ?_,
    F.cross_energy hstar, (F.nonlinear_energies hstar).1, (F.nonlinear_energies hstar).2⟩
  · intro hlim
    exact ⟨F.peaks_ratio_atTop hlim, F.outer_ratio_atTop hstar hlim⟩
  · intro hlim
    exact ⟨F.peaks_ratio_zero hlim, F.outer_ratio_zero hstar hlim⟩

end RadialPower.ReducedEquations
