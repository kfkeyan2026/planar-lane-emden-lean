import EndpointExhaustionStageData
import EndpointExhaustionSelection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open Matching Geometric MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original nonquantitative ratio exhaustion. The positive solutions,
their actual core maxima and scales, the normalized closed-domain exterior
jets, and all four uniform bounded-Lipschitz measure limits are constructed
from the original nondegenerate configuration, with no solution premise. -/
theorem original_endpoint_exhaustion {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hconn : IsPreconnected Ω)
    {ξstar : Fin N → E} (had : ξstar ∈ admissibleConfigurations N Ω)
    (L : (Fin N → E) ≃L[ℝ] (Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar = 0) :
    Nonempty (EndpointExhaustionSupply hΩ hb hg ξstar) := by
  apply endpoint_exhaustion_of_compact_data hΩ hb hg ξstar
  intro n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hk₀ : 0 < 1/(n : ℝ) := by positivity
  have hk : 1/(n : ℝ) ≤ (n : ℝ) := by
    apply (div_le_iff₀ hn0).mpr
    nlinarith
  obtain ⟨F⟩ := endpoint_compact_construction_exists hΩ hb hg hconn hk₀ hk had L hHess hcrit
  exact F.uniform_data hk₀ hk hk₀ hk₀

end RadialPower.ReducedEquations
