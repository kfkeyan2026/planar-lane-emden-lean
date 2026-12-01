import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import ReducedCanonicalOuterCoefficients
import PaperActualLinearBackground

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching ProjectionCell ProjectedLinear Geometric LinearInverse
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual same-background coefficients occurring in the projected Green
sum have the manuscript's common logarithmic error rate. -/
theorem actual_background_outer_coefficients_uniform_log_rate {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀)
    (hk:k₀ ≤ k₁) (hH:0 ≤ H) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p → ∀i:Fin N,
      let L:=d.p*concentrationRate d.κ+(d.z i).1
      let sol:=matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
      let AU:=2*Real.pi*amplitudeU d.p (d.κ*d.p) L*massA sol/(d.κ*d.p)
      let AV:=2*Real.pi*amplitudeV d.p (d.κ*d.p) L*massB sol/d.p
      |d.p*AU-canonicalOuterCoefficientU d.κ|+
        |d.p*AV-canonicalOuterCoefficientV d.κ| ≤ C*(1+Real.log d.p)/d.p := by
  obtain ⟨P,C,hP,hC,hbound⟩ := actual_outer_coefficients_uniform_log_rate hJ hk₀ hk hH
  refine ⟨P,C,hP,hC,?_⟩
  intro d hp i
  exact hbound d.p d.κ (d.z i).1 (d.z i).2 hp d.hκ (d.hz i).1 (d.hz i).2 d.hp d.hq

end PlanarArxiv.Construction

