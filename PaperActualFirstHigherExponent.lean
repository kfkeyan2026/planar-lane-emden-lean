import PaperContinuousDirichletRegularity
import PaperC2UniqueDiff
import LinearClosedC1HigherWitness
import PaperActualSourceLp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped NNReal
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine C1 regularity is derived from the actual continuous-data weak
Dirichlet equation, then transferred to any specified first weak witness. -/
theorem continuous_poisson_firstAtExponent {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {f u : E → ℝ} (hf : ContinuousOn f (closure Ω))
    (hu : ProjectionWeak.IsH01Poisson Ω f u) (huc : ContinuousOn u (closure Ω))
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (p : ℝ≥0∞) : WitnessAtExponent p w := by
  have hu1 := (continuous_forcing_weak_solution_C1 hΩ hb hgraph hf hu huc).1
  exact witnessAtExponent_of_closedC1 hΩ hb (BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hgraph) hu1 w p

namespace ActualLinearBackground
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}

/-- Both original projected solution witnesses, with their literal common
background and multipliers, have first-order integrability at every exponent. -/
theorem solution_firstAtExponent
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    {f g u v : E → ℝ} {c : Fin N × Fin 2 → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hs : d.Solution χ f g u v c)
    (wu : DeGiorgi.MemW1pWitness 2 u Ω) (wv : DeGiorgi.MemW1pWitness 2 v Ω)
    (p : ℝ≥0∞) : WitnessAtExponent p wu ∧ WitnessAtExponent p wv := by
  obtain ⟨hF,hG⟩ := d.solution_sources_continuous hχ hnear hf hg hs
  exact ⟨continuous_poisson_firstAtExponent hΩ hb hgraph hF hs.hPu hs.hu wu p,
    continuous_poisson_firstAtExponent hΩ hb hgraph hG hs.hPv hs.hv wv p⟩

end ActualLinearBackground
end PlanarArxiv.Construction
