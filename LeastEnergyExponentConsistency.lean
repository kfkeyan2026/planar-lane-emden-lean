import GreenQuotientLpDirichlet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Changing the source exponent does not change the actual Dirichlet solution.
The identification uses the zero-boundary transposition identity, not merely
the interior Poisson equation. -/
theorem greenLpOperator_source_exponent_congr {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)]
    (r t s : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ t)] [Fact (1 ≤ s)]
    (hr : r ≠ ∞) (ht : t ≠ ∞)
    (hbr : ∃C : ℝ, ∀b : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s b‖ ≤ C*‖linftyInclusion (volume.restrict Ω) r b‖)
    (hbt : ∃C : ℝ, ∀b : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s b‖ ≤ C*‖linftyInclusion (volume.restrict Ω) t b‖)
    (f : Lp ℝ r (volume.restrict Ω)) (g : Lp ℝ t (volume.restrict Ω))
    (he : (f : E → ℝ) =ᵐ[volume.restrict Ω] g) :
    greenLpOperator hΩ hb hg r s f = greenLpOperator hΩ hb hg t s g := by
  symm
  apply greenLpOperator_unique_transposition hΩ hb hg r s hr hbr f
  intro b
  rw [←greenLpOperator_transposition hΩ hb hg t s ht hbt g b]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

end PlanarPDE.GreenQuotient
