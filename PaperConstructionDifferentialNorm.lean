import PaperConstructionParameterDifferential

/-! Port of R56 MatchingGreenDifferentialNorm to the actual original-C2 Perron harmonic lift.
The R56 boundary Taylor and finite-dimensional linear proofs are retained;
no domain Schauder or higher boundary regularity assumption is used. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower.MatchingGreen PlanarPDE.NormalizedBoundary
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {Ω : Set V} [CompactSpace (closure Ω)]

/-- Genuine operator norm control follows from the maximum principle applied
to each actual directional boundary difference. -/
theorem liftingDifferential_sub_norm (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (D E : P →ₗ[ℝ] liftingData) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ h : P, ∀ x ∈ frontier Ω, ‖((D h-E h : liftingData) : V → ℝ) x‖ ≤ C*‖h‖) :
    ‖liftingDifferential hΩ hΩb hgraph D-liftingDifferential hΩ hΩb hgraph E‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro h
  have he := liftingMap_boundary_norm hΩ hΩb hgraph (D h-E h) (C*‖h‖)
    (mul_nonneg hC (norm_nonneg h)) (hb h)
  rw [map_sub] at he
  exact he

end PlanarArxiv.Construction
