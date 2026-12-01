import PaperConstructionHarmonicLift
import MatchingGreenMaximumContraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric InnerProductSpace
open PlanarPDE.NormalizedBoundary
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine Perron lift is contractive in the boundary supremum norm;
the domain has only the original C2 boundary charts. -/
theorem liftingMap_boundary_norm {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
    ∀ (f : RadialPower.MatchingGreen.liftingData) (M : ℝ),0 ≤ M →
      (∀x∈frontier Ω,‖(f : E→ℝ) x‖ ≤ M) → ‖liftingMap ho hb hg f‖ ≤ M := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  dsimp only
  intro f M hM hbound
  obtain ⟨hc,hh,hboundary⟩ := harmonicLift_spec ho hb hg
    (show ContDiff ℝ 4 (f : E→ℝ) from f.property).continuous.continuousOn
  apply (ContinuousMap.norm_le _ hM).mpr
  intro x
  exact RadialPower.MatchingGreen.harmonic_norm_le_boundary ho hb hc hh
    (fun y hy=>by rw [hboundary hy]; exact hbound y hy) x x.property

/-- This is the old lifting-map norm interface with its C4-domain
dependency removed. The boundary compact set and constant precede all data. -/
theorem liftingMap_uniform_norm {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
    ∃ K : Set E,IsCompact K ∧ ∃ C : ℝ,0<C ∧
      ∀ (f : RadialPower.MatchingGreen.liftingData) (M : ℝ),0 ≤ M →
        (∀x∈K,∀n : ℕ,n ≤ 4 → ‖iteratedFDeriv ℝ n (f : E→ℝ) x‖ ≤ M) →
        ‖liftingMap ho hb hg f‖ ≤ C*M := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  refine ⟨frontier Ω,hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure,
    1,zero_lt_one,?_⟩
  intro f M hM hj
  rw [one_mul]
  apply liftingMap_boundary_norm ho hb hg f M hM
  intro x hx
  simpa only [norm_iteratedFDeriv_zero] using hj x hx 0 (by omega)

end PlanarArxiv.Construction
