import TransportProjectedBackgroundFromSources
import TransportMatchedCellJointC1
import LinearDirichletOperator
import NonlinearClosedBackground
import NonlinearBCFComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction ContDiff
namespace RadialPower.TransportCorrection
open Matching MatchingGreen Geometric Residual LinearInverse ProjectedLinear
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual matching cells discharge all joint-source premises at one
common exponent threshold, preserving the given original projections. -/
theorem actual_projected_background_contDiffOn
    {n : ℕ} {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) :
    ∃ P : ℝ, 1 < P ∧ ∀ p ≥ P, ∀ κ ∈ Icc k₀ k₁,
    ∀ hp : 1 < p, ∀ hq : 1 < κ*p,
    ∀ U : Set (Fin n → Plane), IsOpen U →
    ∀ z : (Fin n → Plane) → Fin n → ℝ × ℝ,
    ContDiffOn ℝ 1 z U →
    (∀ ξ ∈ U, ∀ j, physicalMatchingS p κ z j ξ ∈ Icc l u) →
    ∀ RU RV : (Fin n → Plane) → Fin n → Plane → ℝ,
    (∀ ξ ∈ U, ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) (RV ξ)) →
    ∃ BU BV : (Fin n → Plane) → closure Ω →ᵇ ℝ,
      ContDiffOn ℝ 1 BU U ∧ ContDiffOn ℝ 1 BV U ∧
      ∀ ξ ∈ U, ∀ x : closure Ω,
        BU ξ x = ∑ j, matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) j x ∧
        BV ξ x = ∑ j, matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) (RV ξ) j x := by
  obtain ⟨P,hP,hcell⟩ := actual_matched_cell_joint_contDiffAt hJ hk₀
  refine ⟨P,hP,?_⟩
  intro p hpP κ hκ hp hq U hU z hz hs RU RV hspec
  apply projected_background_C1_of_joint_cells hΩ hb hgraph hU p κ hp hq z RU RV hspec
  intro j
  constructor <;> intro w hw
  · exact (hcell p hpP κ hκ hp hq n z w.1
      ((hz w.1 hw.1).contDiffAt (hU.mem_nhds hw.1)) j (hs w.1 hw.1 j) w.2).1.contDiffWithinAt
  · exact (hcell p hpP κ hκ hp hq n z w.1
      ((hz w.1 hw.1).contDiffAt (hU.mem_nhds hw.1)) j (hs w.1 hw.1 j) w.2).2.contDiffWithinAt

end RadialPower.TransportCorrection
