import ConstructionConcentrationExistence
import ConstructionFiniteConfigurationCount

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction ContDiff

namespace RadialPower.CenterSelection
open ReducedEquations NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell
  Matching Geometric MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.LocalDegree
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Distinct unordered configurations give distinct positive solutions on
the original domain, at one common threshold for all ratios. Each
configuration may independently satisfy either original critical-point
hypothesis. Permutations are excluded by injectivity of the ranges. -/
theorem original_configuration_count {N J : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hconn : IsPreconnected Ω)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (ξ : Fin J → Fin N → E)
    (hadmissible : ∀ j, ξ j ∈ admissibleConfigurations N Ω)
    (hDistinct : Function.Injective (fun j : Fin J => Set.range (ξ j)))
    (hcritical : ∀ j,
      (∃ L : (Fin N → E) ≃L[ℝ] (Fin N → E),
        HasFDerivAt (canonicalInteractionGradient hΩ hb hgraph) L.toContinuousLinearMap (ξ j) ∧
          canonicalInteractionGradient hΩ hb hgraph (ξ j) = 0) ∨
      (∃ hi : isolatedZero (canonicalDegreeField (NeZero.pos N) hΩ hb hgraph)
        ((configurationDegreeCoordinates N (NeZero.pos N)).symm (ξ j)),
        euclideanLocalDegree _ _ hi ≠ 0)) :
    ∃ P : ℝ, 0 < P ∧
    ∃ U V : Fin J → ℝ → Icc k₀ k₁ → E → ℝ,
      ∀ p : ℝ, P ≤ p → ∀ κ : Icc k₀ k₁,
        Function.Injective (fun j : Fin J => fun x : Ω => U j p κ x) ∧
        ∀ j : Fin J,
          ContDiffOn ℝ 2 (U j p κ) Ω ∧ ContDiffOn ℝ 2 (V j p κ) Ω ∧
          ContinuousOn (U j p κ) (closure Ω) ∧ ContinuousOn (V j p κ) (closure Ω) ∧
          (∀ x ∈ Ω, 0 < U j p κ x ∧ 0 < V j p κ x) ∧
          (∀ x ∈ frontier Ω, U j p κ x = 0 ∧ V j p κ x = 0) ∧
          ∀ x ∈ Ω,
            -Laplacian.laplacian (U j p κ) x = (V j p κ x)^p ∧
            -Laplacian.laplacian (V j p κ) x = (U j p κ x)^((κ : ℝ)*p) := by
  classical
  have hF : ∀ j, Nonempty (PositiveConcentrationFamily Ω k₀ k₁ (ξ j)) := by
    intro j
    rcases hcritical j with hnondeg | hdegree
    · obtain ⟨L,hHess,hcrit⟩ := hnondeg
      exact positive_concentration_family_of_nondegenerate
        hΩ hb hgraph hconn hk₀ hk (hadmissible j) L hHess hcrit
    · obtain ⟨hi,hd⟩ := hdegree
      exact positive_concentration_family_of_degree
        hΩ hb hgraph hconn hk₀ hk (hadmissible j) hi hd
  let F : (j : Fin J) → PositiveConcentrationFamily Ω k₀ k₁ (ξ j) :=
    fun j => Classical.choice (hF j)
  obtain ⟨P,hP,hFP,hsep⟩ := finite_distinct_concentration_families F hDistinct
  refine ⟨P,hP,(fun j => (F j).U),(fun j => (F j).V),?_⟩
  intro p hp κ
  refine ⟨hsep p hp κ,?_⟩
  intro j
  have hpj := (hFP j).trans hp
  obtain ⟨hU2,hV2,hUc,hVc⟩ := (F j).regularity p hpj κ
  exact ⟨hU2,hV2,hUc,hVc,(F j).positive p hpj κ,
    (F j).zeroBC p hpj κ,(F j).equations p hpj κ⟩

end RadialPower.CenterSelection
