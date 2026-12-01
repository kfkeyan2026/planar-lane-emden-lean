import PaperTransportActualResidualIdentity
import TransportResidualDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak LinearInverse
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal Laplacian residual has a genuine parameter derivative.
Nearby actual Poisson equations reduce it to finite differentiable sources;
the total `deriv` operation is used only after differentiability is proved. -/
theorem actual_projected_residual_hasDerivAt {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (ξ : ℝ → Fin n → Plane) (z : ℝ → Fin n → ℝ×ℝ)
    (RU RV : ℝ → Fin n → Plane → ℝ) (X : ℝ → Plane) (t₀ : ℝ)
    (hnear : ∀ᶠ t in 𝓝 t₀, X t ∈ Ω ∧
      ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t))
    (hcellU : ∀ j, DifferentiableAt ℝ
      (fun t => matchedCellU p κ hp hq (ξ t) (z t) j (X t)) t₀)
    (hcellV : ∀ j, DifferentiableAt ℝ
      (fun t => matchedCellV p κ hp hq (ξ t) (z t) j (X t)) t₀)
    (hsumU : DifferentiableAt ℝ
      (fun t => ∑ j, matchedProjectionU hΩ hb hgraph p κ hp hq
        (ξ t) (z t) (RU t) j (X t)) t₀)
    (hsumV : DifferentiableAt ℝ
      (fun t => ∑ j, matchedProjectionV hΩ hb hgraph p κ hp hq
        (ξ t) (z t) (RV t) j (X t)) t₀) :
    HasDerivAt
      (fun t => projectedResidualU hΩ hb hgraph p κ hp hq
        (ξ t) (z t) (RU t) (RV t) (X t))
      (deriv (fun t => projectedResidualU hΩ hb hgraph p κ hp hq
        (ξ t) (z t) (RU t) (RV t) (X t)) t₀) t₀ ∧
    HasDerivAt
      (fun t => projectedResidualV hΩ hb hgraph p κ hp hq
        (ξ t) (z t) (RU t) (RV t) (X t))
      (deriv (fun t => projectedResidualV hΩ hb hgraph p κ hp hq
        (ξ t) (z t) (RU t) (RV t) (X t)) t₀) t₀ := by
  have hU := finite_source_residual_hasDerivAt hp
    (fun j => (hcellV j).hasDerivAt) hsumV.hasDerivAt
  have hV := finite_source_residual_hasDerivAt hq
    (fun j => (hcellU j).hasDerivAt) hsumU.hasDerivAt
  have heU : (fun t => projectedResidualU hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t) (X t)) =ᶠ[𝓝 t₀]
      (fun t => (∑ j, (max (matchedCellV p κ hp hq (ξ t) (z t) j (X t)) 0)^p) -
        (∑ j, matchedProjectionV hΩ hb hgraph p κ hp hq
          (ξ t) (z t) (RV t) j (X t))^p) := by
    filter_upwards [hnear] with t ht
    exact (projected_residual_source_identity hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t)
      (fun j => ⟨(ht.2 j).1, (ht.2 j).2.1, (ht.2 j).2.2.1, (ht.2 j).2.2.2.1⟩)
      (X t) ht.1).1
  have heV : (fun t => projectedResidualV hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t) (X t)) =ᶠ[𝓝 t₀]
      (fun t => (∑ j, (max (matchedCellU p κ hp hq (ξ t) (z t) j (X t)) 0)^(κ*p)) -
        (∑ j, matchedProjectionU hΩ hb hgraph p κ hp hq
          (ξ t) (z t) (RU t) j (X t))^(κ*p)) := by
    filter_upwards [hnear] with t ht
    exact (projected_residual_source_identity hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t)
      (fun j => ⟨(ht.2 j).1, (ht.2 j).2.1, (ht.2 j).2.2.1, (ht.2 j).2.2.2.1⟩)
      (X t) ht.1).2.1
  exact ⟨(hU.congr_of_eventuallyEq heU).differentiableAt.hasDerivAt,
    (hV.congr_of_eventuallyEq heV).differentiableAt.hasDerivAt⟩

end PlanarArxiv.Construction
