import PaperResidualProjectionIdentity
import PaperTransportActualSourceIdentity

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

/-- Parameter differentiation of the literal Laplacian residual is reduced
to its actual finite cell sources via nearby true Poisson equations. No
parameter derivative of the Laplacian is assumed. -/
theorem actual_projected_residual_derivative_identity {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (ξ : ℝ → Fin n → Plane) (z : ℝ → Fin n → ℝ×ℝ)
    (RU RV : ℝ → Fin n → Plane → ℝ) (X : ℝ → Plane) (t₀ : ℝ)
    (hnear : ∀ᶠ t in 𝓝 t₀, X t ∈ Ω ∧
      ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t)) :
    deriv (fun t => projectedResidualU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) (X t)) t₀ =
      deriv (fun t => (∑ j,(max (matchedCellV p κ hp hq (ξ t) (z t) j (X t)) 0)^p)-
        (∑ j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) j (X t))^p) t₀ ∧
    deriv (fun t => projectedResidualV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) (X t)) t₀ =
      deriv (fun t => (∑ j,(max (matchedCellU p κ hp hq (ξ t) (z t) j (X t)) 0)^(κ*p))-
        (∑ j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) j (X t))^(κ*p)) t₀ := by
  constructor
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hnear] with t ht
    exact (projected_residual_source_identity hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t)
      (fun j => ⟨(ht.2 j).1,(ht.2 j).2.1,(ht.2 j).2.2.1,(ht.2 j).2.2.2.1⟩)
      (X t) ht.1).1
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hnear] with t ht
    exact (projected_residual_source_identity hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t)
      (fun j => ⟨(ht.2 j).1,(ht.2 j).2.1,(ht.2 j).2.2.1,(ht.2 j).2.2.2.1⟩)
      (X t) ht.1).2.1

end PlanarArxiv.Construction
