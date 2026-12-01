import PaperTransportOriginalCompleteData

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Construction.TransportData
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell LinearInverse Residual ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Literal transport is independent of replacing its straight spatial
evaluation path by any differentiable curve with the same initial velocity. -/
structure CurveIdentities {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (z : (Fin n→Plane)→Fin n→ℝ×ℝ) (RU RV : (Fin n→Plane)→Fin n→Plane→ℝ)
    (ξ v : Fin n→Plane) (χ : ℝ→ℝ) : Prop where
  projection : ∀x∈Ω,∀W : Plane,∀X : ℝ→Plane,HasDerivAt X W 0 → X 0=x →
    HasDerivAt (fun t : ℝ=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq
      (ξ+t • v) (z (ξ+t • v)) (RU (ξ+t • v)) j (X t))
      (deriv (fun t : ℝ=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq
        (ξ+t • v) (z (ξ+t • v)) (RU (ξ+t • v)) j (x+t • W)) 0) 0 ∧
    HasDerivAt (fun t : ℝ=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq
      (ξ+t • v) (z (ξ+t • v)) (RV (ξ+t • v)) j (X t))
      (deriv (fun t : ℝ=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq
        (ξ+t • v) (z (ξ+t • v)) (RV (ξ+t • v)) j (x+t • W)) 0) 0
  residual : ∀x∈Ω,∀W : Plane,∀X : ℝ→Plane,HasDerivAt X W 0 → X 0=x →
    HasDerivAt (fun t : ℝ=>projectedResidualU hΩ hb hgraph p κ hp hq
      (ξ+t • v) (z (ξ+t • v)) (RU (ξ+t • v)) (RV (ξ+t • v)) (X t))
      (deriv (fun t : ℝ=>projectedResidualU hΩ hb hgraph p κ hp hq
        (ξ+t • v) (z (ξ+t • v)) (RU (ξ+t • v)) (RV (ξ+t • v)) (x+t • W)) 0) 0 ∧
    HasDerivAt (fun t : ℝ=>projectedResidualV hΩ hb hgraph p κ hp hq
      (ξ+t • v) (z (ξ+t • v)) (RU (ξ+t • v)) (RV (ξ+t • v)) (X t))
      (deriv (fun t : ℝ=>projectedResidualV hΩ hb hgraph p κ hp hq
        (ξ+t • v) (z (ξ+t • v)) (RU (ξ+t • v)) (RV (ξ+t • v)) (x+t • W)) 0) 0
  testing : ∀i : Fin n,∀j : Fin 2,∀x W : Plane,∀X : ℝ→Plane,HasDerivAt X W 0 → X 0=x →
    HasDerivAt (fun t : ℝ=>translationTestingWeight χ (Real.exp (-physicalMatchingL p κ z i (ξ+t • v)))
      ((ξ+t • v) i) j (X t))
      (deriv (fun t : ℝ=>translationTestingWeight χ (Real.exp (-physicalMatchingL p κ z i (ξ+t • v)))
        ((ξ+t • v) i) j (x+t • W)) 0) 0

end PlanarArxiv.Construction.TransportData
