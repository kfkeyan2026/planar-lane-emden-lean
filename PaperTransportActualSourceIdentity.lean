import TransportNormalizedSource
import PaperResidualActualNormalization
import PaperActualProjectedPotentialC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport PlanarPDE.NormalizedBoundary
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak LinearInverse
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The derivative being estimated by physicalSourceIncrement is exactly
the derivative of the manuscript's projected source difference. Matching and
the actual weak zero-boundary Poisson equations supply the identification
and nonnegativity throughout a parameter neighborhood. -/
theorem actual_projected_source_derivative_identity {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (ξ : ℝ → Fin n → Plane) (z : ℝ → Fin n → ℝ×ℝ)
    (RU RV : ℝ → Fin n → Plane → ℝ) (X : ℝ → Plane) (i : Fin n) (t₀ : ℝ)
    (hnear : ∀ᶠ t in 𝓝 t₀, X t ∈ closure Ω ∧
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x y => canonicalGreen hΩ hb hgraph (x,y)) (ξ t) (z t) = 0 ∧
      ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t)) :
    let L := fun t => p*concentrationRate κ+(z t i).1
    let r := fun t => (Real.exp (-L t))⁻¹*‖X t-ξ t i‖
    let v := fun t => (matchedProfile p κ (z t i).2 hp hq).v (r t)
    let w := fun t => (matchedProfile p κ (z t i).2 hp hq).u (r t)
    let nu := fun t => actualNormalizedU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) i (X t)
    let nv := fun t => actualNormalizedV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) i (X t)
    deriv (fun t => (∑ j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) j (X t))^p-
      (max (matchedCellV p κ hp hq (ξ t) (z t) i (X t)) 0)^p) t₀ =
      deriv (physicalSourceIncrement p (κ*p) L v nv) t₀ ∧
    deriv (fun t => (∑ j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) j (X t))^(κ*p)-
      (max (matchedCellU p κ hp hq (ξ t) (z t) i (X t)) 0)^(κ*p)) t₀ =
      deriv (physicalSourceIncrement (κ*p) p L w nu) t₀ := by
  dsimp only
  constructor
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hnear] with t ht
    obtain ⟨hfU,hfV⟩ := actual_normalized_formulas hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t) ht.2.1 i (X t)
    have hn := actual_projected_sums_nonnegative hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t) ht.2.2 (X t) ht.1
    dsimp only at hfV hn
    dsimp only [physicalSourceIncrement]
    rw [← hfV,hn.2.2.1]
    rfl
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hnear] with t ht
    obtain ⟨hfU,hfV⟩ := actual_normalized_formulas hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t) ht.2.1 i (X t)
    have hn := actual_projected_sums_nonnegative hΩ hb hgraph p κ hp hq
      (ξ t) (z t) (RU t) (RV t) ht.2.2 (X t) ht.1
    dsimp only at hfU hn
    dsimp only [physicalSourceIncrement]
    rw [amplitudeV_swap p (κ*p),← hfU,hn.2.2.2]
    rfl

end PlanarArxiv.Construction
