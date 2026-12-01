import LinearActualSystemScaling
import LinearPoissonScaling
import PaperActualCommonDilation
import LinearStarGaugeScaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_projected_system_const_mul {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ:ℝ) (hp:1<p) (hq:1<κ*p) (ξ:Fin N→E) (z:Fin N→ℝ×ℝ)
    (RU RV:Fin N→E→ℝ) (χ:ℝ→ℝ) (c:Fin N×Fin 2→ℝ) (u v f g:E→ℝ)
    (hu:IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*v x+
      (f x+matchedMultiplierSource χ p κ ξ z c x)) u)
    (hv:IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*u x+
      (g x+matchedMultiplierSource χ p κ ξ z c x)) v) (a:ℝ) :
    IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*(a*v x)+
      (a*f x+matchedMultiplierSource χ p κ ξ z (fun j=>a*c j) x)) (fun x=>a*u x) ∧
    IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*(a*u x)+
      (a*g x+matchedMultiplierSource χ p κ ξ z (fun j=>a*c j) x)) (fun x=>a*v x) := by
  constructor
  · convert hu.const_mul hΩ a using 1
    funext x
    rw [matchedMultiplierSource_const_mul]
    ring
  · convert hv.const_mul hΩ a using 1
    funext x
    rw [matchedMultiplierSource_const_mul]
    ring


end PlanarArxiv.Construction
