import ReducedProjectionSpecIdentity
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperCorrectionBackgroundRadiusIdentity
import ReducedForceLocalCongruence
import ReducedC1ForceConfiguration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse ProjectionCell SignedGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual Poisson specifications for the same physical cells identify the
projected sums on the closed domain, independently of the selected harmonic
representatives. -/
theorem actual_projection_spec_sum_identity {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {p κ:ℝ} (hp:1<p) (hq:1<κ*p) (ξ:Fin N→E) (z:Fin N→ℝ×ℝ)
    (RU RV SU SV:Fin N→E→ℝ)
    (hR:ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z RU RV)
    (hS:ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z SU SV) :
    EqOn (fun x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ z RU j x)
      (fun x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ z SU j x) (closure Ω) ∧
    EqOn (fun x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ z RV j x)
      (fun x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ z SV j x) (closure Ω) := by
  have hu j:=continuous_dirichlet_representatives_unique hΩ hb (hR j).1 (hS j).1
    (hR j).2.2.1.continuousOn (hS j).2.2.1.continuousOn
  have hv j:=continuous_dirichlet_representatives_unique hΩ hb (hR j).2.1 (hS j).2.1
    (hR j).2.2.2.1.continuousOn (hS j).2.2.2.1.continuousOn
  exact ⟨fun x hx=>Finset.sum_congr rfl (fun j _=>hu j hx),
    fun x hx=>Finset.sum_congr rfl (fun j _=>hv j hx)⟩

theorem actualForceCircleJet_eq_of_open_eq {X:Type*} {Ω:Set E}
    (hΩ:IsOpen Ω) (ξ:X→E) (R:ℝ) (u v u' v':X→E→ℝ) (t:X) (θ:ℝ)
    (hu:EqOn (u t) (u' t) Ω) (hv:EqOn (v t) (v' t) Ω)
    (hx:ξ t+R • circleNormal θ∈Ω) :
    actualForceCircleJet ξ R u v t θ=actualForceCircleJet ξ R u' v' t θ := by
  have heU:u t=ᶠ[𝓝 (ξ t+R • circleNormal θ)]u' t := by
    filter_upwards [hΩ.mem_nhds hx] with x hx
    exact hu hx
  have heV:v t=ᶠ[𝓝 (ξ t+R • circleNormal θ)]v' t := by
    filter_upwards [hΩ.mem_nhds hx] with x hx
    exact hv hx
  simp only [actualForceCircleJet,hu hx,hv hx,
    smoothGradField_eq_of_eventuallyEq heU,smoothGradField_eq_of_eventuallyEq heV]

end PlanarArxiv.Construction
