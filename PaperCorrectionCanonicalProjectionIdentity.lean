import CorrectionCanonicalProjectionIdentity
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperCorrectionBackgroundRadiusIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option warningAsError true

noncomputable section

open Set
open scoped Topology BigOperators BoundedContinuousFunction

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction

open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  SignedGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- An actual background in the canonical matching tube agrees on the closed
physical domain with any actual projection family at the unique matching root. -/
theorem actual_canonical_projection_identity {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ rho H Cg Cr m : ℝ} {K : Set (Fin N → E)}
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ rho H Cg Cr m K)
    (zr : Fin N → ℝ × ℝ) (RU RV : Fin N → E → ℝ)
    (htube :
      ‖d.z - leadingConfiguration d.κ (canonicalRobin hΩ hb hgraph)
        (fun x y => canonicalGreen hΩ hb hgraph (x, y)) d.ξ‖ ≤ 1)
    (hunique :
      ∀ y : Fin N → ℝ × ℝ,
        ‖y - leadingConfiguration d.κ (canonicalRobin hΩ hb hgraph)
          (fun x y => canonicalGreen hΩ hb hgraph (x, y)) d.ξ‖ ≤ 1 →
        matchingSystem d.p d.κ (canonicalRobin hΩ hb hgraph)
          (fun x y => canonicalGreen hΩ hb hgraph (x, y)) d.ξ y = 0 →
        y = zr)
    (hspec : ActualProjectionSpec hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ zr RU RV) :
    d.z = zr ∧
      EqOn d.sumU
        (fun x => ∑ j,
          matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ zr RU j x)
        (closure Ω) ∧
      EqOn d.sumV
        (fun x => ∑ j,
          matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ zr RV j x)
        (closure Ω) := by
  have hz : d.z = zr := hunique d.z htube d.hmatch
  have hU (j : Fin N) : EqOn
      (matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU j)
      (matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ zr RU j)
      (closure Ω) := by
    apply continuous_dirichlet_representatives_unique hΩ hb (d.hspec j).1
      (show IsH01Poisson Ω _ _ from ?_)
      (d.hspec j).2.2.1.continuousOn (hspec j).2.2.1.continuousOn
    simpa only [hz] using (hspec j).1
  have hV (j : Fin N) : EqOn
      (matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV j)
      (matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ zr RV j)
      (closure Ω) := by
    apply continuous_dirichlet_representatives_unique hΩ hb (d.hspec j).2.1
      (show IsH01Poisson Ω _ _ from ?_)
      (d.hspec j).2.2.2.1.continuousOn (hspec j).2.2.2.1.continuousOn
    simpa only [hz] using (hspec j).2.1
  refine ⟨hz, ?_, ?_⟩
  · intro x hx
    exact Finset.sum_congr rfl (fun j _ => hU j hx)
  · intro x hx
    exact Finset.sum_congr rfl (fun j _ => hV j hx)

end PlanarArxiv.Construction
