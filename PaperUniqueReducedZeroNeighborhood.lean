import UniqueReducedZeroNeighborhood
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperUniqueReducedZeroCanonicalC1
import UniqueReducedZeroLocalBudget
import LinearOriginalRadialCutoff

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- One fixed compact convex neighborhood supplies both admissibility and
the canonical Hessian perturbation budget, before any p or kappa. -/
theorem actual_nondegenerate_compact_neighborhood {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (H:(Fin N→E)≃L[ℝ](Fin N→E))
    (hD:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) H.toContinuousLinearMap ξstar) :
    ∃R δ:ℝ,0<R ∧ 0<δ ∧
      IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
      ξstar∈interior (closedBall ξstar R) ∧
      closedBall ξstar R⊆admissibleConfigurations N Ω ∧
      ∀x∈closedBall ξstar R,∀D:(Fin N→E)→L[ℝ](Fin N→E),
        ‖D-fderiv ℝ (canonicalInteractionGradient hΩ hb hg) x‖≤δ →
        ‖H.symm.toContinuousLinearMap.comp D-ContinuousLinearMap.id ℝ (Fin N→E)‖≤(1/2:ℝ) := by
  obtain ⟨r,δ,hr,hδ,hbudget⟩:=nondegenerate_local_derivative_budget H
    (canonical_configuration_gradient_contDiffAt hΩ hb hg hholder hα₀ hα₀1 ha) hD
  obtain ⟨s,hs,hsa⟩:=Metric.mem_nhds_iff.mp
    ((admissibleConfigurations_isOpen hΩ).mem_nhds ha)
  let R:=min r s/2
  have hR:0<R:=by dsimp [R]; positivity
  have hRr:R<r:=by dsimp [R]; have := min_le_left r s; linarith
  have hRs:R<s:=by dsimp [R]; have := min_le_right r s; linarith
  refine ⟨R,δ,hR,hδ,isCompact_closedBall _ _,convex_closedBall _ _,?_,?_,?_⟩
  · exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (ball_mem_nhds ξstar hR) ball_subset_closedBall)
  · exact (closedBall_subset_ball hRs).trans hsa
  · intro x hx D herr
    exact hbudget x (closedBall_subset_ball hRr hx) D herr

end PlanarArxiv.Construction
