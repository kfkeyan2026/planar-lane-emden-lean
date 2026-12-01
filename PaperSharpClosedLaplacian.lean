import SharpClosedLaplacianIdentity
import PaperC2HarmonicLiftC1
import PaperC2UniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.SharpSchauder
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => PlanarPDE.Plane

/-- Every genuine closed C2 zero-trace function on the original C2 domain
satisfies the weak Dirichlet equation for its actual within Hessian trace.
No Holder Hessian or H01 membership is added as a premise. -/
theorem closedC2_zero_isH01Poisson {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {u : E→ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hz : EqOn u (fun _=>0) (frontier Ω)) :
    IsH01Poisson Ω (closedNegativeLaplacian Ω u) u := by
  by_cases hne : Ω.Nonempty
  · let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
    apply BoundaryRegularity.signed_C2_isH01Poisson D hg hu.continuousOn hz
      (fun x hx=>(hu x (subset_closure hx)).contDiffAt
        (mem_of_superset (hΩ.mem_nhds hx) subset_closure))
      (closedNegativeLaplacian_continuousOn (BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hg) hu)
    intro x hx
    exact (closedNegativeLaplacian_eq hΩ u hx).symm
  · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨v,hv,_⟩ := RadialPower.SignedGreen.l2_poisson_exists_unique hΩ hb
      (show MemLp (closedNegativeLaplacian Ω u) 2 (volume.restrict Ω) by simp [he])
    exact hv.congr_ae (by simp [Filter.EventuallyEq,he])

end PlanarArxiv.Construction
