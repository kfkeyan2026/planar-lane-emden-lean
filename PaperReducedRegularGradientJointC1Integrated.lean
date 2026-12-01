import ReducedRegularGradientJointC1Integrated
import PaperTransportGreenPoleC1
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import ReducedHarmonicJointJets
import ReducedBCFJointC1
import PaperReducedCanonicalGreenGradientIntegrated
import MatchingGreenPoleC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.MatchingGreen
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Pole first, observation point second: the genuine spatial gradient of
the canonical regular part is jointly C1, including the pole diagonal. -/
theorem regularPart_spatial_gradient_joint_contDiffOn_one
    {Ω : Set E} [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) :
    ContDiffOn ℝ 1
      (fun z : E × E => fderiv ℝ (fun y=>regularPartJoint hΩ hb hgraph (y,z.1)) z.2)
      (Ω ×ˢ Ω) := by
  let H : E → E → ℝ := fun q x=>regularPartJoint hΩ hb hgraph (x,q)
  have hH : ∀ q∈Ω, HarmonicOnNhd (H q) Ω := by
    intro q hq
    have he : H q=greenRegularPart hΩ hb hgraph q hq :=
      funext (regularPartJoint_eq_greenRegularPart hΩ hb hgraph hq)
    rw [he]
    exact (greenRegularPart_spec hΩ hb hgraph q hq).2.1
  have hval : ∀ q∈Ω, ∀ x : closure Ω, H q x=regularPartMap hΩ hb hgraph q x := by
    intro q hq x
    exact regularPartJoint_eq_map hΩ hb hgraph hq x
  have hHess := harmonic_family_hessian_joint_continuousOn hΩ hΩ
    (regularPartMap hΩ hb hgraph)
    (regularPartMap_contDiffOn_one hΩ hb hgraph).continuousOn H hval hH
  apply continuousMap_family_joint_contDiffOn_one hΩ hΩ subset_closure
    (regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1)
    (regularPartGradientMap_contDiffOn_one hΩ hb hgraph hholder hα₀ hα₀1)
    (fun z : E × E => fderiv ℝ (H z.1) z.2)
  · intro q hq x hx
    exact (regularPartGradientMap_eq_spatial_fderiv hΩ hb hgraph hholder hα₀ hα₀1 hq hx).symm
  · exact hHess
  · intro z hz
    exact ((hH z.1 hz.1 z.2 hz.2).1.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiableAt
      (by norm_num) |>.hasFDerivAt

end PlanarArxiv.Construction
