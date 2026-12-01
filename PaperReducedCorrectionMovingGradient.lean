import ReducedCorrectionMovingGradient
import PaperDirichletC1Stability
import PaperReducedCorrectionGradientDerivative
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import ReducedTransportGradientCalculus
import ReducedBCFBanachMoving

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual BCF differentiation of the same fixed Dirichlet family implies
the genuine moving spatial-gradient derivative. The regularity of DW is
derived from its actual Dirichlet equation, not supplied as a mixed-jet premise. -/
theorem actual_dirichlet_moving_gradient_hasDerivAt {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ))
    (hG : ∀ f,IsH01Poisson Ω (closedDatumExtension f) (closedDatumExtension (G f)))
    (F W : ℝ → closure Ω →ᵇ ℝ) (DF DW : closure Ω →ᵇ ℝ)
    (hF : HasDerivAt F DF 0) (hW : HasDerivAt W DW 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ),W t=G (F t))
    (X : ℝ → Plane) (v : Plane) (hX : HasDerivAt X v 0) (hx : X 0∈Ω)
    (hbase : ContDiffAt ℝ 2 (closedDatumExtension (W 0)) (X 0)) :
    HasDerivAt (fun t => fderiv ℝ (closedDatumExtension (W t)) (X t))
      (fderiv ℝ (fun y => closedDatumExtension DW y+
        fderiv ℝ (closedDatumExtension (W 0)) y v) (X 0)) 0 := by
  obtain ⟨V,DV,hV,hVe,hDe⟩ := actual_dirichlet_gradient_hasDerivAt
    hΩ hb hgraph G hG F W DF DW 0 hF hW he
  have hDW : DW=G DF := hW.unique
    ((G.hasFDerivAt.comp_hasDerivAt 0 hF).congr_of_eventuallyEq he)
  have hP : IsH01Poisson Ω (closedDatumExtension DF) (closedDatumExtension DW) := by
    rw [hDW]
    exact hG DF
  obtain ⟨C,_hC,hreg⟩ := closed_dirichlet_C1_stability hΩ hb hgraph
  have hDW1 : ContDiffOn ℝ 1 (closedDatumExtension DW) (closure Ω) :=
    (hreg DF DF (closedDatumExtension DW) (closedDatumExtension DW) hP hP
      (closedDatumExtension DW).continuous.continuousOn
      (closedDatumExtension DW).continuous.continuousOn).1
  have hDWAt : ContDiffAt ℝ 1 (closedDatumExtension DW) (X 0) :=
    hDW1.contDiffAt (mem_of_superset (hΩ.mem_nhds hx) subset_closure)
  have hbaseG : DifferentiableAt ℝ (fderiv ℝ (closedDatumExtension (W 0))) (X 0) :=
    (hbase.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hVe' : ∀ᶠ t in 𝓝 (0:ℝ),∀ x:Plane,∀ hx':x∈Ω,
      fderiv ℝ (closedDatumExtension (W t)) x=V t ⟨x,subset_closure hx'⟩ := by
    filter_upwards [hVe] with t ht
    intro x hx'
    rw [ht]
    exact (fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx') subset_closure)).symm
  have hDe' : ∀ x:Plane,∀ hx':x∈Ω,
      fderiv ℝ (closedDatumExtension DW) x=DV ⟨x,subset_closure hx'⟩ := by
    intro x hx'
    rw [hDe]
    exact (fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx') subset_closure)).symm
  have hm := bcf_banach_literal_moving_hasDerivAt hΩ V DV hV
    (fun t => fderiv ℝ (closedDatumExtension (W t))) (fderiv ℝ (closedDatumExtension DW))
    X v hVe' hDe' hbaseG
    (hDWAt.continuousAt_fderiv (by norm_num)).continuousWithinAt hX hx
  rw [gradient_transport_constant_velocity _ _ v (X 0) hbase
    (hDWAt.differentiableAt (by norm_num))]
  exact hm

end PlanarArxiv.Construction
