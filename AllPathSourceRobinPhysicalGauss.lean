import AllPathSourceRobinGraphFlux
import AllPathSourceRobinRigidDivergence
import AllPathSourceRobinChartSupport

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ProjectionBoundaryGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

namespace BoundaryGaussChart
variable {Ω : Set V} (A : BoundaryGaussChart Ω)

theorem chart_measurePreserving : MeasurePreserving A.chart volume volume := by
  exact (rigidCoordinateHomeomorph_measurePreserving A.rotation A.translation).comp
    (graphGaussLift_measurePreserving A.smooth.continuous)

theorem open_upper_rectangle_subset_domain :
    A.chart '' (Ioo A.left A.right ×ˢ Ioo 0 A.height) ⊆ Ω := by
  rw [←A.domain_inter_patch]
  exact inter_subset_left

theorem integral_chart_image (S : Set (ℝ × ℝ)) (f : V → ℝ) :
    (∫ x in A.chart '' S, f x) = ∫ z in S, f (A.chart z) :=
  A.chart_measurePreserving.setIntegral_image_emb A.chart.measurableEmbedding f S

/-- The genuine planar Gauss formula on a boundary chart. Boundary values
are only continuous, while differentiability is required only inside Ω. -/
theorem physical_rectangle_gauss {F : V → V}
    (hFc : ContinuousOn F (closure Ω))
    (hFd : ∀ x ∈ Ω, DifferentiableAt ℝ F x)
    (hi : IntegrableOn (planarDivergence F) Ω) :
    let P := fun z => (rigidVectorPullback A.rotation A.translation F z).1
    let Q := fun z => (rigidVectorPullback A.rotation A.translation F z).2
    (∫ x in Ω ∩ A.patch, planarDivergence F x) =
      ((∫ s in A.left..A.right,
        Q (s,A.height+A.graph s)-deriv A.graph s*P (s,A.height+A.graph s)) -
       (∫ s in A.left..A.right,
        Q (s,A.graph s)-deriv A.graph s*P (s,A.graph s))) +
       (∫ t in (0:ℝ)..A.height,P (A.right,t+A.graph A.right)) -
       (∫ t in (0:ℝ)..A.height,P (A.left,t+A.graph A.left)) := by
  let P := fun z => (rigidVectorPullback A.rotation A.translation F z).1
  let Q := fun z => (rigidVectorPullback A.rotation A.translation F z).2
  let O := Ioo A.left A.right ×ˢ Ioo 0 A.height
  let C := Icc A.left A.right ×ˢ Icc 0 A.height
  let T := rigidCoordinateHomeomorph A.rotation A.translation
  have hOC : O =ᵐ[volume] C := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hPc : ContinuousOn P (graphGaussLift A.graph '' C) := by
    have ht : ContinuousOn (fun z => F (T z)) (graphGaussLift A.graph '' C) := by
      apply hFc.comp T.continuous.continuousOn
      rintro z ⟨w,hw,rfl⟩
      exact A.upper_rectangle_subset_closure ⟨w,hw,rfl⟩
    exact (coordinatesToPlane.symm.continuous.comp_continuousOn
      (A.rotation.symm.continuous.comp_continuousOn ht)).fst
  have hQc : ContinuousOn Q (graphGaussLift A.graph '' C) := by
    have ht : ContinuousOn (fun z => F (T z)) (graphGaussLift A.graph '' C) := by
      apply hFc.comp T.continuous.continuousOn
      rintro z ⟨w,hw,rfl⟩
      exact A.upper_rectangle_subset_closure ⟨w,hw,rfl⟩
    exact (coordinatesToPlane.symm.continuous.comp_continuousOn
      (A.rotation.symm.continuous.comp_continuousOn ht)).snd
  have hPdQd : ∀ z∈O,
      DifferentiableAt ℝ P (graphGaussLift A.graph z) ∧
      DifferentiableAt ℝ Q (graphGaussLift A.graph z) := by
    intro z hz
    have hf := hFd (A.chart z) (A.open_upper_rectangle_subset_domain ⟨z,hz,rfl⟩)
    have ht : DifferentiableAt ℝ T (graphGaussLift A.graph z) :=
      (Rigid.chart_hasFDerivAt A.rotation A.translation _).differentiableAt.comp _
        coordinatesToPlane.differentiableAt
    have hf' : DifferentiableAt ℝ F (T (graphGaussLift A.graph z)) := hf
    have hp := coordinatesToPlane.symm.differentiableAt.comp _
      (A.rotation.symm.differentiableAt.comp _ (hf'.comp (graphGaussLift A.graph z) ht))
    exact ⟨hp.fst,hp.snd⟩
  have hd : ∀ z∈O,
      fderiv ℝ P (graphGaussLift A.graph z) (1,0) +
        fderiv ℝ Q (graphGaussLift A.graph z) (0,1) =
      planarDivergence F (A.chart z) := by
    intro z hz
    exact rigid_vector_divergence A.rotation A.translation
      (hFd _ (A.open_upper_rectangle_subset_domain ⟨z,hz,rfl⟩))
  have hio : IntegrableOn (fun z => planarDivergence F (A.chart z)) O := by
    exact (A.chart_measurePreserving.restrict_image_emb A.chart.measurableEmbedding O).integrable_comp_of_integrable
      (hi.mono_set A.open_upper_rectangle_subset_domain)
  have hdAE : (fun z => planarDivergence F (A.chart z)) =ᵐ[volume.restrict O]
      (fun z => fderiv ℝ P (graphGaussLift A.graph z) (1,0) +
        fderiv ℝ Q (graphGaussLift A.graph z) (0,1)) := by
    apply (ae_restrict_iff' (isOpen_Ioo.prod isOpen_Ioo).measurableSet).2
    exact Eventually.of_forall fun z hz => (hd z hz).symm
  have hic : IntegrableOn (fun z =>
      fderiv ℝ P (graphGaussLift A.graph z) (1,0) +
      fderiv ℝ Q (graphGaussLift A.graph z) (0,1)) C := by
    have hh := hio.congr hdAE
    simpa only [IntegrableOn,Measure.restrict_congr_set hOC] using hh
  rw [A.domain_inter_patch,A.integral_chart_image]
  calc
    _ = ∫ z in O, fderiv ℝ P (graphGaussLift A.graph z) (1,0) +
        fderiv ℝ Q (graphGaussLift A.graph z) (0,1) := integral_congr_ae hdAE
    _ = ∫ z in C, fderiv ℝ P (graphGaussLift A.graph z) (1,0) +
        fderiv ℝ Q (graphGaussLift A.graph z) (0,1) := setIntegral_congr_set hOC
    _ = _ := graph_rectangle_gauss A.smooth A.left_lt_right A.height_pos
      hPc hQc (fun z hz => (hPdQd z hz).1) (fun z hz => (hPdQd z hz).2) hic

end BoundaryGaussChart
end PlanarPDE.AllPathSourceRobin
