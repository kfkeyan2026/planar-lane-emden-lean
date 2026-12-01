import PaperMulticorePlanarLogUpper

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open RadialPower.ReversePohozaev RadialPower.SignedGreen RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def negativePlanarLog (z:Plane):ℝ:=negativeLogKernel (planeComplex z)

theorem negativePlanarLog_nonneg (z:Plane):0≤negativePlanarLog z:=negativeLogKernel_nonneg _

theorem neg_log_le_negativePlanarLog (z:Plane): -Real.log ‖z‖≤negativePlanarLog z:=by
  have hh:=min_log_norm_negative_kernel (planeComplex z)
  rw [planeComplex.norm_map] at hh
  have hm:=min_le_left (Real.log ‖z‖) 0
  dsimp only [negativePlanarLog]
  linarith

theorem negativePlanarLog_measurable:Measurable negativePlanarLog:=
  measurable_negativeLogKernel.comp planeComplex.continuous.measurable

theorem negativePlanarLog_integrable (x:Plane):Integrable (fun y=>negativePlanarLog (x-y)):=by
  have hh:=planeComplex.measurePreserving.integrable_comp_of_integrable
    (integrable_negativeLogKernel_sub_left (planeComplex x))
  simpa only [Function.comp_def,negativePlanarLog,map_sub] using hh

theorem negativePlanarLog_integral (x:Plane):
    (∫y,negativePlanarLog (x-y))=∫z:ℂ,negativeLogKernel z:=by
  have hh:=planeComplex.measurePreserving.integral_comp planeComplex.toHomeomorph.measurableEmbedding
    (fun z:ℂ=>negativeLogKernel (planeComplex x-z))
  simpa only [Function.comp_def,negativePlanarLog,map_sub,integral_negativeLogKernel_sub_left] using hh

/-- The negative logarithmic singularity has a translation-independent
L1 norm, so a signed source with a small supremum has a uniformly small
singular contribution at every observation point. -/
theorem bounded_source_negativePlanarLog {f:Plane→ℝ}
    (hf:AEStronglyMeasurable f volume) {A:ℝ} (_hA:0≤A) (hb:∀y,|f y|≤A) (x:Plane) :
    Integrable (fun y=>negativePlanarLog (x-y)*|f y|) ∧
      (∫y,negativePlanarLog (x-y)*|f y|)≤A*(∫z:ℂ,negativeLogKernel z) := by
  have hi:Integrable (fun y=>A*negativePlanarLog (x-y)):=(negativePlanarLog_integrable x).const_mul A
  have hm:AEStronglyMeasurable (fun y=>negativePlanarLog (x-y)*|f y|) volume:=
    (negativePlanarLog_measurable.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul hf.norm
  have hbound:∀y,abs (negativePlanarLog (x-y) * |f y|)≤A*negativePlanarLog (x-y):=by
    intro y
    rw [abs_of_nonneg (mul_nonneg (negativePlanarLog_nonneg _) (abs_nonneg _))]
    nlinarith [mul_le_mul_of_nonneg_left (hb y) (negativePlanarLog_nonneg (x-y))]
  have hfi:=hi.mono' hm (Eventually.of_forall hbound)
  refine ⟨hfi,?_⟩
  have hh:=integral_mono_ae hfi hi (Eventually.of_forall (fun y=>(le_abs_self _).trans (hbound y)))
  simpa only [integral_const_mul,negativePlanarLog_integral] using hh

end PlanarArxiv.Multicore
