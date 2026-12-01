import PaperIdentificationGreenCorePartition
import PaperPerronDiagonal

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- The actual singular Green row splits on a physical core into its
fundamental logarithm and the genuine regular part. All three restricted
integrals are integrable, including the self-core containing the pole. -/
theorem actual_core_green_split (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {f:Plane→ℝ} (hf:ContinuousOn f (closure D.region)) {x ξ:Plane} {R:ℝ}
    (hx:x∈D.region) (hball:closedBall ξ R⊆D.region) :
    IntegrableOn (fun z=>(-Real.log ‖x-z‖/(2*Real.pi))*f z) (ball ξ R) ∧
    IntegrableOn (fun z=>Perron.regularValue D hg x z*f z) (ball ξ R) ∧
    (∫z in ball ξ R,Perron.green D hg x z*f z)=
      (∫z in ball ξ R,(-Real.log ‖x-z‖/(2*Real.pi))*f z)-
        ∫z in ball ξ R,Perron.regularValue D hg x z*f z := by
  have hreg:ContinuousOn (fun z=>Perron.regularValue D hg x z) (closedBall ξ R):=by
    intro z hz
    have hc:ContinuousAt (fun w:Plane×Plane=>Perron.regularValue D hg w.1 w.2) (x,z):=
      (Perron.regularValue_joint_C2 D hg).continuousOn.continuousAt
        ((D.isOpen.prod D.isOpen).mem_nhds ⟨hx,hball hz⟩)
    exact (hc.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hH:IntegrableOn (fun z=>Perron.regularValue D hg x z*f z) (ball ξ R):=
    ((hreg.mul (hf.mono (hball.trans subset_closure))).integrableOn_compact
      (isCompact_closedBall ξ R)).mono_set ball_subset_closedBall
  have hG:IntegrableOn (fun z=>Perron.green D hg x z*f z) (ball ξ R):=
    (continuous_source_literal_green D hg hf hx).1.mono_set (ball_subset_closedBall.trans hball)
  have he:(fun z=>(-Real.log ‖x-z‖/(2*Real.pi))*f z)=
      (fun z=>Perron.green D hg x z*f z+Perron.regularValue D hg x z*f z):=by
    funext z
    rw [Perron.green_eq_fundamental_sub_regularValue]
    ring
  have hΓ:IntegrableOn (fun z=>(-Real.log ‖x-z‖/(2*Real.pi))*f z) (ball ξ R):=by
    rw [he]
    exact hG.add hH
  refine ⟨hΓ,hH,?_⟩
  rw [he,integral_add hG hH]
  ring

end PlanarArxiv.Multicore
