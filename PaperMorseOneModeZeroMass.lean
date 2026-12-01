import PaperMorseBubbleLogMoment
import PaperMorseBubbleMass
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every bounded entire threshold mode has zero signed source mass.
This statement concerns one actual limiting equation, not orthogonality. -/
theorem bounded_one_mode_source_mass_zero {U:E→ℝ} {M:ℝ}
    (hU:ContDiff ℝ 2 U) (hb:∀x,|U x|≤M)
    (he:∀x,-Laplacian.laplacian U x=Real.exp (equalProfile ‖x‖)*U x) :
    (∫x:E,Real.exp (equalProfile ‖x‖)*U x)=0 := by
  have hi:Integrable (fun x:E=>Real.exp (equalProfile ‖x‖)*U x):=
    scalar_bubble_integrable_positive.1.mul_bdd hU.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hb x)
  obtain ⟨b,v,hbv⟩:=MorseSphere.bounded_liouville_one_mode_classification hU hb he
  have hlog:Integrable (fun x:E=>Real.log ‖x‖*(Real.exp (equalProfile ‖x‖)*U x)):=by
    simpa only [hbv,mul_assoc] using (scalar_bubble_kernel_log_moment b v).1
  exact MorseSphere.bounded_plane_source_mass_zero hU he hb hi hlog

end PlanarArxiv.GroundStateEnergy
