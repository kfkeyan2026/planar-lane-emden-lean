import DiskEndpointInnerSourceEscape

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner
local notation "E" => PlanarPDE.Plane

def gaussianC2Distance (z : Exponents)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z)) (x : E) : ℝ :=
  |physicalZ z S x-(-‖x‖^2/4)|+|physicalW z S x|+
    ‖fderiv ℝ (physicalZ z S) x-fderiv ℝ (fun y:E => -‖y‖^2/4) x‖+
    ‖fderiv ℝ (physicalW z S) x‖+
    ‖fderiv ℝ (fderiv ℝ (physicalZ z S)) x-fderiv ℝ (fderiv ℝ (fun y:E => -‖y‖^2/4)) x‖+
    ‖fderiv ℝ (fderiv ℝ (physicalW z S)) x‖

theorem gaussian_C2_distance_eq (z : Exponents)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z))
    (b : EndpointRadial.Solution 0) (x : E) : physicalC2Distance z S b x=gaussianC2Distance z S x := by
  have hz : (fun y:E => b.z ‖y‖)=(fun y:E => -‖y‖^2/4) :=
    funext fun y => (EndpointRadial.solution_zero b ‖y‖ (norm_nonneg y)).1
  have hw : (fun y:E => b.w ‖y‖)=(fun _ : E => (0:ℝ)) :=
    funext fun y => (EndpointRadial.solution_zero b ‖y‖ (norm_nonneg y)).2
  unfold physicalC2Distance gaussianC2Distance
  rw [(EndpointRadial.solution_zero b ‖x‖ (norm_nonneg x)).1,
    (EndpointRadial.solution_zero b ‖x‖ (norm_nonneg x)).2,hz,hw]
  simp only [sub_zero,fderiv_fun_const,fderiv_zero,Pi.zero_apply]

theorem actual_physical_gaussian_C2 (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    (S : ∀n,PlanarPDE.Solution PlanarPDE.unitDisk (exponentP (z n)) (exponentQ (z n)))
    (hN : Tendsto (fun n => centerN (z n)) atTop atTop) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠn in atTop,∀x:E,‖x‖ ≤ R → gaussianC2Distance (z n) (S n) x < ε := by
  have ht := actual_tau_tendsto_zero_of_height_infinite z hp hq hr hN
  simpa only [gaussian_C2_distance_eq] using actual_physical_C2_tendsto z hp hq hr S (le_refl (0:ℝ)) ht
    (EndpointRadial.globalSolution 0 (le_refl _)) hR hε

end DiskEndpointInner
