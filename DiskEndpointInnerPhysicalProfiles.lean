import DiskEndpointInnerGaussianMass
import DiskEndpointInnerRealization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner
local notation "E" => PlanarPDE.Plane

theorem actual_central_scale_tendsto_zero (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop) :
    Tendsto (fun n => centralScale (z n)) atTop (𝓝 0) := by
  have hM := (actual_central_endpoint_inputs z hp hq hr).1
  have hupper : Tendsto (fun n => centerM (z n)/exponentQ (z n)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,mul_zero,div_eq_mul_inv] using
      hM.mul (tendsto_inv_atTop_zero.comp hq)
  have hN := actual_centerN_eventually_lower z hp hq hr
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1))
  have hsq : Tendsto (fun n => (centralScale (z n))^2) atTop (𝓝 (0:ℝ)) := by
    apply squeeze_zero' (Eventually.of_forall fun n => sq_nonneg (centralScale (z n))) ?_ hupper
    filter_upwards [hN] with n hn
    rw [centralScale_sq]
    have hq0 : 0 < exponentQ (z n) := zero_lt_one.trans (z n).2.2
    have hpow := Real.one_le_rpow hn.le (show 0 ≤ exponentP (z n) from (zero_lt_one.trans (z n).2.1).le)
    exact div_le_div_of_nonneg_left (centers_pos (z n)).1.le hq0
      (le_mul_of_one_le_right hq0.le hpow)
  have hh := hsq.sqrt
  simpa only [Real.sqrt_sq (centralScale_pos _).le,Real.sqrt_zero] using hh

def physicalZ (z : Exponents) (S : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z))
    (x : E) : ℝ := exponentQ z*(S.u (centralScale z • x)/S.u 0-1)
def physicalW (z : Exponents) (S : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z))
    (x : E) : ℝ := exponentP z*(S.v (centralScale z • x)/S.v 0-1)

theorem physical_profile_germs (z : Exponents)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z))
    {x : E} (hx : centralScale z*‖x‖ < 1) :
    physicalZ z S =ᶠ[𝓝 x] (fun y : E => centralZ z ‖y‖) ∧
    physicalW z S =ᶠ[𝓝 x] (fun y : E => centralW z ‖y‖) := by
  have hi := actual_central_profile_identity z.2.1 z.2.2 S
  have ho : IsOpen {y : E | centralScale z*‖y‖ < 1} :=
    isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have he : ∀ᶠy in 𝓝 x,physicalZ z S y=centralZ z ‖y‖ ∧ physicalW z S y=centralW z ‖y‖ := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact hi.2.2 y hy.le
  exact ⟨he.mono fun _ h => h.1,he.mono fun _ h => h.2⟩

def physicalC2Distance {σ : ℝ} (z : Exponents)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z))
    (b : EndpointRadial.Solution σ) (x : E) : ℝ :=
  |physicalZ z S x-b.z ‖x‖|+|physicalW z S x-b.w ‖x‖|+
    ‖fderiv ℝ (physicalZ z S) x-fderiv ℝ (fun y:E => b.z ‖y‖) x‖+
    ‖fderiv ℝ (physicalW z S) x-fderiv ℝ (fun y:E => b.w ‖y‖) x‖+
    ‖fderiv ℝ (fderiv ℝ (physicalZ z S)) x-fderiv ℝ (fderiv ℝ (fun y:E => b.z ‖y‖)) x‖+
    ‖fderiv ℝ (fderiv ℝ (physicalW z S)) x-fderiv ℝ (fderiv ℝ (fun y:E => b.w ‖y‖)) x‖

theorem physical_C2_distance_eq {σ : ℝ} (z : Exponents)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z))
    (b : EndpointRadial.Solution σ) {x : E} (hx : centralScale z*‖x‖ < 1) :
    physicalC2Distance z S b x = pairC2Distance (actualNormalizedSolution z) b x := by
  obtain ⟨hZ,hW⟩ := physical_profile_germs z S hx
  unfold physicalC2Distance pairC2Distance
  rw [hZ.self_of_nhds,hW.self_of_nhds,hZ.fderiv_eq (𝕜:=ℝ),hW.fderiv_eq (𝕜:=ℝ),
    (hZ.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ),(hW.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)]
  rfl

/-- Convergence concerns the literal original normalized PDE functions,
including their actual Frechet gradients and Hessians on each fixed ball. -/
theorem actual_physical_C2_tendsto (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    (S : ∀n,PlanarPDE.Solution PlanarPDE.unitDisk (exponentP (z n)) (exponentQ (z n)))
    {σ : ℝ} (hσ : 0 ≤ σ) (ht : Tendsto (fun n => centralTau (z n)) atTop (𝓝 σ))
    (b : EndpointRadial.Solution σ) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠn in atTop,∀x:E,‖x‖ ≤ R → physicalC2Distance (z n) (S n) b x < ε := by
  have he : Tendsto (fun n => centralScale (z n)*R) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_mul] using (actual_central_scale_tendsto_zero z hp hq hr).mul_const R
  have hc := joint_local_C2_tendsto _ _ _ hp hq (fun n => (centralTau_pos (z n)).le)
    hσ ht (fun n => actualNormalizedSolution (z n)) b hR hε
  filter_upwards [hc,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hen
  intro x hx
  rw [physical_C2_distance_eq _ _ _ ((mul_le_mul_of_nonneg_left hx (centralScale_pos (z n)).le).trans_lt hen)]
  exact hn x hx

end DiskEndpointInner
