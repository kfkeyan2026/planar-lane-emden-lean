import PaperMorseSphereEigenfunction
import LinearPlaneKernelClassification
import BoundedGapSymmetricTail
import PlaneSubharmonicLiouville

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open RadialShooting RadialPower.ProjectedLinear RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem physical_bubble_stereo_factor (x:E) :
    (Real.sqrt 8)^2*Real.exp (equalProfile ‖Real.sqrt 8 • x‖)=2*stereoDensity x := by
  rw [equalProfile_exp,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg 8),
    mul_pow,Real.sq_sqrt (by norm_num)]
  dsimp only [stereoDensity,stereoDenom]
  field_simp
  ring

/-- The original Liouville bubble has no nonzero bounded entire mode with
spectral parameter strictly between zero and one. All planar-to-spherical
measure and weak-testing steps have been proved in the imported modules. -/
theorem bounded_liouville_parameter_zero_or_one {u:E→ℝ} {lam M:ℝ}
    (hu:ContDiff ℝ 2 u) (hub:∀x,|u x|≤M)
    (hPDE:∀x,-Laplacian.laplacian u x=lam*Real.exp (equalProfile ‖x‖)*u x)
    (hlo:0≤lam) (hhi:lam≤1) (hne:u≠fun _=>0) : lam=0 ∨lam=1 := by
  let r:ℝ:=Real.sqrt 8
  have hr:0<r:=Real.sqrt_pos.mpr (by norm_num)
  let U:E→ℝ:=fun x=>u (r • x)
  have hU:ContDiff ℝ 2 U:=hu.comp (contDiff_id.const_smul r)
  have hUPDE (x:E):-Laplacian.laplacian U x=(2*lam)*stereoDensity x*U x:=by
    have hh:=laplacian_translate_rescale u (0:E) hr.ne' x
    simp only [zero_add] at hh
    change -Laplacian.laplacian (fun x:E=>u (r • x)) x=_
    rw [hh,←mul_neg,hPDE]
    have he:=physical_bubble_stereo_factor x
    change r^2*Real.exp (equalProfile ‖r • x‖)=2*stereoDensity x at he
    dsimp only [U]
    nlinarith [congrArg (fun a:ℝ=>a*(lam*u (r • x))) he]
  have hUne:U≠fun _=>0:=by
    intro he
    apply hne
    funext x
    have hh:=congrFun he (r⁻¹ • x)
    simpa only [U,smul_smul,mul_inv_cancel₀ hr.ne',one_smul] using hh
  exact bounded_planar_sphere_low_parameter hU (fun x=>hub (r • x)) hUPDE hlo hhi hUne

theorem bounded_liouville_zero_mode_constant {u:E→ℝ} {M:ℝ}
    (hu:ContDiff ℝ 2 u) (hub:∀x,|u x|≤M)
    (hPDE:∀x,-Laplacian.laplacian u x=0) : ∃c:ℝ,∀x,u x=c := by
  refine ⟨u 0,fun x=>?_⟩
  exact PlaneLiouville.bounded_subharmonic_constant hu
    (fun x=>by linarith only [hPDE x]) (fun x=>(le_abs_self _).trans (hub x)) x 0

theorem bounded_liouville_one_mode_classification {u:E→ℝ} {M:ℝ}
    (hu:ContDiff ℝ 2 u) (hub:∀x,|u x|≤M)
    (hPDE:∀x,-Laplacian.laplacian u x=Real.exp (equalProfile ‖x‖)*u x) :
    ∃c:ℝ,∃v:E,∀x,u x=c*(2+fderiv ℝ (fun y:E=>equalProfile ‖y‖) x x)+
      fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v := by
  have hgu:(fun x:E=>(globalSolution 0).u ‖x‖)=fun x:E=>equalProfile ‖x‖:=by
    funext x
    exact (RadialPower.BoundedGap.actual_symmetric_profile (norm_nonneg x)).1
  have hgv:(fun x:E=>(globalSolution 0).v ‖x‖)=fun x:E=>equalProfile ‖x‖:=by
    funext x
    exact (RadialPower.BoundedGap.actual_symmetric_profile (norm_nonneg x)).2
  obtain ⟨c,v,hcv⟩:=actual_plane_kernel_classification (zero_mem_finite_mass_parameters globalSolution)
    hu hu (fun x=>by rw [congrFun hgv x]; exact hPDE x)
    (fun x=>by rw [congrFun hgu x]; exact hPDE x) ⟨M,fun x=>⟨hub x,hub x⟩⟩
  refine ⟨c,v,fun x=>?_⟩
  simpa only [hgu] using (hcv x).1

end PlanarArxiv.MorseSphere
