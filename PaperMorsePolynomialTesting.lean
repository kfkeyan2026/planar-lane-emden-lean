import PaperSphereStereoMeasure
import PaperMorsePlaneSourceMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem bounded_entire_polynomial_test {u:E→ℝ} (hu:ContDiff ℝ 2 u)
    {M:ℝ} (hub:∀x,|u x|≤M)
    (huL:Integrable (Laplacian.laplacian u))
    (hmean:(∫x,Laplacian.laplacian u x)=0) (p:Poly) :
    (∫x,stereoEval p x*Laplacian.laplacian u x)=
      ∫x,stereoDensity x*stereoEval (angularLaplacian p) x*u x := by
  obtain ⟨C,hC,hval⟩:=stereoEval_value_decay p
  obtain ⟨D,hD,hder⟩:=stereoEval_derivative_decay p
  have hM:0≤M:=(abs_nonneg (u 0)).trans (hub 0)
  let ψ:E→ℝ:=fun x=>stereoEval p x-sphereEval p stereoNorth
  have hψ:ContDiff ℝ 2 ψ:=((stereoEval_smooth p).of_le (by norm_num)).sub contDiff_const
  have hψD (x:E):fderiv ℝ ψ x=fderiv ℝ (stereoEval p) x:=
    fderiv_sub_const (sphereEval p stereoNorth)
  have hψL:Integrable (Laplacian.laplacian ψ):=by
    change Integrable (Laplacian.laplacian (fun x:E=>stereoEval p x-sphereEval p stereoNorth))
    rw [stereoEval_sub_north_laplacian]
    exact stereo_polynomial_laplacian_integrable p
  have hh:=bounded_entire_decaying_test hu hψ hM (add_nonneg hC hD) hub
    (fun x=>(hval x).trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    (fun x=>by rw [hψD]; exact (hder x).trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    huL hψL
  have hPi:Integrable (fun x=>stereoEval p x*Laplacian.laplacian u x):=
    huL.bdd_mul (stereoEval_smooth p).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x=>by rw [stereoEval_sphere]; exact (sphereEval p).norm_coe_le_norm _)
  have hci:Integrable (fun x=>sphereEval p stereoNorth*Laplacian.laplacian u x):=
    huL.const_mul _
  have hl:(∫x,ψ x*Laplacian.laplacian u x)=∫x,stereoEval p x*Laplacian.laplacian u x:=by
    change (∫x,(stereoEval p x-sphereEval p stereoNorth)*Laplacian.laplacian u x)=_
    simp_rw [sub_mul]
    rw [integral_sub hPi hci,integral_const_mul,hmean,mul_zero,sub_zero]
  rw [hl] at hh
  have he (x:E):Laplacian.laplacian ψ x=stereoDensity x*stereoEval (angularLaplacian p) x:=by
    change Laplacian.laplacian (fun y:E=>stereoEval p y-sphereEval p stereoNorth) x=_
    rw [stereoEval_sub_north_laplacian]
    exact stereoEval_laplacian p x
  simpa only [he] using hh

/-- Every bounded classical planar eigenfunction satisfies every actual
angular polynomial test after stereographic pullback. The constant test is
proved through the signed disk mass identity, including when lam=0. -/
theorem bounded_planar_sphere_polynomial_identity {u:E→ℝ} {lam M:ℝ}
    (hu:ContDiff ℝ 2 u) (hub:∀x,|u x|≤M)
    (hPDE:∀x,-Laplacian.laplacian u x=(2*lam)*stereoDensity x*u x) (p:Poly) :
    (∫x,stereoDensity x*u x*stereoEval (angularLaplacian p) x)=
      -(2*lam)*(∫x,stereoDensity x*u x*stereoEval p x) := by
  have hui:Integrable (fun x=>stereoDensity x*u x):=
    stereoDensity_integrable.mul_bdd hu.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hub x)
  have hf:Integrable (fun x=>(2*lam)*stereoDensity x*u x):=by
    simpa only [mul_assoc] using hui.const_mul (2*lam)
  have hlog:Integrable (fun x=>Real.log ‖x‖*((2*lam)*stereoDensity x*u x)):=by
    have hh:=(stereoDensity_log_integrable.mul_bdd hu.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hub x)).const_mul (2*lam)
    convert! hh using 1
    ext x
    ring
  have hzero:=bounded_plane_source_mass_zero hu hPDE hub hf hlog
  have he:Laplacian.laplacian u=fun x=>-((2*lam)*stereoDensity x*u x):=by
    funext x
    linarith only [hPDE x]
  have huL:Integrable (Laplacian.laplacian u):=by rw [he]; exact hf.neg
  have hmean:(∫x,Laplacian.laplacian u x)=0:=by rw [he,integral_neg,hzero,neg_zero]
  have hh:=bounded_entire_polynomial_test hu hub huL hmean p
  have hl:(∫x,stereoEval p x*Laplacian.laplacian u x)=
      -(2*lam)*(∫x,stereoDensity x*u x*stereoEval p x):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by rw [he]; ring
  rw [hl] at hh
  calc
    _=(∫x,stereoDensity x*stereoEval (angularLaplacian p) x*u x):=by
      apply integral_congr_ae
      exact Eventually.of_forall fun x=>by ring
    _=_:=hh.symm

end PlanarArxiv.MorseSphere
