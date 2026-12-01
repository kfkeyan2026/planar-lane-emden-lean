import PaperSphereStereoIntegrability
import PaperMorseDecayingTest

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem stereoEval_sub_north_laplacian (p:Poly) :
    Laplacian.laplacian (fun x:E=>stereoEval p x-sphereEval p stereoNorth)=
      Laplacian.laplacian (stereoEval p) := by
  funext x
  have hh:ContDiffAt ℝ 2 (stereoEval p) x:=((stereoEval_smooth p).contDiffAt (x:=x)).of_le (by norm_num)
  have ht:=hh.laplacian_sub (show ContDiffAt ℝ 2 (fun _:E=>sphereEval p stereoNorth) x from contDiffAt_const)
  change Laplacian.laplacian (fun y:E=>stereoEval p y-sphereEval p stereoNorth) x=
    Laplacian.laplacian (stereoEval p) x-Laplacian.laplacian (fun _:E=>sphereEval p stereoNorth) x at ht
  simpa only [laplacian_const,Pi.zero_apply,sub_zero] using ht

/-- The actual stereographic area density annihilates every angular
Laplacian. This is derived by planar integration by parts, with no assumed
Jacobian formula or a priori rotation invariance. -/
theorem stereo_angular_laplacian_integral_zero (p:Poly) :
    (∫x:E,stereoDensity x*stereoEval (angularLaplacian p) x)=0 := by
  obtain ⟨C,hC,hval⟩:=stereoEval_value_decay p
  obtain ⟨D,hD,hder⟩:=stereoEval_derivative_decay p
  let ψ:E→ℝ:=fun x=>stereoEval p x-sphereEval p stereoNorth
  have hψ:ContDiff ℝ 2 ψ:=((stereoEval_smooth p).of_le (by norm_num)).sub contDiff_const
  have hψD (x:E):fderiv ℝ ψ x=fderiv ℝ (stereoEval p) x:=by
    exact fderiv_sub_const (sphereEval p stereoNorth)
  have hψL:Integrable (Laplacian.laplacian ψ):=by
    change Integrable (Laplacian.laplacian (fun x:E=>stereoEval p x-sphereEval p stereoNorth))
    rw [stereoEval_sub_north_laplacian]
    exact stereo_polynomial_laplacian_integrable p
  have hh:=bounded_entire_decaying_test (u:=fun _:E=>1) contDiff_const hψ
    (M:=1) (C:=C+D) (by norm_num) (add_nonneg hC hD) (fun _=>by norm_num)
    (fun x=>(hval x).trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    (fun x=>by rw [hψD]; exact (hder x).trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    (by simp only [laplacian_const]; exact integrable_zero _ _ _) hψL
  simp only [laplacian_const,Pi.zero_apply,mul_zero,integral_zero,mul_one] at hh
  have he:Laplacian.laplacian ψ=fun x=>stereoDensity x*stereoEval (angularLaplacian p) x:=by
    change Laplacian.laplacian (fun x:E=>stereoEval p x-sphereEval p stereoNorth)=_
    rw [stereoEval_sub_north_laplacian]
    funext x
    exact stereoEval_laplacian p x
  rw [he] at hh
  exact hh.symm

end PlanarArxiv.MorseSphere
